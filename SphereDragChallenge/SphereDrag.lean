import Mathlib

/-!
# Long-time ensemble-averaged drag on a sphere in 3D Navier–Stokes flow

A fixed unit sphere sits in an incompressible viscous fluid with uniform flow `e₁ = (1, 0, 0)`
at infinity. The initial velocity is random: a no-slip version of the free stream plus a
small random perturbation. We look at the force coefficients `C(t)` on the sphere, their time
averages, and the ensemble averages of those as `T → ∞`. The challenge (`IsCertifiedSolver`)
is a CFD program, e.g. a Navier–Stokes simulation in 64-bit floating point, with a proof
that for every Reynolds number its output is within `1%` of the true values. Proofs on the
benchmark Reynolds numbers (`benchmarkReynoldsNumbers`) or on a restricted range
(`IsCertifiedSolverOn`) are the natural first steps.

## Modelling choices

* **Non-dimensionalisation.** Lengths are scaled by the sphere radius `a` and velocities by the
  free-stream speed `U`, and we take `ρ = 1`. The only remaining parameter is the Reynolds
  number `Re = 2aU/ν`, which enters through the kinematic viscosity `ν = 2 / Re`. The force
  coefficients are normalised by `½ ρ U² π a² = π / 2`.
* **Solution concept.** We use classical solutions: `C^∞` on `Ω̄ × (0, ∞)`, where
  `Ω̄ = ℝ³ \ B₁(0)`. They have finite-energy perturbation `v - e₁ ∈ L²(Ω)`, pressure
  normalised by `p → 0` at infinity, and they take the initial velocity in `L²(Ω)` as
  `t → 0⁺`. Global existence of such solutions is open for general 3D data, so well-posedness
  is part of the challenge (`IsWellPosedForSmallPerturbations`), not an assumption.
* **Values outside the fluid.** `v` and `p` are total functions on `ℝ³ × ℝ`, but only their
  values on `Ω̄ × (0, ∞)` matter. Spatial derivatives at the sphere therefore use
  `fderivWithin` relative to `Ω̄`, and uniqueness means agreement on `Ω̄ × (0, ∞)`.
* **Ensemble.** The randomness is in the Fourier coefficients `ξ` of a vector potential. They
  are drawn from `fourierCoeffMeasure`, and `initialVelocity ε ξ` is the corresponding initial
  field with perturbation size `ε`. This avoids putting a σ-algebra on a function space. The
  ensemble exists to rule out the unphysical solutions that keep the axial symmetry of the
  problem forever: axisymmetric initial data has probability `0`. Since the perturbation only
  breaks the symmetry, the statistics are taken in the limit `ε → 0⁺`, after `T → ∞`. Well-posedness
  is then only needed near the unperturbed flow, which is axisymmetric without swirl.
* **Surface integral.** `∫_{∂B₁} f dS = ∫_{S²} f dσ`, where `σ = volume.toSphere` is the
  surface measure on the unit sphere (total mass `4π`). The outward normal of the sphere,
  which points into the fluid, is `n(y) = y`.
-/

open ContDiff Set InnerProductSpace MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Laplacian

namespace SphereDrag

/-- Euclidean 3-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Geometry and differential operators -/

/-- Divergence `∇ ⬝ v = tr (Dv)`, junk value `0` where `v` is not differentiable. -/
noncomputable def divergence (v : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  LinearMap.trace ℝ ℝ³ (fderiv ℝ v x)

/-- Curl `∇ × A`, with `d i j = ∂ⱼ Aᵢ`. -/
noncomputable def curl (A : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  let d (i j : Fin 3) : ℝ := fderiv ℝ A x (EuclideanSpace.single j 1) i
  !₂[d 2 1 - d 1 2, d 0 2 - d 2 0, d 1 0 - d 0 1]

/-- Free-stream direction `e₁ = (1, 0, 0)`. -/
noncomputable def e₁ : ℝ³ := EuclideanSpace.single 0 1

/-- The (open) fluid domain `Ω = ℝ³ \ B̄₁(0)`. -/
def fluidDomain : Set ℝ³ := (closedBall 0 1)ᶜ

/-- The closed fluid domain `Ω̄ = ℝ³ \ B₁(0)`, including the sphere surface. -/
def closedFluidDomain : Set ℝ³ := (ball 0 1)ᶜ

/-- The sphere surface `∂B₁(0)`. -/
def sphereSurface : Set ℝ³ := sphere 0 1

/-- A velocity field is axisymmetric: it commutes with every rotation about the streamwise
axis. Swirl is allowed. Such data keeps its symmetry under the evolution. -/
def IsAxisymmetric (u : ℝ³ → ℝ³) : Prop :=
  ∀ R : ℝ³ ≃ₗᵢ[ℝ] ℝ³, R e₁ = e₁ → LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 →
    ∀ x, u (R x) = R (u x)

/-! ### Random initial velocity

The initial velocity is a no-slip version of the free stream plus a small random
divergence-free perturbation:

`u₀ = baseFlow + (ε / N) ⬝ curl (χ Ψ_ξ)`.

* `baseFlow = curl (f(|x|) A)` with `A(x) = e₁ × x / 2`, for which `curl A = e₁`, and a smooth
  cutoff `f` that vanishes for `|x| ≤ 1` and equals `1` for `|x| ≥ 2`. So the base flow is
  divergence-free, vanishes on and inside the sphere, and equals `e₁` for `|x| ≥ 2`.
* `Ψ_ξ` is a `2π`-periodic Fourier series with coefficients `e^{-|k|} ξ`. The `ξ` are
  independent and uniform on `[-1, 1]`. Bounded coefficients make the series converge, with
  all derivatives, for every sample.
* `ε` is the size of the perturbation. It is normalised (`perturbationNormalization`) so that
  the perturbation is at most of order `ε` for every sample. The statistics are defined in the
  limit `ε → 0⁺`: the perturbation only serves to break the axial symmetry.
* `χ` is a smooth cutoff that vanishes for `|x| ≤ 1` and `|x| ≥ 4`. Taking the curl makes the
  perturbation divergence-free, and the cutoff keeps no-slip and finite energy. -/

/-- Admissible initial velocities: smooth up to the sphere, divergence-free, no-slip, and a
finite-energy perturbation of the free stream. -/
structure IsAdmissibleInitialVelocity (u₀ : ℝ³ → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ u₀ closedFluidDomain
  div_free : ∀ x ∈ fluidDomain, divergence u₀ x = 0
  no_slip : ∀ x ∈ sphereSurface, u₀ x = 0
  finite_energy : MemLp (fun x => u₀ x - e₁) 2 (volume.restrict fluidDomain)

/-- Vector potential of the base flow, `f(|x|) ⬝ (e₁ × x) / 2` with `f(r) = s(r - 1)`, where
`s` is the smooth transition from `0` (on `(-∞, 0]`) to `1` (on `[1, ∞)`). -/
noncomputable def baseFlowPotential (x : ℝ³) : ℝ³ :=
  Real.smoothTransition (‖x‖ - 1) • !₂[0, -x 2 / 2, x 1 / 2]

/-- No-slip base flow: `0` for `|x| ≤ 1`, `e₁` for `|x| ≥ 2`, divergence-free and
axisymmetric. -/
noncomputable def baseFlow (x : ℝ³) : ℝ³ :=
  curl baseFlowPotential x

/-- A Fourier mode of the perturbation potential: wave vector `k ∈ ℤ³`, component
`m ∈ {0, 1, 2}`, and `cos` (`false`) or `sin` (`true`). -/
abbrev FourierMode := (Fin 3 → ℤ) × Fin 3 × Bool

/-- Fourier coefficients of the perturbation potential, the random sample space. -/
abbrev FourierCoeffs := FourierMode → ℝ

/-- Wave vector of a Fourier mode. -/
noncomputable def FourierMode.waveVector (n : FourierMode) : ℝ³ :=
  !₂[(n.1 0 : ℝ), n.1 1, n.1 2]

/-- Uniform distribution on `[-1, 1]`. -/
noncomputable def uniformOnUnitInterval : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure uniformOnUnitInterval := by
  constructor
  rw [uniformOnUnitInterval, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- Distribution of the Fourier coefficients: independent, uniform on `[-1, 1]`. -/
noncomputable def fourierCoeffMeasure : Measure FourierCoeffs :=
  Measure.infinitePi fun _ => uniformOnUnitInterval

instance : IsProbabilityMeasure fourierCoeffMeasure := by
  unfold fourierCoeffMeasure
  infer_instance

/-- Vector potential of the perturbation,
`Ψ_ξ(x) = ∑_{k, m} e^{-|k|} (ξ_{k,m,cos} cos(k ⬝ x) + ξ_{k,m,sin} sin(k ⬝ x)) eₘ`.
For coefficients in `[-1, 1]` the series converges absolutely, with all derivatives,
uniformly in `x`. -/
noncomputable def perturbationPotential (ξ : FourierCoeffs) (x : ℝ³) : ℝ³ :=
  ∑' n : FourierMode,
    let k := n.waveVector
    let wave := if n.2.2 then Real.sin (inner ℝ k x) else Real.cos (inner ℝ k x)
    (Real.exp (-‖k‖) * ξ n * wave) • EuclideanSpace.single n.2.1 1

/-- Cutoff of the perturbation: `0` for `|x| ≤ 1`, `1` for `3/2 ≤ |x| ≤ 3`, `0` for
`|x| ≥ 4`. -/
noncomputable def perturbationCutoff (x : ℝ³) : ℝ :=
  Real.smoothTransition (2 * (‖x‖ - 1)) * Real.smoothTransition (4 - ‖x‖)

/-- Normalisation `N = ∑_{k, m} e^{-|k|} (1 + |k|)`. Every mode `e^{-|k|} ξ wave(k ⬝ x) eₘ` of `Ψ_ξ`
has value at most `e^{-|k|}` and derivative at most `e^{-|k|} |k|`, so `N` bounds both `Ψ_ξ` and
its derivative for every sample. -/
noncomputable def perturbationNormalization : ℝ :=
  ∑' n : FourierMode, Real.exp (-‖n.waveVector‖) * (1 + ‖n.waveVector‖)

/-- The factor `ε / N` multiplying `curl (χ Ψ_ξ)` for a perturbation of size `ε`. With this
normalisation the perturbation velocity is at most `ε` times a constant depending only on the
cutoff `χ`, for every sample. -/
noncomputable def perturbationScale (ε : ℝ) : ℝ := ε / perturbationNormalization

/-- The initial velocity with perturbation size `ε` and Fourier coefficients `ξ`,
`u₀ = baseFlow + (ε / N) ⬝ curl (χ Ψ_ξ)`. -/
noncomputable def initialVelocity (ε : ℝ) (ξ : FourierCoeffs) (x : ℝ³) : ℝ³ :=
  baseFlow x +
    perturbationScale ε • curl (fun y => perturbationCutoff y • perturbationPotential ξ y) x

/-! ### Navier–Stokes flow past the sphere -/

/-- Kinematic viscosity `ν = 2 / Re` (unit radius, unit free-stream speed). -/
noncomputable def viscosity (Re : ℝ) : ℝ := 2 / Re

variable (Re ε : ℝ)

/-- `(v, p)` is a global classical solution of the exterior Navier–Stokes problem past the
unit sphere at Reynolds number `Re`, with initial velocity `u₀`. -/
structure IsNavierStokesSolution (u₀ : ℝ³ → ℝ³) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) :
    Prop where
  /-- `∂ₜv + (v ⬝ ∇) v = -∇p + ν Δv` in `Ω × (0, ∞)`, with `ν = 2 / Re`. -/
  navier_stokes : ∀ x ∈ fluidDomain, ∀ t > 0,
    deriv (v x ·) t + fderiv ℝ (v · t) x (v x t) =
      viscosity Re • Δ (v · t) x - gradient (p · t) x
  /-- `∇ ⬝ v = 0` in `Ω × (0, ∞)`. -/
  div_free : ∀ x ∈ fluidDomain, ∀ t > 0, divergence (v · t) x = 0
  /-- No-slip on the sphere. -/
  no_slip : ∀ x ∈ sphereSurface, ∀ t > 0, v x t = 0
  /-- Jointly smooth in `(x, t)` up to the sphere, for positive times only. Smoothness up to
  `t = 0` would need compatibility conditions between `u₀` and the no-slip condition at
  the edge `∂B₁ × {0}`. These involve the non-local initial pressure, and generic smooth
  data fails them, so the solution is only smooth for `t > 0`. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (closedFluidDomain ×ˢ Ioi 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (closedFluidDomain ×ˢ Ioi 0)
  /-- Uniform flow at infinity. -/
  velocity_at_infinity : ∀ t > 0, Tendsto (v · t) (cocompact ℝ³) (𝓝 e₁)
  /-- Pressure normalisation (pressure is otherwise only defined up to a function of `t`). -/
  pressure_at_infinity : ∀ t > 0, Tendsto (p · t) (cocompact ℝ³) (𝓝 0)
  /-- The perturbation of the free stream has finite energy, locally uniformly in time. -/
  finite_energy : ∀ t > 0, MemLp (fun x => v x t - e₁) 2 (volume.restrict fluidDomain)
  energy_bounded : ∀ T > 0, ∃ C, ∀ t ∈ Ioc 0 T, ∫ x in fluidDomain, ‖v x t - e₁‖ ^ 2 ≤ C
  /-- Finite dissipation, `∇v ∈ L²(Ω × (0, T))`. Together with the energy bound this is the
  standard (Leray–Hopf) energy class, in which uniqueness arguments work. -/
  finite_dissipation : ∀ T > 0,
    IntegrableOn (fun z : ℝ³ × ℝ => ‖fderiv ℝ (v · z.2) z.1‖ ^ 2) (fluidDomain ×ˢ Ioc 0 T)
  /-- The initial velocity is attained in `L²(Ω)` as `t → 0⁺`. The value `v x 0` is
  unconstrained, because `t = 0` is outside the smoothness region. -/
  initial_condition :
    Tendsto (fun t => eLpNorm (fun x => v x t - u₀ x) 2 (volume.restrict fluidDomain))
      (𝓝[>] 0) (𝓝 0)

/-- Global well-posedness for `u₀`: a solution exists, and any two solutions agree on the
closed fluid domain for all positive times. -/
def IsWellPosed (u₀ : ℝ³ → ℝ³) : Prop :=
  (∃ v p, IsNavierStokesSolution Re u₀ v p) ∧
    ∀ v p v' p', IsNavierStokesSolution Re u₀ v p → IsNavierStokesSolution Re u₀ v' p' →
      ∀ x ∈ closedFluidDomain, ∀ t > 0, v x t = v' x t ∧ p x t = p' x t

open Classical in
/-- *The* solution `(v, p)` for `u₀` (a chosen one; junk `(0, 0)` if none exists). Under
`IsWellPosed` every quantity below is independent of the choice. -/
noncomputable def navierStokesSolution (u₀ : ℝ³ → ℝ³) : (ℝ³ → ℝ → ℝ³) × (ℝ³ → ℝ → ℝ) :=
  if h : ∃ v p, IsNavierStokesSolution Re u₀ v p then (h.choose, h.choose_spec.choose)
  else (0, 0)

/-! ### Force on the sphere -/

/-- Traction `σ(v, p) n` at a surface point `x` with normal `n`, where
`σ = -p I + ν (∇v + ∇vᵀ)`. The velocity gradient is taken within `Ω̄`. -/
noncomputable def traction (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) (t : ℝ) (x n : ℝ³) : ℝ³ :=
  let D := fderivWithin ℝ (v · t) closedFluidDomain x
  viscosity Re • (D n + (ContinuousLinearMap.adjoint D) n) - p x t • n

/-- Force of the fluid on the sphere, `F = ∫_{∂B₁} σ n dS`, where `n(y) = y` points from the
sphere into the fluid, so `σ n` is the traction the fluid exerts on the sphere. -/
noncomputable def forceOnSphere (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) (t : ℝ) : ℝ³ :=
  ∫ y, traction Re v p t (y : ℝ³) y ∂(volume : Measure ℝ³).toSphere

/-- Force coefficient vector `C(t) = F / (½ ρ U² π a²) = F / (π / 2)` for the flow starting
from `u₀`. Component `0` is the drag coefficient `C_D`. Components `1`, `2` are the lift /
side-force coefficients. -/
noncomputable def forceCoefficient (u₀ : ℝ³ → ℝ³) (t : ℝ) : ℝ³ :=
  (2 / Real.pi) • forceOnSphere Re (navierStokesSolution Re u₀).1
    (navierStokesSolution Re u₀).2 t

/-- Drag coefficient `C_D(t)` for the flow starting from `u₀`. -/
noncomputable def dragCoefficient (u₀ : ℝ³ → ℝ³) (t : ℝ) : ℝ :=
  forceCoefficient Re u₀ t 0

/-! ### Statistics -/

/-- Time average `T⁻¹ ∫₁^{1+T} φ(C(t)) dt` of an observable `φ` of the force coefficients, for
the flow starting from `u₀`. The window starts at `t = 1`, away from the start-up of the flow
at `t = 0`, where the wall stress can be singular. This does not change the limit `T → ∞`. -/
noncomputable def timeAverage (φ : ℝ³ → ℝ) (u₀ : ℝ³ → ℝ³) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (1 : ℝ)..1 + T, φ (forceCoefficient Re u₀ t)

/-- Ensemble average of the time average, `𝔼_ξ [T⁻¹ ∫₁^{1+T} φ(C(t)) dt]`. For `φ = C_D` this is
`J_T`. -/
noncomputable def ensembleTimeAverage (φ : ℝ³ → ℝ) (T : ℝ) : ℝ :=
  ∫ ξ, timeAverage Re φ (initialVelocity ε ξ) T ∂fourierCoeffMeasure

/-- **(A) Solution framework.** Almost every initial velocity is globally well posed. -/
def AlmostSurelyWellPosed : Prop :=
  ∀ᵐ ξ ∂fourierCoeffMeasure, IsWellPosed Re (initialVelocity ε ξ)

/-- **(B) Existence of a long-time ensemble statistic.** Each time average is integrable, and
the ensemble time averages converge to `J` as `T → ∞`. -/
def HasLongTimeEnsembleAverage (φ : ℝ³ → ℝ) (J : ℝ) : Prop :=
  (∀ T > 0, Integrable (fun ξ => timeAverage Re φ (initialVelocity ε ξ) T) fourierCoeffMeasure) ∧
    Tendsto (ensembleTimeAverage Re ε φ) atTop (𝓝 J)

/-- Time covariance of the force coefficients `C_i`, `C_j` along one run,
`A_T(C_i C_j) - A_T(C_i) A_T(C_j)`, where `A_T` is the time average over `[1, 1 + T]`. -/
noncomputable def timeCovariance (i j : Fin 3) (u₀ : ℝ³ → ℝ³) (T : ℝ) : ℝ :=
  timeAverage Re (fun c => c i * c j) u₀ T -
    timeAverage Re (fun c => c i) u₀ T * timeAverage Re (fun c => c j) u₀ T

/-- **(B') Existence of the long-time covariance.** Each time covariance is integrable, and its
ensemble average converges to `J` as `T → ∞`. This measures the temporal fluctuations of the
force within a run (e.g. `rms C_D = √J` for `i = j = 0`), averaged over the ensemble. It is
`0` in steady regimes, and does not mix in the run-to-run spread of the long-time means. -/
def HasLongTimeEnsembleCovariance (i j : Fin 3) (J : ℝ) : Prop :=
  (∀ T > 0, Integrable (fun ξ => timeCovariance Re i j (initialVelocity ε ξ) T)
    fourierCoeffMeasure) ∧
    Tendsto (fun T => ∫ ξ, timeCovariance Re i j (initialVelocity ε ξ) T ∂fourierCoeffMeasure)
      atTop (𝓝 J)

/-- The long-time ensemble-averaged drag `J(Re)` exists and equals `J`. -/
def HasMeanDrag (J : ℝ) : Prop :=
  HasLongTimeEnsembleAverage Re ε (fun c => c 0) J

/-- **(C) Universality conjecture** for an observable `φ`. The long-time average exists and
equals the same number `D` for almost every initial velocity. -/
def HasUniversalLongTimeAverage (φ : ℝ³ → ℝ) (D : ℝ) : Prop :=
  ∀ᵐ ξ ∂fourierCoeffMeasure, Tendsto (timeAverage Re φ (initialVelocity ε ξ)) atTop (𝓝 D)

/-- **Universality reduces an ensemble statistic to a single trajectory.** If universality
holds for `φ` with value `D`, each time average is measurable, and the time averages are
uniformly bounded (a sufficient uniform-integrability condition), then the long-time ensemble
average exists and equals `D`. -/
theorem hasLongTimeEnsembleAverage_of_hasUniversalLongTimeAverage {φ : ℝ³ → ℝ} {D C : ℝ}
    (huniv : HasUniversalLongTimeAverage Re ε φ D)
    (hmeas : ∀ T, AEStronglyMeasurable (fun ξ => timeAverage Re φ (initialVelocity ε ξ) T)
      fourierCoeffMeasure)
    (hbound : ∀ T > 0, ∀ᵐ ξ ∂fourierCoeffMeasure, ‖timeAverage Re φ (initialVelocity ε ξ) T‖ ≤ C) :
    HasLongTimeEnsembleAverage Re ε φ D := by
  refine ⟨fun T hT => ?_, ?_⟩
  · exact Integrable.of_bound (hmeas T) C (hbound T hT)
  · have h := tendsto_integral_filter_of_dominated_convergence (μ := fourierCoeffMeasure)
      (l := atTop) (F := fun T ξ => timeAverage Re φ (initialVelocity ε ξ) T) (f := fun _ => D)
      (fun _ => C) (Eventually.of_forall hmeas)
      ((eventually_gt_atTop 0).mono hbound) (integrable_const C) huniv
    simp only [integral_const, probReal_univ, one_smul] at h
    exact h

/-! ### Floating point -/

/-- A float is finite: neither `±∞` nor NaN. -/
def _root_.Float.IsFinite (x : Float) : Prop := x.isFinite = true

/-- The real number a float represents, read off Lean's logical model of binary64
(`± mantissa ⬝ 2 ^ exponent`). Junk value `0` for `±∞` and NaN. -/
noncomputable def _root_.Float.toReal (x : Float) : ℝ :=
  match x.toModel.unpack with
  | .finite .positive m e _ => (m : ℝ) * (2 : ℝ) ^ e
  | .finite .negative m e _ => -((m : ℝ) * (2 : ℝ) ^ e)
  | _ => 0

example : (1.5 : Float).IsFinite := rfl

example : (1.5 : Float).toReal = 3 / 2 := by
  have h : (1.5 : Float).toModel.unpack = .finite .positive 6755399441055744 (-52) (by decide) :=
    rfl
  simp only [Float.toReal, h]
  norm_num

/-- Absolute tolerance `η = 2⁻¹⁴⁹`, the smallest positive binary32 subnormal. It plays the role
of the underflow term in the floating-point error model `fl(x ∘ y) = (x ∘ y)(1 + δ) + η`, but
for the binary32 range: a solver computing in binary64 has ample headroom below it, so no
special handling of underflow is needed. -/
noncomputable def absoluteTolerance : ℝ := 2 ^ (-149 : ℤ)

/-- Overflow threshold `2¹²⁸`, just above the largest binary32 float. Beyond it the output may
be `±∞`. A solver computing in binary64 has ample headroom above it, so no special handling of
overflow is needed. -/
noncomputable def overflowThreshold : ℝ := 2 ^ (128 : ℕ)

/-- The relative tolerance of the challenge, `δ = 1%`. -/
noncomputable def relativeTolerance : ℝ := 1 / 100

/-- The float `x` approximates the real number `J` to the challenge accuracy:
* a finite `x` must satisfy `|J - x| < δ ⬝ |x| + η`, with `δ = relativeTolerance` and
  `η = absoluteTolerance`;
* `x = +∞` (resp. `-∞`) is accepted when `J > overflowThreshold` (resp. `J < -overflowThreshold`).

NaN never approximates anything. The tolerances follow the binary32 range, so a solver
computing in binary64 handles both ends without special cases. Overflow matters in the Stokes
regime, where `C_D ≈ 24 / Re` exceeds `2¹²⁸` for `Re ≲ 10⁻³⁷`. A finite `x` is still
accepted beyond the threshold if it is within the relative tolerance. -/
def _root_.Float.Approximates (x : Float) (J : ℝ) : Prop :=
  (x.IsFinite ∧ |J - x.toReal| < relativeTolerance * |x.toReal| + absoluteTolerance) ∨
    (x.toModel.unpack = .infinity .positive ∧ overflowThreshold < J) ∨
    (x.toModel.unpack = .infinity .negative ∧ J < -overflowThreshold)

example : (1.0 / 0.0 : Float).toModel.unpack = .infinity .positive := rfl

/-! ### Vanishing perturbation

The perturbation only breaks the axial symmetry, so the statistics are taken in the limit of
vanishing perturbation size: first `T → ∞` at fixed `ε`, then `ε → 0⁺`. -/

/-- Well-posedness for all sufficiently small perturbations: for every small enough `ε > 0`,
almost every initial velocity is globally well posed. -/
def IsWellPosedForSmallPerturbations : Prop :=
  ∀ᶠ ε in 𝓝[>] 0, AlmostSurelyWellPosed Re ε

/-- The statistic of `φ` in the limit of vanishing perturbation: for all small `ε > 0` the
long-time ensemble average `J ε` exists, and `J ε → J` as `ε → 0⁺`. -/
def HasVanishingPerturbationAverage (φ : ℝ³ → ℝ) (J : ℝ) : Prop :=
  ∃ Jε : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, HasLongTimeEnsembleAverage Re ε φ (Jε ε)) ∧
    Tendsto Jε (𝓝[>] 0) (𝓝 J)

/-- The covariance of `C_i`, `C_j` in the limit of vanishing perturbation. -/
def HasVanishingPerturbationCovariance (i j : Fin 3) (J : ℝ) : Prop :=
  ∃ Jε : ℝ → ℝ, (∀ᶠ ε in 𝓝[>] 0, HasLongTimeEnsembleCovariance Re ε i j (Jε ε)) ∧
    Tendsto Jε (𝓝[>] 0) (𝓝 J)

/-! ### The challenge -/

/-- **(D–E) Certified floating-point approximation of a mean.** The statistic `J` of `φ`
exists (`HasVanishingPerturbationAverage`), and the float `x` approximates it
(`Float.Approximates`). -/
def IsCertifiedMean (φ : ℝ³ → ℝ) (x : Float) : Prop :=
  ∃ J : ℝ, HasVanishingPerturbationAverage Re φ J ∧ x.Approximates J

/-- **(D–E) Certified floating-point approximation of a covariance.** The covariance `J` of
`C_i`, `C_j` exists (`HasVanishingPerturbationCovariance`), and the float `x` approximates
it. -/
def IsCertifiedCovariance (i j : Fin 3) (x : Float) : Prop :=
  ∃ J : ℝ, HasVanishingPerturbationCovariance Re i j J ∧ x.Approximates J

/-- Force statistics returned by the solver.
* `mean i ≈ 𝔼⟨C_i⟩`: mean force coefficients. `mean 0` is the mean drag `J(Re)`, `mean 1`
  and `mean 2` are the mean lift / side force.
* `covariance i j ≈ 𝔼[⟨C_i C_j⟩ - ⟨C_i⟩⟨C_j⟩]`: covariance of the force fluctuations in time
  within a run, averaged over the ensemble. E.g. `√(covariance 0 0)` is the rms drag
  fluctuation. It is exactly `0` when the flow settles to a steady state.

Here `⟨·⟩` is the time average over `[1, 1 + T]` and `𝔼` the ensemble average. The statistics
are taken in the limit `T → ∞`, then `ε → 0⁺`. -/
structure ForceStatistics where
  mean : Fin 3 → Float
  covariance : Fin 3 → Fin 3 → Float

/-- Every statistic in `stats` is a certified approximation. -/
def ForceStatistics.IsCertified (stats : ForceStatistics) : Prop :=
  (∀ i, IsCertifiedMean Re (fun c => c i) (stats.mean i)) ∧
    ∀ i j, IsCertifiedCovariance Re i j (stats.covariance i j)

/-- All admissible inputs: finite, positive Reynolds numbers. -/
def allReynoldsNumbers : Set Float := {Re | Re.IsFinite ∧ 0 < Re.toReal}

/-- `solver` is certified on the Reynolds numbers in `S`: for each `Re ∈ S`, the problem is
well posed for all small perturbations, and every statistic in `solver Re` approximates the
corresponding statistic in the limit of vanishing perturbation. -/
def IsCertifiedSolverOn (S : Set Float) (solver : (Re : Float) → ForceStatistics) : Prop :=
  ∀ Re ∈ S, IsWellPosedForSmallPerturbations Re.toReal ∧ (solver Re).IsCertified Re.toReal

/-- Benchmark Reynolds numbers, one per flow regime of the sphere wake:
* `1`: creeping flow, unique steady state;
* `100`: steady axisymmetric wake;
* `250`: steady oblique wake, the axial symmetry is broken;
* `300`: periodic vortex shedding;
* `1000`: chaotic wake. -/
def benchmarkReynoldsNumbers : Set Float := {1, 100, 250, 300, 1000}

/-- **The challenge.** Write a *CFD program* `solver : Float → ForceStatistics`, for example a
Navier–Stokes simulation in 64-bit floating point, and prove `IsCertifiedSolver solver`: for
every finite `Re > 0` its output is within `1%` of the long-time ensemble-averaged force
statistics (`Float.Approximates`).

The point is a program that actually computes the statistics, and Lean's logic cannot express
this. So it is part of the challenge outside the formal statement: `solver` must be compiled,
executable code (no `noncomputable`, no `Classical.choice`, no table of precomputed answers),
and `#eval solver Re` must run. It must also be efficient: a solver that needs a supercomputer
for months where a well-tested simulation code reaches a similar observed error overnight on a
desktop is not a satisfactory solution.

Natural partial progress is `IsCertifiedSolverOn benchmarkReynoldsNumbers solver`, the same on
a restricted range of `Re`, or only the mean drag (`IsCertifiedMean Re (fun c => c 0)`). Another
partial step, stated informally because this repository depends only on Mathlib, is a solver
generic in the scalar type (NumLean's `RealModelOps R Rs`), certified for `R = ℝ` and run with
`R = Float`. -/
def IsCertifiedSolver (solver : (Re : Float) → ForceStatistics) : Prop :=
  IsCertifiedSolverOn allReynoldsNumbers solver

end SphereDrag
