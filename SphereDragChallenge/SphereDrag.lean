import SphereDragChallenge.InitialVelocity

/-!
# The Sphere Drag Challenge

The statement of the challenge: `IsCertifiedSolverOn S` for a set `S` of Reynolds numbers, e.g. an
interval, and ultimately `IsCertifiedSolver` for all of them. The mathematical formulation and its
motivation are explained in the blog post <https://scilean.github.io/blog/>. The comments here only
cover how it is expressed in Lean.

`v` and `p` are total functions on `ℝ³ × ℝ`, but only their values on `Ω̄ × (0, ∞)` matter.
-/

open ContDiff Set InnerProductSpace MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped Laplacian

namespace SphereDrag

/-- Euclidean 3-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Geometry and differential operators -/

/-- Divergence `∇ ⬝ v`. -/
noncomputable def divergence (v : ℝ³ → ℝ³) (x : ℝ³) : ℝ :=
  LinearMap.trace ℝ ℝ³ (fderiv ℝ v x)

/-- The open fluid domain `Ω`. -/
def fluidDomain : Set ℝ³ := (closedBall 0 1)ᶜ

/-- The closed fluid domain `Ω̄`, including the sphere. -/
def closedFluidDomain : Set ℝ³ := (ball 0 1)ᶜ

/-! ### Navier–Stokes flow past the sphere -/

variable (Re : ℝ)

/-- `(v, p)` is a global classical solution of the Navier–Stokes equations past the unit sphere at
Reynolds number `Re`, with initial velocity `u₀`. -/
structure IsNavierStokesSolution (u₀ : ℝ³ → ℝ³) (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ) :
    Prop where
  /-- `∂ₜv + (v ⬝ ∇) v = -∇p + ν Δv` with `ν = 2 / Re`. -/
  navier_stokes : ∀ x ∈ fluidDomain, ∀ t > 0,
    deriv (v x ·) t + fderiv ℝ (v · t) x (v x t) =
      (2 / Re) • Δ (v · t) x - gradient (p · t) x
  div_free : ∀ x ∈ fluidDomain, ∀ t > 0, divergence (v · t) x = 0
  no_slip : ∀ x ∈ sphere (0 : ℝ³) 1, ∀ t > 0, v x t = 0
  /-- Smooth up to the sphere, but only for `t > 0`. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (closedFluidDomain ×ˢ Ioi 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (closedFluidDomain ×ˢ Ioi 0)
  velocity_at_infinity : ∀ t > 0, Tendsto (v · t) (cocompact ℝ³) (𝓝 e₁)
  pressure_at_infinity : ∀ t > 0, Tendsto (p · t) (cocompact ℝ³) (𝓝 0)
  finite_energy : ∀ t > 0, MemLp (fun x => v x t - e₁) 2 (volume.restrict fluidDomain)
  energy_bounded : ∀ T > 0, ∃ C, ∀ t ∈ Ioc 0 T, ∫ x in fluidDomain, ‖v x t - e₁‖ ^ 2 ≤ C
  /-- `v(·, t) → u₀` in `L²(Ω)` as `t → 0⁺`. The value `v x 0` is unconstrained. -/
  initial_condition :
    Tendsto (fun t => eLpNorm (fun x => v x t - u₀ x) 2 (volume.restrict fluidDomain))
      (𝓝[>] 0) (𝓝 0)

/-- A solution exists and is unique on `Ω̄ × (0, ∞)`. -/
def IsWellPosed (u₀ : ℝ³ → ℝ³) : Prop :=
  (∃ v p, IsNavierStokesSolution Re u₀ v p) ∧
    ∀ v p v' p', IsNavierStokesSolution Re u₀ v p → IsNavierStokesSolution Re u₀ v' p' →
      ∀ x ∈ closedFluidDomain, ∀ t > 0, v x t = v' x t ∧ p x t = p' x t

open Classical in
/-- Force coefficients `C(t) = (2 / π) ∫_{∂B₁} σ n dS` of the flow starting from `u₀`, where
`σ = -p I + ν (∇v + ∇vᵀ)`. Component `0` is the drag.

If `IsWellPosed Re u₀`, the choice of the solution `(v, p)` does not matter. Junk value `0` if there
is no solution. -/
noncomputable def forceCoefficient (u₀ : ℝ³ → ℝ³) (t : ℝ) : ℝ³ :=
  if h : ∃ vp : _ × _, IsNavierStokesSolution Re u₀ vp.1 vp.2 then
    let (v,p) := Classical.choose h
    let traction (n : ℝ³) : ℝ³ :=
      let D := fderivWithin ℝ (v · t) closedFluidDomain n
      (2 / Re) • (D n + (ContinuousLinearMap.adjoint D) n) - p n t • n
    (2 / Real.pi) • ∫ n, traction n ∂(volume : Measure ℝ³).toSphere
  else
    0

/-! ### Statistics -/

/-- Time average `⟨φ(C)⟩_T` over the window `[1, 1 + T]`, for the flow starting from `u₀`. -/
noncomputable def timeAverage (φ : ℝ³ → ℝ) (u₀ : ℝ³ → ℝ³) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (1 : ℝ)..1 + T, φ (forceCoefficient Re u₀ t)

/-- Covariance `⟨C_i C_j⟩_T - ⟨C_i⟩_T ⟨C_j⟩_T` of the fluctuations in time within one run. -/
noncomputable def timeCovariance (i j : Fin 3) (u₀ : ℝ³ → ℝ³) (T : ℝ) : ℝ :=
  timeAverage Re (fun c => c i * c j) u₀ T -
    timeAverage Re (fun c => c i) u₀ T * timeAverage Re (fun c => c j) u₀ T

/-- `lim_{ε → 0⁺} lim_{T → ∞} 𝔼[X u₀ T] = s`, including the existence of both limits. The
expectation is over the random initial velocity `u₀ = initialVelocity ε ξ`, and `sε ε` is the inner
limit. -/
def HasEnsembleLimit (X : (ℝ³ → ℝ³) → ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ sε : ℝ → ℝ,
    (∀ᶠ ε in 𝓝[>] 0,
      (∀ T > 0, Integrable (fun ξ => X (initialVelocity ε ξ) T) fourierCoeffMeasure) ∧
      Tendsto (fun T => ∫ ξ, X (initialVelocity ε ξ) T ∂fourierCoeffMeasure) atTop (𝓝 (sε ε))) ∧
    Tendsto sε (𝓝[>] 0) (𝓝 s)

/-! ### Floating point -/

/-- The real number a float represents. Junk value `0` for `±∞` and NaN. -/
noncomputable def _root_.Float.toReal (x : Float) : ℝ :=
  match x.toModel.unpack with
  | .finite .positive m e _ => (m : ℝ) * (2 : ℝ) ^ e
  | .finite .negative m e _ => -((m : ℝ) * (2 : ℝ) ^ e)
  | _ => 0

example : (1.5 : Float).toReal = 3 / 2 := by
  have h : (1.5 : Float).toModel.unpack = .finite .positive 6755399441055744 (-52) (by decide) :=
    rfl
  simp only [Float.toReal, h]
  norm_num

/-- The float `s'` approximates `s` with relative tolerance `δ` and absolute tolerance `η`. The
output `±∞` is accepted beyond `±2¹²⁸`, just above the largest single-precision number. This matters
in the Stokes regime, where `C_D ≈ 24 / Re`. NaN approximates nothing. -/
def _root_.Float.Approximates (s' : Float) (δ η s : ℝ) : Prop :=
  (s'.isFinite ∧ |s - s'.toReal| < δ * |s'.toReal| + η) ∨
    (s'.toModel.unpack = .infinity .positive ∧ 2 ^ 128 < s) ∨
    (s'.toModel.unpack = .infinity .negative ∧ s < -2 ^ 128)

example : (1.0 / 0.0 : Float).toModel.unpack = .infinity .positive := rfl

/-! ### The challenge -/

/-- For all small enough `ε > 0`, almost every initial velocity is well posed. -/
def IsWellPosedForSmallPerturbations : Prop :=
  ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ ξ ∂fourierCoeffMeasure, IsWellPosed Re (initialVelocity ε ξ)

/-- The output of the solver: approximations of the mean force coefficients `C̄ᵢ` and of the
covariances `Σᵢⱼ` of their fluctuations in time. -/
structure ForceStatistics where
  mean : Fin 3 → Float
  covariance : Fin 3 → Fin 3 → Float

/-- All the force statistics exist at Reynolds number `Re`, and `stats` approximates them with
relative tolerance `δ` and absolute tolerance `η`. The absolute tolerance is needed because some
statistics are exactly zero. It is `η ^ 2` for the covariances, which are quadratic in the
coefficients. -/
inductive ForceStatistics.IsApproxSolution (stats : ForceStatistics) (δ η Re : ℝ) : Prop where
  | intro
    (mean : Fin 3 → ℝ)
    (mean_has_limit : ∀ i, HasEnsembleLimit (timeAverage Re fun c => c i) (mean i))
    (mean_is_approx : ∀ i, (stats.mean i).Approximates δ η (mean i))
    (covariance : Fin 3 → Fin 3 → ℝ)
    (covariance_has_limit : ∀ i j, HasEnsembleLimit (timeCovariance Re i j) (covariance i j))
    (covariance_is_approx : ∀ i j, (stats.covariance i j).Approximates δ (η ^ 2) (covariance i j))

/-- **The challenge on a set `S` of Reynolds numbers** is to write `solver` and prove
`IsCertifiedSolverOn S solver`: for every `Re ∈ S` the problem is well posed for small
perturbations, and the output of `solver` is accurate to `1%`, up to the absolute tolerance `10⁻⁴`.

The interesting sets are intervals, e.g. `{Re | 1 ≤ Re.toReal ∧ Re.toReal ≤ 200}`, where the flow is
steady and axisymmetric. The larger the interval, the better.

Not expressible in Lean, but part of the challenge: `solver` must be an efficient, executable
program. See the blog post for the details. -/
def IsCertifiedSolverOn (S : Set Float) (solver : (Re : Float) → ForceStatistics) : Prop :=
  ∀ Re ∈ S,
    IsWellPosedForSmallPerturbations Re.toReal
    ∧
    (solver Re).IsApproxSolution (δ := 0.01) (η := 1e-4) Re.toReal

/-- **The full challenge**: `IsCertifiedSolverOn` for all Reynolds numbers.

The set `{Re | 0 < Re.toReal}` contains exactly the finite positive floats, because `toReal` is `0`
for `±∞` and NaN. -/
def IsCertifiedSolver (solver : (Re : Float) → ForceStatistics) : Prop :=
  IsCertifiedSolverOn {Re | 0 < Re.toReal} solver

end SphereDrag
