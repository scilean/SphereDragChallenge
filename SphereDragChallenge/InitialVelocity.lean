import Mathlib

/-!
# Random initial velocity for the sphere drag challenge

`initialVelocity ε ξ` is the free stream made no-slip, `baseFlow`, plus a divergence-free
perturbation of size `ε` with random Fourier coefficients `ξ ~ fourierCoeffMeasure`. See the blog
post <https://scilean.github.io/blog/> for the motivation, and `SphereDragChallenge.SanityChecks` for
proofs that this initial velocity does what it should.
-/

open Set InnerProductSpace MeasureTheory ProbabilityTheory

namespace SphereDrag

/-- Euclidean 3-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Free-stream direction `e₁ = (1, 0, 0)`. -/
noncomputable def e₁ : ℝ³ := EuclideanSpace.single 0 1

/-- Curl `∇ × A`, where `d i j = ∂ⱼ Aᵢ`. -/
noncomputable def curl (A : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ :=
  let d (i j : Fin 3) : ℝ := fderiv ℝ A x (EuclideanSpace.single j 1) i
  !₂[d 2 1 - d 1 2, d 0 2 - d 2 0, d 1 0 - d 0 1]

/-- The base flow `curl (f(|x|) (e₁ × x) / 2)`, with a smooth cutoff `f`. It is `0` for `|x| ≤ 1`
and `e₁` for `|x| ≥ 2`. -/
noncomputable def baseFlow : ℝ³ → ℝ³ :=
  curl fun x => Real.smoothTransition (‖x‖ - 1) • !₂[0, -x 2 / 2, x 1 / 2]

/-- A Fourier mode: wave vector `k ∈ ℤ³`, component `m`, and `cos` (`false`) or `sin` (`true`). -/
abbrev FourierMode := (Fin 3 → ℤ) × Fin 3 × Bool

/-- The random sample space. -/
abbrev FourierCoeffs := FourierMode → ℝ

/-- Wave vector of a Fourier mode. -/
noncomputable def FourierMode.waveVector (n : FourierMode) : ℝ³ :=
  !₂[(n.1 0 : ℝ), n.1 1, n.1 2]

/-- Independent coefficients, uniform on `[-1, 1]`. -/
noncomputable def fourierCoeffMeasure : Measure FourierCoeffs :=
  Measure.infinitePi fun _ => (1 / 2 : ENNReal) • volume.restrict (Icc (-1) 1)

/-- The initial velocity `u₀ = baseFlow + (ε / N) curl (χ Ψ)`. The normalisation `N` bounds `Ψ` and
its derivative for every `ξ`, and the cutoff `χ` vanishes for `|x| ≤ 1` and `|x| ≥ 4`. -/
noncomputable def initialVelocity (ε : ℝ) (ξ : FourierCoeffs) (x : ℝ³) : ℝ³ :=
  let N : ℝ := ∑' n : FourierMode, Real.exp (-‖n.waveVector‖) * (1 + ‖n.waveVector‖)
  let χ (y : ℝ³) : ℝ :=
    Real.smoothTransition (2 * (‖y‖ - 1)) * Real.smoothTransition (4 - ‖y‖)
  let Ψ (y : ℝ³) : ℝ³ := ∑' n : FourierMode,
    let k := n.waveVector
    let wave := if n.2.2 then Real.sin (inner ℝ k y) else Real.cos (inner ℝ k y)
    (Real.exp (-‖k‖) * ξ n * wave) • EuclideanSpace.single n.2.1 1
  baseFlow x + (ε / N) • curl (fun y => χ y • Ψ y) x

end SphereDrag
