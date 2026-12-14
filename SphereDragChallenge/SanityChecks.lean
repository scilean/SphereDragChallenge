import SphereDragChallenge.SanityChecks.Details

/-!
# Sanity checks for the Sphere Drag Challenge

The random initial velocity of `SphereDragChallenge.InitialVelocity` is set up properly:

* `isAdmissibleInitialVelocity_initialVelocity`: every sample in the support of
  `fourierCoeffMeasure` is admissible initial data (smooth up to the sphere, divergence-free,
  no-slip, finite energy).
* `ae_not_isAxisymmetric_initialVelocity`: for every perturbation size `ε ≠ 0`, almost every
  sample breaks the axial symmetry, so
  the ensemble ignores the unphysical axisymmetric solutions.

It also proves that the ensemble average reduces to a single run if the long-time average is the
same for almost every initial velocity
(`hasEnsembleLimit_of_ae_tendsto`).

None of this is part of the challenge itself. The technical lemmas are in
`SphereDragChallenge.SanityChecks.Details`.
-/

open ContDiff Set MeasureTheory Filter Topology Metric

namespace SphereDrag

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "𝐞" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)

variable {ε : ℝ}

/-! ### Admissibility

Away from the origin the initial velocity is `curl` of the smooth potential `totalPotential`
(`initialVelocity_eq_curl`). Hence it is smooth, and divergence-free because
`∇ ⬝ (∇ × A) = 0`. Both cutoffs in the potential are non-negative and vanish on the sphere,
so the potential has zero derivative there, which gives no-slip. For `|x| > 4` the velocity is
exactly `e₁`, so `u₀ - e₁` is continuous with bounded support, hence in `L²`. -/

/-- Admissible initial velocities: smooth up to the sphere, divergence-free, no-slip, and a
finite-energy perturbation of the free stream. -/
structure IsAdmissibleInitialVelocity (u₀ : ℝ³ → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ u₀ closedFluidDomain
  div_free : ∀ x ∈ fluidDomain, divergence u₀ x = 0
  no_slip : ∀ x ∈ sphere (0 : ℝ³) 1, u₀ x = 0
  finite_energy : MemLp (fun x => u₀ x - e₁) 2 (volume.restrict fluidDomain)

/-- Every initial velocity with coefficients in `[-1, 1]` (i.e. every sample in the support of
`fourierCoeffMeasure`) is admissible, for every perturbation size `ε`. -/
theorem isAdmissibleInitialVelocity_initialVelocity (ξ : FourierCoeffs)
    (hξ : ∀ n, ξ n ∈ Icc (-1) 1) : IsAdmissibleInitialVelocity (initialVelocity ε ξ) where
  smooth := (contDiffOn_initialVelocity hξ).mono closedFluidDomain_subset_punctured
  div_free _ hx := divergence_initialVelocity hξ (fluidDomain_subset_punctured hx)
  no_slip x hx := by
    rw [initialVelocity_eq_curl hξ (sphere_subset_punctured hx)]
    exact curl_eq_zero_of_fderiv_eq_zero (fderiv_totalPotential_eq_zero hξ hx)
  finite_energy := memLp_initialVelocity_sub hξ

/-! ### Symmetry breaking

Take a point `x₀ = r e₁` on the axis. The rotation by `π` about the axis fixes `x₀`, so an
axisymmetric field has `u(x₀)₂ = 0` (`IsAxisymmetric.apply_two_eq_zero`). This component is
affine in the coefficients, `c + ε ∑ ξₙ bₙ` (`initialVelocity_apply_two`). The constant mode
`Ψ = e_y` has `b = ∂ₓχ(x₀)`, which is non-zero for a suitable `r` by the mean value theorem.
That coefficient is uniform and independent of all the others, so the affine expression hits
any fixed value with probability `0` (`measure_coord_mul_add_eq`). -/

/-- For every non-zero perturbation size, almost every initial velocity breaks the axial
symmetry. -/
theorem ae_not_isAxisymmetric_initialVelocity (hε : ε ≠ 0) :
    ∀ᵐ ξ ∂fourierCoeffMeasure, ¬ IsAxisymmetric (initialVelocity ε ξ) := by
  obtain ⟨r, hr, hne⟩ := exists_fderiv_perturbationCutoff_ne_zero
  have hx₀ : r • (𝐞 0) ∈ punctured := smul_single_zero_mem_punctured (by linarith [hr.1])
  set b := modeWeight (r • 𝐞 0)
  have hb : b unitMode ≠ 0 := by
    simp only [b, modeWeight_unitMode]
    exact hne
  set H : FourierCoeffs → ℝ := fun ξ => ∑' n, if n = unitMode then 0 else clampUnit (ξ n) * b n
  have hs : perturbationScale ε ≠ 0 := perturbationScale_ne_zero hε
  have hZ := measure_coord_mul_add_eq unitMode
    (measurable_tsum_other unitMode (summable_modeWeight (r • 𝐞 0))) hb
    (a := -baseFlow (r • 𝐞 0) 2 / perturbationScale ε)
  filter_upwards [ae_mem_Icc, measure_eq_zero_iff_ae_notMem.mp hZ] with ξ hξ hZξ haxis
  apply hZξ
  have h0 := haxis.apply_two_eq_zero r
  rw [initialVelocity_apply_two hξ hx₀] at h0
  have hsplit : ∑' n, ξ n * b n = ξ unitMode * b unitMode + H ξ := by
    rw [(summable_mul_modeWeight (fun n => abs_le.mpr (hξ n)) _).tsum_eq_add_tsum_ite unitMode]
    congr 1
    refine tsum_congr fun n => ?_
    split_ifs
    · rfl
    · rw [clampUnit_of_mem (hξ n)]
  change ξ unitMode * b unitMode + H ξ = -baseFlow (r • 𝐞 0) 2 / perturbationScale ε
  rw [← hsplit, eq_div_iff hs]
  linarith

/-! ### Reduction to a single run -/

/-- Suppose that for all small `ε > 0` the statistic `X` converges to the same number `s` for
almost every initial velocity (the conjecture in the blog post). If `X` is also measurable and
uniformly bounded (a sufficient uniform-integrability condition), then its ensemble limit exists
and equals `s`, the value of a single run. -/
theorem hasEnsembleLimit_of_ae_tendsto {X : (ℝ³ → ℝ³) → ℝ → ℝ} {s : ℝ}
    (hlim : ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ ξ ∂fourierCoeffMeasure,
      Tendsto (X (initialVelocity ε ξ)) atTop (𝓝 s))
    (hmeas : ∀ᶠ ε in 𝓝[>] 0, ∀ T,
      AEStronglyMeasurable (fun ξ => X (initialVelocity ε ξ) T) fourierCoeffMeasure)
    (hbound : ∀ᶠ ε in 𝓝[>] 0, ∃ C, ∀ T > 0, ∀ᵐ ξ ∂fourierCoeffMeasure,
      ‖X (initialVelocity ε ξ) T‖ ≤ C) :
    HasEnsembleLimit X s := by
  refine ⟨fun _ => s, ?_, tendsto_const_nhds⟩
  filter_upwards [hlim, hmeas, hbound] with ε hlim hmeas ⟨C, hC⟩
  refine ⟨fun T hT => Integrable.of_bound (hmeas T) C (hC T hT), ?_⟩
  have h := tendsto_integral_filter_of_dominated_convergence (μ := fourierCoeffMeasure)
    (l := atTop) (F := fun T ξ => X (initialVelocity ε ξ) T) (f := fun _ => s)
    (fun _ => C) (Eventually.of_forall hmeas)
    ((eventually_gt_atTop 0).mono hC) (integrable_const C) hlim
  simpa using h

end SphereDrag
