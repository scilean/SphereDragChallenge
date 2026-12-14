import SphereDragChallenge.SphereDrag

/-!
# Sanity checks for the sphere-drag challenge: technical lemmas

Supporting lemmas for `SphereDragChallenge.SanityChecks`, which states and proves the main claims.

* Curl as a linear function of the Jacobian, and `∇ ⬝ (∇ × A) = 0`.
* Summability of the Fourier weights `e^{-|k|} |k|^j` over `ℤ³`.
* Smoothness of the perturbation potential (`contDiff_tsum`).
* The initial velocity as the curl of one smooth potential, its derivative on the sphere, and
  its value `e₁` far away.
* The 180° rotation about the axis, the radial slope of the cutoff, the affine dependence of
  the velocity on the Fourier coefficients, and independence of one coefficient from the rest.
-/

open ContDiff Set InnerProductSpace MeasureTheory ProbabilityTheory Filter Topology Metric

namespace SphereDrag

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

local notation "𝐞" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)

variable {ε : ℝ}

/-! ### Names for the parts of the initial velocity

`initialVelocity` is one self-contained definition. The proofs name its parts. -/

/-- Vector potential of the base flow, `f(|x|) ⬝ (e₁ × x) / 2` with `f(r) = s(r - 1)`, where
`s` is the smooth transition from `0` (on `(-∞, 0]`) to `1` (on `[1, ∞)`). -/
noncomputable def baseFlowPotential (x : ℝ³) : ℝ³ :=
  Real.smoothTransition (‖x‖ - 1) • !₂[0, -x 2 / 2, x 1 / 2]

/-- Uniform distribution on `[-1, 1]`. -/
noncomputable def uniformOnUnitInterval : Measure ℝ :=
  (1 / 2 : ENNReal) • volume.restrict (Icc (-1) 1)

instance : IsProbabilityMeasure uniformOnUnitInterval := by
  constructor
  rw [uniformOnUnitInterval, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Real.volume_Icc]
  norm_num
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

instance : IsProbabilityMeasure fourierCoeffMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi fun _ : FourierMode => uniformOnUnitInterval)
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

theorem baseFlow_eq_curl : baseFlow = curl baseFlowPotential := rfl

theorem initialVelocity_eq (ξ : FourierCoeffs) (x : ℝ³) : initialVelocity ε ξ x = baseFlow x +
    perturbationScale ε • curl (fun y => perturbationCutoff y • perturbationPotential ξ y) x :=
  rfl

/-! ### Curl as a linear function of the Jacobian -/

/-- `curl A x = curlCLM (fderiv ℝ A x)`. -/
noncomputable def curlCLM : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun L => !₂[L (𝐞 1) 2 - L (𝐞 2) 1, L (𝐞 2) 0 - L (𝐞 0) 2, L (𝐞 0) 1 - L (𝐞 1) 0]
    map_add' := by
      intro L M
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c L
      ext i
      fin_cases i <;> simp <;> ring }

theorem curl_eq_curlCLM (A : ℝ³ → ℝ³) (x : ℝ³) : curl A x = curlCLM (fderiv ℝ A x) := rfl

theorem contDiffOn_curl {A : ℝ³ → ℝ³} {U : Set ℝ³} (hA : ContDiffOn ℝ ∞ A U) (hU : IsOpen U) :
    ContDiffOn ℝ ∞ (curl A) U := by
  have h := hA.fderiv_of_isOpen hU (m := ∞) (by simp)
  exact curlCLM.contDiff.comp_contDiffOn h

theorem curl_eq_zero_of_fderiv_eq_zero {A : ℝ³ → ℝ³} {x : ℝ³} (h : fderiv ℝ A x = 0) :
    curl A x = 0 := by
  rw [curl_eq_curlCLM, h, map_zero]

/-- The trace of an endomorphism of `ℝ³` is the sum of its diagonal entries. -/
theorem trace_eq_sum (T : ℝ³ →L[ℝ] ℝ³) :
    LinearMap.trace ℝ ℝ³ (T : ℝ³ →ₗ[ℝ] ℝ³) = ∑ i, T (𝐞 i) i := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- `∇ ⬝ (∇ × A) = 0` at points where `A` is `C²`. -/
theorem divergence_curl {A : ℝ³ → ℝ³} {x : ℝ³} (hA : ContDiffAt ℝ 2 A x) :
    divergence (curl A) x = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ A) x :=
    (hA.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcurl : curl A = fun y => curlCLM (fderiv ℝ A y) := rfl
  have hD : fderiv ℝ (curl A) x = curlCLM.comp (fderiv ℝ (fderiv ℝ A) x) := by
    rw [hcurl]
    exact (curlCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have hsymm := hA.isSymmSndFDerivAt (by simp)
  rw [divergence, hD, trace_eq_sum, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply, curlCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [hsymm (𝐞 0) (𝐞 1), hsymm (𝐞 0) (𝐞 2), hsymm (𝐞 1) (𝐞 2)]
  simp

/-! ### Summability of the Fourier weights -/

theorem summable_exp_neg_mul_abs_int {a : ℝ} (ha : 0 < a) :
    Summable fun z : ℤ => Real.exp (-(a * |(z : ℝ)|)) := by
  have h : Summable fun n : ℕ => Real.exp (n * (-a)) :=
    Real.summable_exp_nat_mul_iff.mpr (by linarith)
  apply Summable.of_nat_of_neg
  · convert h using 2 with n
    push_cast
    rw [abs_of_nonneg (by positivity)]
    ring_nf
  · convert h using 2 with n
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring_nf

/-- Fourier modes split as `ℤ³ × (Fin 3 × Bool)`. -/
def fourierModeEquiv : ((ℤ × ℤ × ℤ) × (Fin 3 × Bool)) ≃ FourierMode where
  toFun p := (![p.1.1, p.1.2.1, p.1.2.2], p.2)
  invFun n := ((n.1 0, n.1 1, n.1 2), n.2)
  left_inv p := rfl
  right_inv n := by
    ext i
    · fin_cases i <;> rfl
    · rfl
    · rfl

theorem abs_le_norm_waveVector (n : FourierMode) (i : Fin 3) :
    |(n.1 i : ℝ)| ≤ ‖n.waveVector‖ := by
  have := PiLp.norm_apply_le n.waveVector i
  fin_cases i <;> simpa [FourierMode.waveVector] using this

theorem summable_exp_neg_mul_norm_waveVector {a : ℝ} (ha : 0 < a) :
    Summable fun n : FourierMode => Real.exp (-(a * ‖n.waveVector‖)) := by
  have he : Summable fun z : ℤ => Real.exp (-(a / 3 * |(z : ℝ)|)) :=
    summable_exp_neg_mul_abs_int (by positivity)
  have h3 : Summable fun p : ℤ × ℤ × ℤ => Real.exp (-(a / 3 * |(p.1 : ℝ)|)) *
      (Real.exp (-(a / 3 * |(p.2.1 : ℝ)|)) * Real.exp (-(a / 3 * |(p.2.2 : ℝ)|))) :=
    Summable.mul_of_nonneg he (Summable.mul_of_nonneg he he (fun _ => by positivity)
      (fun _ => by positivity)) (fun _ => by positivity) (fun _ => by positivity)
  have h1 : Summable fun _ : Fin 3 × Bool => (1 : ℝ) := (hasSum_fintype _).summable
  have hg := Summable.mul_of_nonneg h3 h1 (fun _ => by positivity) (fun _ => zero_le_one)
  have hf : Summable fun n : FourierMode => Real.exp (-(a / 3 * |(n.1 0 : ℝ)|)) *
      (Real.exp (-(a / 3 * |(n.1 1 : ℝ)|)) * Real.exp (-(a / 3 * |(n.1 2 : ℝ)|))) := by
    rw [← fourierModeEquiv.summable_iff]
    refine hg.congr fun p => ?_
    rw [mul_one]
    rfl
  refine hf.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 := abs_le_norm_waveVector n 0
  have h1 := abs_le_norm_waveVector n 1
  have h2 := abs_le_norm_waveVector n 2
  nlinarith

/-- Summable bounds `e^{-|k|} |k|^j` for the derivatives of the Fourier terms. -/
theorem summable_fourierWeight (j : ℕ) :
    Summable fun n : FourierMode => Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j := by
  have h := Summable.mul_left (2 ^ j * (j.factorial : ℝ))
    (summable_exp_neg_mul_norm_waveVector (a := 1 / 2) (by norm_num))
  refine h.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  set r := ‖n.waveVector‖
  have hr : 0 ≤ r := norm_nonneg _
  have hexp := Real.pow_div_factorial_le_exp (x := r / 2) (by positivity) j
  have hfac : (0 : ℝ) < j.factorial := by positivity
  have hpow : r ^ j ≤ 2 ^ j * j.factorial * Real.exp (r / 2) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hexp
    nlinarith
  calc Real.exp (-r) * r ^ j ≤ Real.exp (-r) * (2 ^ j * j.factorial * Real.exp (r / 2)) := by
        gcongr
    _ = 2 ^ j * j.factorial * Real.exp (-(1 / 2 * r)) := by
        rw [mul_comm, mul_assoc, ← Real.exp_add]
        ring_nf

theorem perturbationNormalization_pos : 0 < perturbationNormalization := by
  have hs : Summable fun n : FourierMode => Real.exp (-‖n.waveVector‖) * (1 + ‖n.waveVector‖) :=
    ((summable_fourierWeight 0).add (summable_fourierWeight 1)).congr fun n => by ring
  exact hs.tsum_pos (fun _ => by positivity) (fun _ => 0, 0, false) (by positivity)

theorem perturbationScale_ne_zero (hε : ε ≠ 0) : perturbationScale ε ≠ 0 :=
  div_ne_zero hε perturbationNormalization_pos.ne'

/-! ### Smoothness of the perturbation potential -/

/-- The waveform of a Fourier mode, `sin` or `cos`. -/
noncomputable def FourierMode.wave (n : FourierMode) : ℝ → ℝ :=
  if n.2.2 then Real.sin else Real.cos

theorem FourierMode.contDiff_wave (n : FourierMode) : ContDiff ℝ ∞ n.wave := by
  unfold FourierMode.wave
  split_ifs
  exacts [Real.contDiff_sin, Real.contDiff_cos]

theorem FourierMode.norm_iteratedFDeriv_wave_le (n : FourierMode) (j : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ j n.wave y‖ ≤ 1 := by
  unfold FourierMode.wave
  split_ifs
  · simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_sin_le_one j y
  · simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using Real.abs_iteratedDeriv_cos_le_one j y

/-- The term of mode `n` with coefficient `c`, `e^{-|k|} c wave(k ⬝ x) eₘ`. -/
noncomputable def fourierTerm (n : FourierMode) (c : ℝ) (x : ℝ³) : ℝ³ :=
  (Real.exp (-‖n.waveVector‖) * c * n.wave (inner ℝ n.waveVector x)) • 𝐞 n.2.1

theorem perturbationPotential_eq (ξ : FourierCoeffs) :
    perturbationPotential ξ = fun x => ∑' n, fourierTerm n (ξ n) x := by
  funext x
  unfold perturbationPotential fourierTerm FourierMode.wave
  congr 1
  funext n
  split_ifs <;> rfl

theorem fourierTerm_eq_comp (n : FourierMode) (c : ℝ) :
    fourierTerm n c = ((Real.exp (-‖n.waveVector‖) * c) •
      ContinuousLinearMap.toSpanSingleton ℝ (𝐞 n.2.1)) ∘ (n.wave ∘ innerSL ℝ n.waveVector) := by
  funext x
  simp [fourierTerm, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm]

theorem contDiff_fourierTerm (n : FourierMode) (c : ℝ) : ContDiff ℝ ∞ (fourierTerm n c) := by
  rw [fourierTerm_eq_comp]
  exact (ContinuousLinearMap.contDiff _).comp
    (n.contDiff_wave.comp (ContinuousLinearMap.contDiff _))

theorem norm_iteratedFDeriv_fourierTerm_le (n : FourierMode) (c : ℝ) (j : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ j (fourierTerm n c) x‖ ≤
      |c| * (Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j) := by
  rw [fourierTerm_eq_comp]
  have hw : ContDiff ℝ ∞ (n.wave ∘ innerSL ℝ n.waveVector) :=
    n.contDiff_wave.comp (ContinuousLinearMap.contDiff _)
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ hw.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  rw [(innerSL ℝ n.waveVector).iteratedFDeriv_comp_right n.contDiff_wave x
    (by exact_mod_cast le_top)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j n.wave (innerSL ℝ n.waveVector x)) fun _ => innerSL ℝ n.waveVector
  have h2 := n.norm_iteratedFDeriv_wave_le j (innerSL ℝ n.waveVector x)
  simp only [innerSL_apply_norm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
  rw [norm_smul, ContinuousLinearMap.norm_toSpanSingleton, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-‖n.waveVector‖) * |c| * ‖(iteratedFDeriv ℝ j n.wave
          (innerSL ℝ n.waveVector x)).compContinuousLinearMap fun _ => innerSL ℝ n.waveVector‖
      ≤ Real.exp (-‖n.waveVector‖) * |c| * (1 * ‖n.waveVector‖ ^ j) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = |c| * (Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j) := by ring

theorem norm_iteratedFDeriv_fourierTerm_le_weight {c : ℝ} (hc : c ∈ Icc (-1) 1) (n : FourierMode)
    (j : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ j (fourierTerm n c) x‖ ≤ Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j := by
  refine (norm_iteratedFDeriv_fourierTerm_le n c j x).trans ?_
  have : |c| ≤ 1 := abs_le.mpr hc
  have : 0 ≤ Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j := by positivity
  nlinarith

/-- For coefficients in `[-1, 1]` the perturbation potential is smooth. -/
theorem contDiff_perturbationPotential {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) :
    ContDiff ℝ ∞ (perturbationPotential ξ) := by
  have hv : ∀ j : ℕ, ((j : ℕ∞) ≤ ⊤) → Summable
      (fun n : FourierMode => Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ j) :=
    fun j _ => summable_fourierWeight j
  have h : ContDiff ℝ (⊤ : ℕ∞) fun x => ∑' n, fourierTerm n (ξ n) x := by
    apply contDiff_tsum (fun n => contDiff_fourierTerm n (ξ n)) hv
    intro j n x _
    exact norm_iteratedFDeriv_fourierTerm_le_weight (hξ n) n j x
  rw [perturbationPotential_eq]
  exact h

/-! ### The total vector potential -/

/-- The linear map `x ↦ e₁ × x / 2`, with `curl = e₁`. -/
noncomputable def axialPotential : ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.toContinuousLinearMap
  { toFun := fun x => !₂[0, -x 2 / 2, x 1 / 2]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp <;> ring }

theorem axialPotential_apply (x : ℝ³) : axialPotential x = !₂[0, -x 2 / 2, x 1 / 2] := rfl

theorem curl_axialPotential (x : ℝ³) : curl axialPotential x = e₁ := by
  rw [curl_eq_curlCLM, ContinuousLinearMap.fderiv]
  ext i
  fin_cases i
  · simp [curlCLM, axialPotential_apply, e₁]
    norm_num
  · simp [curlCLM, axialPotential_apply, e₁]
  · simp [curlCLM, axialPotential_apply, e₁]

/-- Radial factor of the base-flow potential. -/
noncomputable def baseFlowFactor (x : ℝ³) : ℝ := Real.smoothTransition (‖x‖ - 1)

theorem baseFlowPotential_eq :
    baseFlowPotential = fun x => baseFlowFactor x • axialPotential x := rfl

/-- The vector potential of the whole initial velocity, `f(|x|) (e₁ × x)/2 + (ε / N) χ Ψ_ξ`. -/
noncomputable def totalPotential (ε : ℝ) (ξ : FourierCoeffs) (x : ℝ³) : ℝ³ :=
  baseFlowPotential x + perturbationScale ε • (perturbationCutoff x • perturbationPotential ξ x)

/-- The punctured space `ℝ³ \ {0}`, an open set containing the closed fluid domain on which the
norm is smooth. -/
def punctured : Set ℝ³ := {0}ᶜ

theorem isOpen_punctured : IsOpen punctured := isOpen_compl_singleton

theorem closedFluidDomain_subset_punctured : closedFluidDomain ⊆ punctured := by
  intro x hx h0
  simp only [closedFluidDomain, mem_compl_iff, mem_ball, dist_zero_right, not_lt] at hx
  rw [mem_singleton_iff.mp h0, norm_zero] at hx
  norm_num at hx

theorem contDiffOn_norm_punctured : ContDiffOn ℝ ∞ (fun x : ℝ³ => ‖x‖) punctured :=
  fun _ hx => (contDiffAt_norm ℝ hx).contDiffWithinAt

theorem contDiffOn_baseFlowFactor : ContDiffOn ℝ ∞ baseFlowFactor punctured :=
  Real.smoothTransition.contDiff.comp_contDiffOn (contDiffOn_norm_punctured.sub contDiffOn_const)

theorem contDiffOn_perturbationCutoff : ContDiffOn ℝ ∞ perturbationCutoff punctured := by
  unfold perturbationCutoff
  exact (Real.smoothTransition.contDiff.comp_contDiffOn
    (contDiffOn_const.mul (contDiffOn_norm_punctured.sub contDiffOn_const))).mul
    (Real.smoothTransition.contDiff.comp_contDiffOn
      (contDiffOn_const.sub contDiffOn_norm_punctured))

theorem contDiffOn_totalPotential {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) :
    ContDiffOn ℝ ∞ (totalPotential ε ξ) punctured := by
  unfold totalPotential
  rw [baseFlowPotential_eq]
  exact (contDiffOn_baseFlowFactor.smul axialPotential.contDiff.contDiffOn).add
    ((contDiffOn_perturbationCutoff.smul
      (contDiff_perturbationPotential hξ).contDiffOn).const_smul (perturbationScale ε))

theorem contDiffOn_baseFlowPotential : ContDiffOn ℝ ∞ baseFlowPotential punctured := by
  rw [baseFlowPotential_eq]
  exact contDiffOn_baseFlowFactor.smul axialPotential.contDiff.contDiffOn

theorem contDiffOn_cutoffPotential {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) :
    ContDiffOn ℝ ∞ (fun y => perturbationCutoff y • perturbationPotential ξ y) punctured :=
  contDiffOn_perturbationCutoff.smul (contDiff_perturbationPotential hξ).contDiffOn

theorem differentiableAt_of_contDiffOn_punctured {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ³ → F} (hf : ContDiffOn ℝ ∞ f punctured) {x : ℝ³}
    (hx : x ∈ punctured) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (isOpen_punctured.mem_nhds hx)).differentiableAt (by simp)

theorem initialVelocity_eq_curl {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) {x : ℝ³}
    (hx : x ∈ punctured) : initialVelocity ε ξ x = curl (totalPotential ε ξ) x := by
  have h1 := differentiableAt_of_contDiffOn_punctured contDiffOn_baseFlowPotential hx
  have h2 := differentiableAt_of_contDiffOn_punctured (contDiffOn_cutoffPotential hξ) hx
  rw [curl_eq_curlCLM]
  unfold totalPotential
  have h3 : DifferentiableAt ℝ
      (fun y => perturbationScale ε • (perturbationCutoff y • perturbationPotential ξ y)) x :=
    h2.fun_const_smul _
  rw [fderiv_fun_add h1 h3, fderiv_fun_const_smul h2]
  simp [initialVelocity_eq, baseFlow_eq_curl, curl_eq_curlCLM]

theorem initialVelocity_eventuallyEq_curl {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1)
    {x : ℝ³} (hx : x ∈ punctured) : initialVelocity ε ξ =ᶠ[𝓝 x] curl (totalPotential ε ξ) :=
  Filter.eventually_of_mem (isOpen_punctured.mem_nhds hx) fun _ hy => initialVelocity_eq_curl hξ hy

theorem contDiffOn_initialVelocity {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) :
    ContDiffOn ℝ ∞ (initialVelocity ε ξ) punctured :=
  (contDiffOn_curl (contDiffOn_totalPotential hξ) isOpen_punctured).congr
    fun _ hy => initialVelocity_eq_curl hξ hy

theorem fluidDomain_subset_punctured : fluidDomain ⊆ punctured := by
  intro x hx
  apply closedFluidDomain_subset_punctured
  simp only [fluidDomain, closedFluidDomain, mem_compl_iff, mem_closedBall, mem_ball,
    dist_zero_right, not_le, not_lt] at hx ⊢
  exact hx.le

theorem sphere_subset_punctured : sphere (0 : ℝ³) 1 ⊆ punctured := by
  intro x hx
  apply closedFluidDomain_subset_punctured
  simp only [closedFluidDomain, mem_sphere, mem_compl_iff, mem_ball,
    dist_zero_right, not_lt] at hx ⊢
  exact hx.ge

theorem divergence_initialVelocity {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) {x : ℝ³}
    (hx : x ∈ punctured) : divergence (initialVelocity ε ξ) x = 0 := by
  rw [divergence, (initialVelocity_eventuallyEq_curl hξ hx).fderiv_eq]
  exact divergence_curl
    (((contDiffOn_totalPotential hξ).contDiffAt (isOpen_punctured.mem_nhds hx)).of_le (by simp))

/-- A product `φ • G` has zero derivative where the non-negative factor `φ` vanishes. -/
theorem fderiv_smul_eq_zero {φ : ℝ³ → ℝ} {G : ℝ³ → ℝ³} {x : ℝ³} (hφ : DifferentiableAt ℝ φ x)
    (hG : DifferentiableAt ℝ G x) (hnonneg : ∀ y, 0 ≤ φ y) (h0 : φ x = 0) :
    fderiv ℝ (fun y => φ y • G y) x = 0 := by
  have hmin : IsLocalMin φ x := Filter.Eventually.of_forall fun y => h0 ▸ hnonneg y
  rw [fderiv_fun_smul hφ hG, hmin.fderiv_eq_zero, h0]
  simp

theorem fderiv_totalPotential_eq_zero {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) {x : ℝ³}
    (hx : x ∈ sphere (0 : ℝ³) 1) : fderiv ℝ (totalPotential ε ξ) x = 0 := by
  have hp := sphere_subset_punctured hx
  have hnorm : ‖x‖ = 1 := by simpa using hx
  have hb : fderiv ℝ baseFlowPotential x = 0 := by
    rw [baseFlowPotential_eq]
    exact fderiv_smul_eq_zero
      (differentiableAt_of_contDiffOn_punctured contDiffOn_baseFlowFactor hp)
      axialPotential.differentiableAt
      (fun _ => Real.smoothTransition.nonneg _) (by simp [baseFlowFactor, hnorm])
  have hc : fderiv ℝ (fun y => perturbationCutoff y • perturbationPotential ξ y) x = 0 :=
    fderiv_smul_eq_zero
      (differentiableAt_of_contDiffOn_punctured contDiffOn_perturbationCutoff hp)
      ((contDiff_perturbationPotential hξ).differentiable (by simp) x)
      (fun _ => mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      (by simp [perturbationCutoff, hnorm])
  have h1 := differentiableAt_of_contDiffOn_punctured contDiffOn_baseFlowPotential hp
  have h2 := differentiableAt_of_contDiffOn_punctured (contDiffOn_cutoffPotential hξ) hp
  unfold totalPotential
  have h3 : DifferentiableAt ℝ
      (fun y => perturbationScale ε • (perturbationCutoff y • perturbationPotential ξ y)) x :=
    h2.fun_const_smul _
  rw [fderiv_fun_add h1 h3, fderiv_fun_const_smul h2, hb, hc]
  simp

theorem totalPotential_eventuallyEq_axialPotential (ξ : FourierCoeffs) {x : ℝ³} (hx : 4 < ‖x‖) :
    totalPotential ε ξ =ᶠ[𝓝 x] axialPotential := by
  have hopen : IsOpen {y : ℝ³ | 4 < ‖y‖} := isOpen_lt continuous_const continuous_norm
  filter_upwards [hopen.mem_nhds hx] with y (hy : 4 < ‖y‖)
  have h1 : Real.smoothTransition (‖y‖ - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (4 - ‖y‖) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [totalPotential, baseFlowPotential_eq, baseFlowFactor, perturbationCutoff, h1, h2]

theorem initialVelocity_eq_e₁ {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) {x : ℝ³}
    (hx : 4 < ‖x‖) : initialVelocity ε ξ x = e₁ := by
  have hp : x ∈ punctured := by
    intro h0
    rw [mem_singleton_iff.mp h0, norm_zero] at hx
    norm_num at hx
  rw [initialVelocity_eq_curl hξ hp, curl_eq_curlCLM,
    (totalPotential_eventuallyEq_axialPotential ξ hx).fderiv_eq, ← curl_eq_curlCLM,
    curl_axialPotential]

theorem memLp_initialVelocity_sub {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) :
    MemLp (fun x => initialVelocity ε ξ x - e₁) 2 (volume.restrict fluidDomain) := by
  set f := fun x => initialVelocity ε ξ x - e₁
  have hind : (closedBall (0 : ℝ³) 4).indicator f = f := by
    funext x
    by_cases hx : x ∈ closedBall (0 : ℝ³) 4
    · simp [hx]
    · have : 4 < ‖x‖ := by simpa using hx
      simp [hx, f, initialVelocity_eq_e₁ hξ this]
  have hB : MeasurableSet (closedBall (0 : ℝ³) 4) := measurableSet_closedBall
  rw [← hind, memLp_indicator_iff_restrict hB.nullMeasurableSet, Measure.restrict_restrict hB]
  set S := closedBall (0 : ℝ³) 4 ∩ fluidDomain
  have hS : MeasurableSet S :=
    hB.inter (isOpen_compl_iff.mpr isClosed_closedBall).measurableSet
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr (isBounded_closedBall.subset inter_subset_left).measure_lt_top.ne
  have hcont : ContinuousOn f punctured :=
    (contDiffOn_initialVelocity hξ).continuousOn.sub continuousOn_const
  have hK : IsCompact (closedBall (0 : ℝ³) 4 ∩ closedFluidDomain) :=
    (isCompact_closedBall 0 4).inter_right (isOpen_ball.isClosed_compl)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hcont.mono (inter_subset_right.trans closedFluidDomain_subset_punctured))
  refine MemLp.of_bound ((hcont.mono (inter_subset_right.trans fluidDomain_subset_punctured)
    ).aestronglyMeasurable hS) C ?_
  refine ae_restrict_of_forall_mem hS fun x hx => hC x ⟨hx.1, ?_⟩
  have := hx.2
  simp only [fluidDomain, closedFluidDomain, mem_compl_iff, mem_closedBall, mem_ball,
    dist_zero_right, not_le, not_lt] at this ⊢
  exact this.le

/-! ### Almost every initial velocity breaks the axial symmetry -/

/-- A pointwise summable series of measurable real functions is measurable. -/
theorem measurable_tsum_of_summable {α ι : Type*} {m : MeasurableSpace α} [Countable ι]
    {f : ι → α → ℝ} (hf : ∀ i, Measurable (f i)) (hs : ∀ a, Summable fun i => f i a) :
    Measurable fun a => ∑' i, f i a :=
  measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset ι))
    (fun s => Finset.measurable_sum s fun i _ => hf i)
    (tendsto_pi_nhds.mpr fun a => (hs a).hasSum)

/-- Rotation by `π` about the streamwise axis, `(x, y, z) ↦ (x, -y, -z)`. -/
noncomputable def halfTurn : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toFun x := !₂[x 0, -x 1, -x 2]
  invFun x := !₂[x 0, -x 1, -x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem halfTurn_apply (x : ℝ³) : halfTurn x = !₂[x 0, -x 1, -x 2] := rfl

theorem halfTurn_e₁ : halfTurn e₁ = e₁ := by
  ext i
  fin_cases i <;> simp [halfTurn_apply, e₁]

theorem det_halfTurn : LinearMap.det (halfTurn.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, halfTurn_apply]

/-- A velocity field is axisymmetric: it commutes with every rotation about the streamwise
axis. Swirl is allowed. Such data keeps its symmetry under the evolution. -/
def IsAxisymmetric (u : ℝ³ → ℝ³) : Prop :=
  ∀ R : ℝ³ ≃ₗᵢ[ℝ] ℝ³, R e₁ = e₁ → LinearMap.det (R.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³) = 1 →
    ∀ x, u (R x) = R (u x)

/-- An axisymmetric field has no `z`-component on the axis. -/
theorem IsAxisymmetric.apply_two_eq_zero {u : ℝ³ → ℝ³} (hu : IsAxisymmetric u) (t : ℝ) :
    u (t • 𝐞 0) 2 = 0 := by
  have hfix : halfTurn (t • 𝐞 0) = t • 𝐞 0 := by
    ext i
    fin_cases i <;> simp [halfTurn_apply]
  have h := hu halfTurn halfTurn_e₁ det_halfTurn (t • 𝐞 0)
  rw [hfix] at h
  have h2 := congrArg (fun v : ℝ³ => v 2) h
  simp only [halfTurn_apply] at h2
  simp at h2
  linarith

theorem norm_smul_single_zero {t : ℝ} (ht : 0 ≤ t) : ‖t • (𝐞 0)‖ = t := by
  rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg ht]

theorem smul_single_zero_mem_punctured {t : ℝ} (ht : 0 < t) : t • (𝐞 0) ∈ punctured := by
  intro h0
  have := norm_smul_single_zero ht.le
  rw [mem_singleton_iff.mp h0, norm_zero] at this
  linarith

/-- The cutoff has a non-zero radial slope somewhere on the axis between `1` and `3/2`. -/
theorem exists_fderiv_perturbationCutoff_ne_zero :
    ∃ r ∈ Ioo (1 : ℝ) (3 / 2), fderiv ℝ perturbationCutoff (r • 𝐞 0) (𝐞 0) ≠ 0 := by
  set h : ℝ → ℝ := fun t => perturbationCutoff (t • 𝐞 0)
  have hd : ∀ t > 0, HasDerivAt h (fderiv ℝ perturbationCutoff (t • 𝐞 0) (𝐞 0)) t := by
    intro t ht
    have := (differentiableAt_of_contDiffOn_punctured contDiffOn_perturbationCutoff
      (smul_single_zero_mem_punctured ht)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (𝐞 0))
    rw [one_smul] at this
    exact this
  have hcont : ContinuousOn h (Icc 1 (3 / 2)) := fun t ht =>
    (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun t => fderiv ℝ perturbationCutoff (t • 𝐞 0) (𝐞 0)) (by norm_num) hcont
    fun t ht => hd t (by linarith [ht.1])
  refine ⟨r, hr, ?_⟩
  have h1 : h 1 = 0 := by
    simp [h, perturbationCutoff]
  have h32 : h (3 / 2) = 1 := by
    simp only [h, perturbationCutoff, norm_smul_single_zero (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  rw [hslope, h1, h32]
  norm_num

theorem fourierTerm_eq_smul (n : FourierMode) (c : ℝ) :
    fourierTerm n c = fun x => c • fourierTerm n 1 x := by
  funext x
  simp only [fourierTerm, smul_smul]
  ring_nf

theorem norm_fderiv_fourierTerm_le {c : ℝ} (hc : c ∈ Icc (-1) 1) (n : FourierMode) (x : ℝ³) :
    ‖fderiv ℝ (fourierTerm n c) x‖ ≤ Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ 1 := by
  rw [← norm_iteratedFDeriv_one]
  exact norm_iteratedFDeriv_fourierTerm_le_weight hc n 1 x

theorem norm_fourierTerm_le {c : ℝ} (hc : c ∈ Icc (-1) 1) (n : FourierMode) (x : ℝ³) :
    ‖fourierTerm n c x‖ ≤ Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ 0 := by
  have := norm_iteratedFDeriv_fourierTerm_le_weight hc n 0 x
  rwa [norm_iteratedFDeriv_zero] at this

theorem one_mem_Icc : (1 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, le_rfl⟩

instance : CompleteSpace (ℝ³ →L[ℝ] ℝ³) := FiniteDimensional.complete ℝ _

/-- `D ↦ (curl-part from χ(x) D)₂`, the `z`-component contributed by a Jacobian of `Ψ`. -/
noncomputable def jacobianFunctional (x : ℝ³) : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (2 : Fin 3)).comp
    (curlCLM.comp (perturbationCutoff x • ContinuousLinearMap.id ℝ (ℝ³ →L[ℝ] ℝ³)))

/-- `v ↦ (curl-part from ∇χ(x) ⊗ v)₂ = ∂₀χ v₁ - ∂₁χ v₀`, the `z`-component contributed by a
value of `Ψ`. -/
noncomputable def valueFunctional (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  fderiv ℝ perturbationCutoff x (𝐞 0) • EuclideanSpace.proj (1 : Fin 3) -
    fderiv ℝ perturbationCutoff x (𝐞 1) • EuclideanSpace.proj (0 : Fin 3)

/-- Contribution of mode `n` (with unit coefficient) to `curl (χ Ψ)(x)₂`. -/
noncomputable def modeWeight (x : ℝ³) (n : FourierMode) : ℝ :=
  jacobianFunctional x (fderiv ℝ (fourierTerm n 1) x) + valueFunctional x (fourierTerm n 1 x)

theorem abs_modeWeight_le (x : ℝ³) (n : FourierMode) :
    |modeWeight x n| ≤ ‖jacobianFunctional x‖ * (Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ 1)
      + ‖valueFunctional x‖ * (Real.exp (-‖n.waveVector‖) * ‖n.waveVector‖ ^ 0) := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((jacobianFunctional x).le_opNorm _).trans
      (by gcongr; exact norm_fderiv_fourierTerm_le one_mem_Icc n x)
  · exact ((valueFunctional x).le_opNorm _).trans
      (by gcongr; exact norm_fourierTerm_le one_mem_Icc n x)

theorem summable_modeWeight (x : ℝ³) : Summable fun n => |modeWeight x n| :=
  ((Summable.mul_left _ (summable_fourierWeight 1)).add
    (Summable.mul_left _ (summable_fourierWeight 0))).of_nonneg_of_le (fun _ => abs_nonneg _)
    (abs_modeWeight_le x)

theorem summable_mul_modeWeight {ξ : FourierCoeffs} (hξ : ∀ n, |ξ n| ≤ 1) (x : ℝ³) :
    Summable fun n => ξ n * modeWeight x n :=
  (summable_modeWeight x).of_norm_bounded fun n => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hξ n)

/-- The `z`-component of the initial velocity is affine in the Fourier coefficients. -/
theorem initialVelocity_apply_two {ξ : FourierCoeffs} (hξ : ∀ n, ξ n ∈ Icc (-1) 1) {x : ℝ³}
    (hx : x ∈ punctured) :
    initialVelocity ε ξ x 2 =
      baseFlow x 2 + perturbationScale ε * ∑' n, ξ n * modeWeight x n := by
  have hΨ : perturbationPotential ξ = fun y => ∑' n, ξ n • fourierTerm n 1 y := by
    rw [perturbationPotential_eq]
    funext y
    exact tsum_congr fun n => by rw [fourierTerm_eq_smul n (ξ n)]
  have hsumD : Summable fun n => ξ n • fderiv ℝ (fourierTerm n 1) x :=
    (summable_fourierWeight 1).of_norm_bounded fun n => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (hξ n))).trans
        (norm_fderiv_fourierTerm_le one_mem_Icc n x)
  have hsumv : Summable fun n => ξ n • fourierTerm n 1 x :=
    (summable_fourierWeight 0).of_norm_bounded fun n => by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr (hξ n))).trans
        (norm_fourierTerm_le one_mem_Icc n x)
  have hDΨ : fderiv ℝ (perturbationPotential ξ) x =
      ∑' n, ξ n • fderiv ℝ (fourierTerm n 1) x := by
    rw [perturbationPotential_eq, fderiv_tsum (summable_fourierWeight 1)
      (fun n => (contDiff_fourierTerm n (ξ n)).differentiable (by simp))
      (fun n y => norm_fderiv_fourierTerm_le (hξ n) n y)
      ((summable_fourierWeight 0).of_norm_bounded fun n => norm_fourierTerm_le (hξ n) n x)]
    refine tsum_congr fun n => ?_
    rw [fourierTerm_eq_smul n (ξ n), fderiv_fun_const_smul
      ((contDiff_fourierTerm n 1).differentiable (by simp) x)]
  have hcurl : curl (fun y => perturbationCutoff y • perturbationPotential ξ y) x 2 =
      jacobianFunctional x (fderiv ℝ (perturbationPotential ξ) x) +
        valueFunctional x (perturbationPotential ξ x) := by
    rw [curl_eq_curlCLM, fderiv_fun_smul
      (differentiableAt_of_contDiffOn_punctured contDiffOn_perturbationCutoff hx)
      ((contDiff_perturbationPotential hξ).differentiable (by simp) x), map_add]
    simp [jacobianFunctional, valueFunctional, curlCLM]
  have hval : perturbationPotential ξ x = ∑' n, ξ n • fourierTerm n 1 x := by rw [hΨ]
  have hξ' : ∀ n, |ξ n| ≤ 1 := fun n => abs_le.mpr (hξ n)
  simp only [initialVelocity_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcurl, hDΨ, hval, (jacobianFunctional x).map_tsum hsumD,
    (valueFunctional x).map_tsum hsumv, ← (hsumD.mapL _).tsum_add (hsumv.mapL _)]
  congr 2
  refine tsum_congr fun n => ?_
  simp [modeWeight, mul_add]

/-- The constant mode `Ψ = e_y` (wave vector `0`, `y`-component, `cos`). -/
def unitMode : FourierMode := (fun _ => 0, 1, false)

theorem fourierTerm_unitMode : fourierTerm unitMode 1 = fun _ => 𝐞 1 := by
  have h0 : (!₂[0, 0, 0] : ℝ³) = 0 := by
    ext i
    fin_cases i <;> simp
  funext x
  simp [fourierTerm, unitMode, FourierMode.waveVector, FourierMode.wave, h0]

theorem modeWeight_unitMode (x : ℝ³) :
    modeWeight x unitMode = fderiv ℝ perturbationCutoff x (𝐞 0) := by
  simp [modeWeight, fourierTerm_unitMode, valueFunctional]

theorem uniformOnUnitInterval_singleton (a : ℝ) : uniformOnUnitInterval {a} = 0 := by
  simp only [uniformOnUnitInterval, Measure.smul_apply,
    Measure.restrict_apply (measurableSet_singleton a)]
  rw [measure_mono_null inter_subset_left (Real.volume_singleton (a := a)), smul_zero]

theorem uniformOnUnitInterval_compl_Icc : uniformOnUnitInterval (Icc (-1) 1)ᶜ = 0 := by
  simp [uniformOnUnitInterval, Measure.restrict_apply measurableSet_Icc.compl]

theorem map_eval_fourierCoeffMeasure (n : FourierMode) :
    fourierCoeffMeasure.map (fun ξ => ξ n) = uniformOnUnitInterval :=
  Measure.infinitePi_map_eval (fun _ => uniformOnUnitInterval) n

/-- Almost surely every Fourier coefficient lies in `[-1, 1]`. -/
theorem ae_mem_Icc : ∀ᵐ ξ ∂fourierCoeffMeasure, ∀ n, ξ n ∈ Icc (-1) 1 := by
  refine ae_all_iff.mpr fun n => ae_iff.mpr ?_
  have h := map_eval_fourierCoeffMeasure n
  rw [← uniformOnUnitInterval_compl_Icc, ← h,
    Measure.map_apply (measurable_pi_apply n) measurableSet_Icc.compl]
  rfl

/-- The σ-algebra generated by all coordinates except `n₀`. -/
abbrev otherCoordinates (n₀ : FourierMode) : MeasurableSpace FourierCoeffs :=
  ⨆ i ∈ ({n₀}ᶜ : Set FourierMode),
    MeasurableSpace.comap (fun ξ : FourierCoeffs => ξ i) inferInstance

/-- If `H` depends only on the coordinates other than `n₀`, then `ξ n₀ b + H ξ` takes any given
value with probability zero: the coordinate `ξ n₀` is independent of `H` and has no atoms. -/
theorem measure_coord_mul_add_eq (n₀ : FourierMode) {H : FourierCoeffs → ℝ}
    (hH : Measurable[otherCoordinates n₀] H) {a b : ℝ} (hb : b ≠ 0) :
    fourierCoeffMeasure {ξ | ξ n₀ * b + H ξ = a} = 0 := by
  have hindep : iIndepFun (fun i (ξ : FourierCoeffs) => ξ i) fourierCoeffMeasure :=
    iIndepFun_infinitePi (P := fun _ => uniformOnUnitInterval) (X := fun _ x => x)
      (fun _ => measurable_id)
  rw [iIndepFun_iff_iIndep] at hindep
  have hsplit := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hindep
    (disjoint_compl_right (a := ({n₀} : Set FourierMode)))
  have hXH : IndepFun (fun ξ : FourierCoeffs => ξ n₀) H fourierCoeffMeasure := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hsplit ?_) hH.comap_le
    exact le_iSup₂_of_le n₀ (mem_singleton n₀) le_rfl
  have hHm : Measurable H :=
    hH.mono (iSup₂_le fun i _ => (measurable_pi_apply i).comap_le) le_rfl
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply n₀).aemeasurable
    hHm.aemeasurable).mp hXH
  have hW : MeasurableSet {p : ℝ × ℝ | p.1 * b + p.2 = a} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have hpre : {ξ : FourierCoeffs | ξ n₀ * b + H ξ = a} =
      (fun ξ => (ξ n₀, H ξ)) ⁻¹' {p : ℝ × ℝ | p.1 * b + p.2 = a} := rfl
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply n₀).prodMk hHm) hW, hmap,
    Measure.prod_apply_symm hW, map_eval_fourierCoeffMeasure]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun t => ?_)
  refine measure_mono_null (fun s (hs : s * b + t = a) => ?_)
    (uniformOnUnitInterval_singleton ((a - t) / b))
  rw [mem_singleton_iff, eq_div_iff hb]
  linarith

/-- Clamp to `[-1, 1]`, the identity on the support of the coefficient law. -/
noncomputable def clampUnit (s : ℝ) : ℝ := max (-1) (min s 1)

theorem abs_clampUnit_le (s : ℝ) : |clampUnit s| ≤ 1 := by
  unfold clampUnit
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem clampUnit_of_mem {s : ℝ} (hs : s ∈ Icc (-1) 1) : clampUnit s = s := by
  unfold clampUnit
  rw [min_eq_left hs.2, max_eq_right hs.1]

/-- `∑_{n ≠ n₀} clamp(ξₙ) bₙ`, which depends only on the coordinates other than `n₀`. -/
theorem measurable_tsum_other (n₀ : FourierMode) {b : FourierMode → ℝ}
    (hb : Summable fun n => |b n|) :
    Measurable[otherCoordinates n₀] fun ξ : FourierCoeffs =>
      ∑' n, if n = n₀ then 0 else clampUnit (ξ n) * b n := by
  refine measurable_tsum_of_summable (fun n => ?_) fun ξ => ?_
  · by_cases hn : n = n₀
    · simp only [hn, ↓reduceIte]
      exact measurable_const
    · simp only [hn, ↓reduceIte]
      have hcoord : Measurable[otherCoordinates n₀] fun ξ : FourierCoeffs => ξ n :=
        Measurable.of_comap_le (le_iSup₂_of_le n hn le_rfl)
      have hclamp : Measurable clampUnit :=
        (continuous_const.max (continuous_id.min continuous_const)).measurable
      exact (hclamp.comp hcoord).mul_const _
  · refine hb.of_norm_bounded fun n => ?_
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_clampUnit_le _)

end SphereDrag
