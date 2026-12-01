import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped Interval

namespace BumpRisk

noncomputable def binomialV (t : ℝ) : ℝ := t * (1 - t)
noncomputable def localRate (J t : ℝ) : ℝ := 1 / J - binomialV t

/-- Scalar use of conditional Cramér–Rao and the conditional covariance
identity. The dropped term is bPrime²/(n*J). -/
theorem pointwise_risk (n t J b bPrime variance risk : ℝ)
    (hn : 0 < n) (hJ : 0 < J)
    (hCR : (n + bPrime)^2 / (n * J) ≤ variance)
    (hRisk : risk = variance + n * binomialV t -
      2 * binomialV t * (n + bPrime) + b^2) :
    n * localRate J t + 2 * localRate J t * bPrime + b^2 ≤ risk := by
  have hden := mul_pos hn hJ
  have hdecomp :
      (n + bPrime)^2 / (n * J) + n * binomialV t -
        2 * binomialV t * (n + bPrime) + b^2 =
      n * localRate J t + 2 * localRate J t * bPrime + b^2 +
        bPrime^2 / (n * J) := by
    unfold localRate
    field_simp [hn.ne', hJ.ne']
    ring
  have hnon := div_nonneg (sq_nonneg bPrime) hden.le
  linarith

/-- Integrated rate for a square bump π=φ². The error is a finite
continuous square, including when φ vanishes at an endpoint. -/
theorem integrated_square_bump (l u n : ℝ) (hlu : l ≤ u)
    (φ φ' r r' bias bias' risk : ℝ → ℝ)
    (hφ : ContinuousOn φ (Icc l u)) (hφ' : ContinuousOn φ' (Icc l u))
    (hr : ContinuousOn r (Icc l u)) (hr' : ContinuousOn r' (Icc l u))
    (hb : ContinuousOn bias (Icc l u)) (hb' : ContinuousOn bias' (Icc l u))
    (hφd : ∀ t ∈ Ioo l u, HasDerivAt φ (φ' t) t)
    (hrd : ∀ t ∈ Ioo l u, HasDerivAt r (r' t) t)
    (hbd : ∀ t ∈ Ioo l u, HasDerivAt bias (bias' t) t)
    (hleft : φ l = 0) (hright : φ u = 0)
    (hRiskInt : IntervalIntegrable (fun t => (φ t)^2 * risk t) volume l u)
    (hRisk : ∀ t ∈ Ioo l u, n*r t + 2*r t*bias' t + (bias t)^2 ≤ risk t) :
    n * (∫ t in l..u, (φ t)^2 * r t) -
      (∫ t in l..u, (2 * φ' t * r t + φ t * r' t)^2) ≤
      ∫ t in l..u, (φ t)^2 * risk t := by
  let L : ℝ → ℝ := fun t => (φ t)^2 * r t
  let S : ℝ → ℝ := fun t => 2 * φ' t * r t + φ t * r' t
  let L' : ℝ → ℝ := fun t => φ t * S t
  have hL : ContinuousOn L (Icc l u) := (hφ.pow 2).mul hr
  have hS : ContinuousOn S (Icc l u) :=
    ((continuousOn_const.mul hφ').mul hr).add (hφ.mul hr')
  have hL' := hφ.mul hS
  have hLd (t : ℝ) (ht : t ∈ Ioo l u) : HasDerivAt L (L' t) t := by
    convert ((hφd t ht).pow 2).mul (hrd t ht) using 1
    simp [L', S]
    ring
  have hparts : (∫ t in l..u, L t * bias' t) = -(∫ t in l..u, L' t * bias t) := by
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (show ContinuousOn L (uIcc l u) by simpa [uIcc_of_le hlu] using hL)
      (show ContinuousOn bias (uIcc l u) by simpa [uIcc_of_le hlu] using hb)
      (show ∀ t ∈ Ioo (min l u) (max l u), HasDerivAt L (L' t) t by
        simpa [min_eq_left hlu, max_eq_right hlu] using hLd)
      (show ∀ t ∈ Ioo (min l u) (max l u), HasDerivAt bias (bias' t) t by
        simpa [min_eq_left hlu, max_eq_right hlu] using hbd)
      (hL'.intervalIntegrable_of_Icc hlu) (hb'.intervalIntegrable_of_Icc hlu)
    simpa [L, hleft, hright] using H
  have hP : ContinuousOn (fun t => n * L t + 2 * (L t * bias' t) + ((φ t)^2 * (bias t)^2))
      (Icc l u) :=
    ((continuousOn_const.mul hL).add
      (continuousOn_const.mul (hL.mul hb'))).add ((hφ.pow 2).mul (hb.pow 2))
  have hMain := intervalIntegral.integral_mono_on_of_le_Ioo hlu
    (hP.intervalIntegrable_of_Icc hlu) hRiskInt (fun t ht => by
      have hh := mul_le_mul_of_nonneg_left (hRisk t ht) (sq_nonneg (φ t))
      dsimp [L]
      nlinarith only [hh])
  have hSq : (∫ t in l..u, 2 * (L' t * bias t) - (S t)^2) ≤
      ∫ t in l..u, (φ t)^2 * (bias t)^2 := by
    apply intervalIntegral.integral_mono_on hlu
      (((continuousOn_const.mul (hL'.mul hb)).sub (hS.pow 2)).intervalIntegrable_of_Icc hlu)
      (((hφ.pow 2).mul (hb.pow 2)).intervalIntegrable_of_Icc hlu)
    intro t _
    dsimp only [L']
    nlinarith only [sq_nonneg (φ t * bias t - S t)]
  have hi₁ : IntervalIntegrable (fun t => n * L t) volume l u :=
    (continuousOn_const.mul hL).intervalIntegrable_of_Icc hlu
  have hi₂ : IntervalIntegrable (fun t => 2 * (L t * bias' t)) volume l u :=
    (continuousOn_const.mul (hL.mul hb')).intervalIntegrable_of_Icc hlu
  have hi₃ : IntervalIntegrable (fun t => (φ t)^2 * (bias t)^2) volume l u :=
    ((hφ.pow 2).mul (hb.pow 2)).intervalIntegrable_of_Icc hlu
  rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃, intervalIntegral.integral_add hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hparts] at hMain
  rw [intervalIntegral.integral_sub
    ((continuousOn_const.mul (hL'.mul hb)).intervalIntegrable_of_Icc hlu)
    ((hS.pow 2).intervalIntegrable_of_Icc hlu),
    intervalIntegral.integral_const_mul] at hSq
  change n * (∫ t in l..u, L t) - (∫ t in l..u, (S t)^2) ≤ _
  linarith only [hSq, hMain]

/-- A square bump admits the quotient expression in the interior.
At a zero of φ the numerator vanishes, and Lean's quotient is zero. -/
theorem penalty_eq_square (φ S : ℝ) (hφ : φ ≠ 0) :
    (φ*S)^2 / φ^2 = S^2 := by
  field_simp

theorem penalty_at_zero (φ S : ℝ) (hφ : φ = 0) :
    (φ*S)^2 / φ^2 = 0 := by simp [hφ]

/-- The quotient penalty agrees with its continuous square extension
almost everywhere when φ is nonzero inside the support. -/
theorem penalty_integral_eq (l u : ℝ) (hlu : l ≤ u) (φ S : ℝ → ℝ)
    (hφ : ∀ t ∈ Ioo l u, φ t ≠ 0) :
    (∫ t in l..u, (φ t * S t)^2 / (φ t)^2) = ∫ t in l..u, (S t)^2 := by
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ u := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht ht'
  rw [uIoc_of_le hlu] at ht'
  exact penalty_eq_square _ _ (hφ t ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩)

theorem integrated_bump_quotient (l u n : ℝ) (hlu : l ≤ u)
    (φ φ' r r' bias bias' risk : ℝ → ℝ)
    (hφ : ContinuousOn φ (Icc l u)) (hφ' : ContinuousOn φ' (Icc l u))
    (hr : ContinuousOn r (Icc l u)) (hr' : ContinuousOn r' (Icc l u))
    (hb : ContinuousOn bias (Icc l u)) (hb' : ContinuousOn bias' (Icc l u))
    (hφd : ∀ t ∈ Ioo l u, HasDerivAt φ (φ' t) t)
    (hrd : ∀ t ∈ Ioo l u, HasDerivAt r (r' t) t)
    (hbd : ∀ t ∈ Ioo l u, HasDerivAt bias (bias' t) t)
    (hleft : φ l = 0) (hright : φ u = 0) (hφne : ∀ t ∈ Ioo l u, φ t ≠ 0)
    (hRiskInt : IntervalIntegrable (fun t => (φ t)^2 * risk t) volume l u)
    (hRisk : ∀ t ∈ Ioo l u, n*r t + 2*r t*bias' t + (bias t)^2 ≤ risk t) :
    n * (∫ t in l..u, (φ t)^2 * r t) -
      (∫ t in l..u, (φ t * (2 * φ' t * r t + φ t * r' t))^2 / (φ t)^2) ≤
      ∫ t in l..u, (φ t)^2 * risk t := by
  rw [penalty_integral_eq l u hlu φ (fun t => 2 * φ' t * r t + φ t * r' t) hφne]
  exact integrated_square_bump l u n hlu φ φ' r r' bias bias' risk
    hφ hφ' hr hr' hb hb' hφd hrd hbd hleft hright hRiskInt hRisk

/-- A quartic density on [l,u] is obtained by squaring this degree-two
amplitude. Its zero extension is a compactly supported C¹ density. -/
def quarticAmplitude (l u t : ℝ) : ℝ := (t-l)*(u-t)

theorem quarticAmplitude_derivative (l u t : ℝ) :
    HasDerivAt (quarticAmplitude l u) (u + l - 2*t) t := by
  have h₁ := (hasDerivAt_id t).sub_const l
  have h₂ := (hasDerivAt_id t).const_sub u
  convert h₁.mul h₂ using 1
  simp only [id_eq]
  ring

theorem quarticAmplitude_endpoints (l u : ℝ) :
    quarticAmplitude l u l = 0 ∧ quarticAmplitude l u u = 0 := by
  simp [quarticAmplitude]

theorem quarticAmplitude_pos {l u t : ℝ} (ht : t ∈ Ioo l u) :
    0 < quarticAmplitude l u t := mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)

/-- The raw quartic bump has exactly this positive normalization mass. -/
theorem quartic_mass (l u : ℝ) (hlu : l ≤ u) :
    (∫ t in l..u, (quarticAmplitude l u t)^2) = (u-l)^5/30 := by
  let F : ℝ → ℝ := fun t =>
    (t-l)^3 * (u-l)^2 / 3 - (t-l)^4 * (u-l) / 2 + (t-l)^5 / 5
  have hd (t : ℝ) : HasDerivAt F ((quarticAmplitude l u t)^2) t := by
    have H := (hasDerivAt_id t).sub_const l
    have d₃ := ((H.pow 3).mul_const ((u-l)^2)).div_const 3
    have d₄ := ((H.pow 4).mul_const (u-l)).div_const 2
    have d₅ := (H.pow 5).div_const 5
    convert (d₃.sub d₄).add d₅ using 1
    simp only [quarticAmplitude, id_eq]
    ring
  have hc : Continuous (fun t => (quarticAmplitude l u t)^2) := by
    unfold quarticAmplitude
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (hc.intervalIntegrable l u)]
  dsimp [F]
  ring

/-- A normalized quartic amplitude for a positive-width fixed interval. -/
noncomputable def normalizedAmplitude (l u t : ℝ) : ℝ :=
  Real.sqrt (30 / (u-l)^5) * quarticAmplitude l u t

theorem normalized_quartic_mass (l u : ℝ) (hlu : l < u) :
    (∫ t in l..u, (normalizedAmplitude l u t)^2) = 1 := by
  simp only [normalizedAmplitude, mul_pow]
  rw [intervalIntegral.integral_const_mul, quartic_mass l u hlu.le,
    Real.sq_sqrt (div_nonneg (by norm_num) (pow_nonneg (sub_nonneg.mpr hlu.le) 5))]
  have hu : 0 < (u-l)^5 := pow_pos (sub_pos.mpr hlu) 5
  field_simp [hu.ne', sub_ne_zero.mpr hlu.ne']

/-- For the normalized quartic, the integrable penalty uses this explicit
continuous square. Zero endpoints may be omitted from the quotient. -/
theorem quartic_penalty_finite (l u : ℝ) (hlu : l < u) (r r' : ℝ → ℝ)
    (hr : ContinuousOn r (Icc l u)) (hr' : ContinuousOn r' (Icc l u)) :
    let φ := normalizedAmplitude l u
    let ψ := fun t => Real.sqrt (30 / (u-l)^5) * (u + l - 2*t)
    let S := fun t => 2 * ψ t * r t + φ t * r' t
    IntervalIntegrable (fun t => (φ t*S t)^2 / (φ t)^2) volume l u := by
  let φ := normalizedAmplitude l u
  let ψ := fun t => Real.sqrt (30 / (u-l)^5) * (u + l - 2*t)
  let S := fun t => 2 * ψ t * r t + φ t * r' t
  have hφ : Continuous φ := by
    unfold φ normalizedAmplitude quarticAmplitude
    fun_prop
  have hψ : Continuous ψ := by unfold ψ; fun_prop
  have hS : ContinuousOn S (Icc l u) :=
    ((continuousOn_const.mul hψ.continuousOn).mul hr).add (hφ.continuousOn.mul hr')
  have hint := (hS.pow 2).intervalIntegrable_of_Icc (μ := volume) hlu.le
  change IntervalIntegrable (fun t => (φ t*S t)^2 / (φ t)^2) volume l u
  refine hint.congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ u := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem (μ := volume) measurableSet_uIoc]
    with t ht ht'
  rw [uIoc_of_le hlu.le] at ht'
  have hu : 0 < (u-l)^5 := pow_pos (sub_pos.mpr hlu) 5
  have hφpos : 0 < φ t :=
    mul_pos (Real.sqrt_pos.2 (div_pos (by norm_num) hu))
      (quarticAmplitude_pos ⟨ht'.1, lt_of_le_of_ne ht'.2 ht⟩)
  exact (penalty_eq_square _ _ hφpos.ne').symm

/-- Fixed bump costs are independent of n, so division by n removes them.
A subsequent shrink of the prior is a separate choice of bump. -/
theorem fixed_bump_asymptotic (A C : ℝ) (risk : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ)*A-C ≤ risk n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, A-ε ≤ risk n / (n : ℝ) := by
  intro ε hε
  have hC : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  filter_upwards [hC.eventually_lt_const hε, eventually_gt_atTop (0 : ℕ)] with n hcn hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (le_div_iff₀ hn').2
  have hcn' := (div_lt_iff₀ hn').1 hcn
  nlinarith only [h n hn, hcn']

end BumpRisk

#print axioms BumpRisk.pointwise_risk
#print axioms BumpRisk.integrated_square_bump
#print axioms BumpRisk.penalty_eq_square
#print axioms BumpRisk.integrated_bump_quotient
#print axioms BumpRisk.quarticAmplitude_derivative
#print axioms BumpRisk.normalized_quartic_mass
#print axioms BumpRisk.quartic_penalty_finite
#print axioms BumpRisk.fixed_bump_asymptotic
