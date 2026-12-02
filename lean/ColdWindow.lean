import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Scalar cold-window and relative-loss calculations. -/

namespace ColdWindow

open Filter Set
open scoped Topology

noncomputable def H₂ (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

noncomputable def coldWindow (p h : ℝ) : ℝ :=
  H₂ ((1-p)*(1-h)) - H₂ (p*(1-h))

@[simp] theorem coldWindow_zero (p : ℝ) : coldWindow p 0 = 0 := by
  simp [coldWindow, H₂]

private theorem entropy_affine_deriv (x : ℝ) (hx : 0 < x) (hx₁ : x < 1) :
    HasDerivAt (fun h => H₂ (x*(1-h)))
      (((Real.log (1-x) - Real.log x) / Real.log 2) * (-x)) 0 := by
  have ha : HasDerivAt (fun h : ℝ => x*(1-h)) (-x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).const_mul x
  have hb : HasDerivAt H₂ ((Real.log (1-x) - Real.log x) / Real.log 2)
      (x*(1-0)) := by
    simpa [H₂] using (Real.hasDerivAt_binEntropy hx.ne' hx₁.ne).div_const (Real.log 2)
  exact hb.comp 0 ha

theorem coldWindow_derivative (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    HasDerivAt (coldWindow p) (Real.logb 2 ((1-p)/p)) 0 := by
  convert (entropy_affine_deriv (1-p) (sub_pos.mpr hp₁) (by linarith)).sub
    (entropy_affine_deriv p hp hp₁) using 1
  unfold Real.logb
  rw [Real.log_div (sub_ne_zero.mpr hp₁.ne') hp.ne']
  rw [show (1 : ℝ) - (1-p) = p by ring]
  ring

noncomputable def hStar (ν : ℝ) : ℝ :=
  Real.sqrt ν / (Real.sqrt ν + Real.sqrt (1-ν))

def cold : Filter ℝ := 𝓝[>] (0 : ℝ)

private theorem cold_pos : ∀ᶠ ν in cold, 0 < ν := self_mem_nhdsWithin

private theorem sqrt_cold : Tendsto Real.sqrt cold (𝓝 0) := by
  have hs : ContinuousAt Real.sqrt (0 : ℝ) := Real.continuous_sqrt.continuousAt
  simpa only [Real.sqrt_zero] using (hs.tendsto.mono_left (nhdsWithin_le_nhds : cold ≤ 𝓝 (0 : ℝ)))

private theorem sqrt_sub_cold : Tendsto (fun ν : ℝ => Real.sqrt (1-ν)) cold (𝓝 1) := by
  have hc : Continuous (fun ν : ℝ => Real.sqrt (1 - ν)) :=
    Real.continuous_sqrt.comp (continuous_const.sub continuous_id)
  have hc0 : ContinuousAt (fun ν : ℝ => Real.sqrt (1 - ν)) 0 := hc.continuousAt
  simpa only [sub_zero, Real.sqrt_one] using (hc0.tendsto.mono_left (nhdsWithin_le_nhds : cold ≤ 𝓝 (0 : ℝ)))

private theorem hStar_cold : Tendsto hStar cold (𝓝 0) := by
  simpa [hStar] using (sqrt_cold.div (sqrt_cold.add sqrt_sub_cold) (by norm_num))

private theorem hStar_ratio :
    Tendsto (fun ν => hStar ν / Real.sqrt ν) cold (𝓝 1) := by
  have hh : Tendsto (fun ν => 1 / (Real.sqrt ν + Real.sqrt (1-ν))) cold (𝓝 1) := by
    simpa only [zero_add, div_one] using
      (tendsto_const_nhds (x := (1 : ℝ))).div (sqrt_cold.add sqrt_sub_cold) (by norm_num)
  refine hh.congr' ?_
  filter_upwards [cold_pos] with ν hν
  have hs := (Real.sqrt_pos.mpr hν).ne'
  simp only [hStar]
  rw [div_right_comm, div_self hs]

theorem coldWindow_at_hStar (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun ν => coldWindow p (hStar ν) / Real.sqrt ν) cold
      (𝓝 (Real.logb 2 ((1-p)/p))) := by
  have hd := (coldWindow_derivative p hp hp₁).tendsto_slope_zero_right
  have hh : Tendsto hStar cold cold := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hStar_cold, ?_⟩
    filter_upwards [cold_pos] with ν hν
    exact div_pos (Real.sqrt_pos.mpr hν)
      (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hν) (Real.sqrt_nonneg _))
  have hl : Tendsto (fun h => coldWindow p h / h) cold (𝓝 (Real.logb 2 ((1-p)/p))) := by
    simpa [coldWindow_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using hd
  have hl' : Tendsto (fun ν => (coldWindow p (hStar ν) / hStar ν) *
      (hStar ν / Real.sqrt ν)) cold (𝓝 (Real.logb 2 ((1-p)/p))) := by
    simpa only [mul_one] using (hl.comp hh).mul hStar_ratio
  refine hl'.congr' ?_
  filter_upwards [cold_pos] with ν hν
  have hhν : 0 < hStar ν := div_pos (Real.sqrt_pos.mpr hν)
    (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hν) (Real.sqrt_nonneg _))
  field_simp [hhν.ne']

/-- The window is positive if the normalized warm/cold entropy error
vanishes. This hypothesis is about the entropy comparison, not coding. -/
theorem positive_window (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2)
    (warm : ℝ → ℝ)
    (herror : Tendsto (fun ν => (warm ν - coldWindow p (hStar ν)) / Real.sqrt ν)
      cold (𝓝 0)) :
    ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ → 0 < warm ν := by
  have hlim : Tendsto (fun ν => warm ν / Real.sqrt ν) cold
      (𝓝 (Real.logb 2 ((1-p)/p))) := by
    simpa only [← add_div, sub_add_cancel, zero_add] using
      herror.add (coldWindow_at_hStar p hp (by linarith))
  have hs : 0 < Real.logb 2 ((1-p)/p) :=
    Real.logb_pos (by norm_num) ((one_lt_div hp).2 (by linarith))
  have hpos := hlim.eventually (eventually_gt_nhds hs)
  have he : ∀ᶠ ν in cold, 0 < warm ν := by
    filter_upwards [hpos, cold_pos] with ν hν hν₀
    simpa only [zero_mul] using (lt_div_iff₀ (Real.sqrt_pos.mpr hν₀)).mp hν
  have hev : ∀ᶠ ν in 𝓝 (0 : ℝ), ν ∈ Ioi 0 → 0 < warm ν := eventually_nhdsWithin_iff.mp he
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, fun ν hν hνε => h ?_ hν⟩
  simpa [Real.dist_eq, abs_of_pos hν] using hνε

private theorem sqrt_ratio :
    Tendsto (fun ν : ℝ => ν / Real.sqrt ν) cold (𝓝 0) := by
  refine sqrt_cold.congr' ?_
  filter_upwards [cold_pos] with ν hν
  nth_rw 2 [← Real.sq_sqrt hν.le]
  rw [sq, mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hν).ne']

private theorem entropy_ratio : Tendsto (fun ν => H₂ ν / Real.sqrt ν) cold (𝓝 0) := by
  have ha : Tendsto (fun ν : ℝ => Real.log ν * Real.sqrt ν) cold (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      (tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2))
  have hd : HasDerivAt (fun ν : ℝ => (1-ν)*Real.log (1-ν)) (-1) 0 := by
    have hlin : HasDerivAt (fun ν : ℝ => 1-ν) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hlog := hlin.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using hlin.mul hlog
  have hb : Tendsto (fun ν : ℝ => ((1-ν)*Real.log (1-ν)) / ν) cold (𝓝 (-1)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
  have hc : Tendsto (fun ν : ℝ => (((1-ν)*Real.log (1-ν)) / ν) * (ν / Real.sqrt ν))
      cold (𝓝 0) := by
    simpa only [mul_zero] using hb.mul sqrt_ratio
  have hz : Tendsto (fun ν : ℝ => (-(Real.log ν * Real.sqrt ν) -
      (((1-ν)*Real.log (1-ν)) / ν) * (ν / Real.sqrt ν)) / Real.log 2)
      cold (𝓝 0) := by
    simpa only [neg_zero, sub_zero, zero_div] using (ha.neg.sub hc).div_const (Real.log 2)
  refine hz.congr' ?_
  filter_upwards [cold_pos] with ν hν
  unfold H₂ Real.binEntropy
  rw [Real.log_inv, Real.log_inv]
  have hs := (Real.sqrt_pos.mpr hν).ne'
  have hsq := Real.sq_sqrt hν.le
  field_simp [hs, hν.ne', (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [hsq]
  ring

/-- Converts the paper's entropy-of-mixing estimate into the strict
cold window. The estimate itself is an input about the warm channel. -/
theorem positive_window_of_entropy_bound (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2)
    (warm : ℝ → ℝ)
    (hbound : ∀ ν, 0 < ν → ν < 1 →
      |warm ν - coldWindow p (hStar ν)| ≤ 3*ν + 2*H₂ ν) :
    ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ → 0 < warm ν := by
  apply positive_window p hp hhalf warm
  have hm : Tendsto (fun ν : ℝ => (3*ν + 2*H₂ ν) / Real.sqrt ν) cold (𝓝 0) := by
    simpa only [mul_zero, add_zero, add_div, mul_div_assoc] using
      (sqrt_ratio.const_mul (3:ℝ)).add (entropy_ratio.const_mul (2:ℝ))
  have hnear : ∀ᶠ ν in cold, ν < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  apply squeeze_zero_norm' ?_ hm
  filter_upwards [cold_pos, hnear] with ν hν hν₁
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hν)]
  exact div_le_div_of_nonneg_right (hbound ν hν hν₁) (Real.sqrt_nonneg _)

private noncomputable def denominator (ν : ℝ) : ℝ :=
  1 + 2 * Real.sqrt (ν * (1-ν))

/-- If the rate equals the established comparator throughout a positive
cold window, the relative loss normalized by the cold rate has limit two. -/
theorem relative_loss_limit (C : ℝ) (hC : C ≠ 0) (R : ℝ → ℝ)
    (hR : ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ →
      R ν = C / (1 + 2 * Real.sqrt (ν * (1-ν)))) :
    Tendsto (fun ν => (1 - R ν / C) / Real.sqrt ν) cold (𝓝 2) := by
  have ht : Tendsto denominator cold (𝓝 1) := by
    have hh := ((sqrt_cold.mul sqrt_sub_cold).const_mul (2 : ℝ)).const_add (1 : ℝ)
    simp only [zero_mul, mul_zero, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [cold_pos] with ν hν
    simp [denominator, Real.sqrt_mul hν.le]
  have hl : Tendsto (fun ν => (2 * Real.sqrt (1-ν)) / denominator ν) cold (𝓝 2) := by
    simpa only [mul_one, div_one] using (sqrt_sub_cold.const_mul (2 : ℝ)).div ht one_ne_zero
  obtain ⟨ε,hε,h⟩ := hR
  have hεν : ∀ᶠ ν in cold, ν < ε := nhdsWithin_le_nhds (eventually_lt_nhds hε)
  refine hl.congr' ?_
  filter_upwards [cold_pos, hεν] with ν hν hνε
  rw [h ν hν hνε]
  have hden : 0 < denominator ν :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hsq := (Real.sqrt_pos.mpr hν).ne'
  change (2 * Real.sqrt (1-ν)) / denominator ν =
    (1 - C / denominator ν / C) / Real.sqrt ν
  field_simp [hden.ne', hC, hsq]
  rw [denominator, Real.sqrt_mul hν.le]
  ring

/-- Specializes the loss limit to the paper's stated normalization. -/
theorem paper_relative_loss_limit (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2)
    (R : ℝ → ℝ) (hzero : R 0 = 4*(1-p)/p)
    (hR : ∃ ν₀ > 0, ∀ ν, 0 < ν → ν < ν₀ →
      R ν = (4*(1-p)/p) / (1 + 2 * Real.sqrt (ν * (1-ν)))) :
    Tendsto (fun ν => (1 - R ν / R 0) / Real.sqrt ν) cold (𝓝 2) := by
  rw [hzero]
  exact relative_loss_limit _ (div_ne_zero (mul_ne_zero (by norm_num)
    (sub_pos.mpr (by linarith)).ne') hp.ne') R hR

end ColdWindow

#print axioms ColdWindow.coldWindow_derivative
#print axioms ColdWindow.coldWindow_at_hStar
#print axioms ColdWindow.positive_window
#print axioms ColdWindow.positive_window_of_entropy_bound
#print axioms ColdWindow.relative_loss_limit
#print axioms ColdWindow.paper_relative_loss_limit
