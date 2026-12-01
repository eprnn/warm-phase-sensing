import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

open Filter Set Topology

namespace AssistedBiasEntropy

abbrev cold : Filter ℝ := nhdsWithin 0 (Ioi 0)

noncomputable def binaryEntropy (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

private theorem id_cold : Tendsto (fun s : ℝ => s) cold (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

private theorem cold_pos : ∀ᶠ s in cold, 0 < s := self_mem_nhdsWithin

private theorem power_cold : Tendsto (fun s : ℝ => s ^ 2) cold (𝓝 0) := by
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using id_cold.pow 2

/-- Elementary upper bound on the scalar entropy of a small eigenvalue.
The fourth-root factor is sufficient for quadratically small masses. -/
theorem negMulLog_le_sqrt_roots (x : ℝ) (hx : 0 ≤ x) :
    Real.negMulLog x ≤ 4 * Real.sqrt x * Real.sqrt (Real.sqrt x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  let y := Real.sqrt (Real.sqrt x)
  have hy : 0 < y := Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)
  have hy2 : y ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hx2 : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
  have hlog : Real.log y = Real.log x / 4 := by
    dsimp [y]
    rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx.le]
    ring
  have hlogle := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv, hlog] at hlogle
  have hlogle' : -Real.log x ≤ 4 * y⁻¹ := by linarith
  have hxy : x * y⁻¹ = Real.sqrt x * y := by
    apply (mul_left_inj' hy.ne').mp
    rw [mul_assoc, inv_mul_cancel₀ hy.ne', mul_one, mul_assoc, ← pow_two, hy2, ← pow_two, hx2]
  calc
    Real.negMulLog x = x * (-Real.log x) := by unfold Real.negMulLog; ring
    _ ≤ x * (4 * y⁻¹) := mul_le_mul_of_nonneg_left hlogle' hx.le
    _ = _ := by calc
      _ = 4 * (x * y⁻¹) := by ring
      _ = _ := by rw [hxy]; unfold y; ring

/-- Every nonnegative quadratic-order weight has no linear-order entropy.
No differentiability at zero is used. -/
theorem small_entropy (x : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ᶠ s in cold, 0 ≤ x s ∧ x s ≤ C * s^2) :
    Tendsto (fun s => Real.negMulLog (x s) / s) cold (𝓝 0) := by
  have hb : Tendsto (fun s : ℝ => C * s^2) cold (𝓝 0) := by
    simpa only [mul_zero] using power_cold.const_mul C
  have hx0 : Tendsto x cold (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (hx.mono fun _ h => h.1) (hx.mono fun _ h => h.2)
  have hroot : Tendsto (fun s => Real.sqrt (Real.sqrt (x s))) cold (𝓝 0) := by
    have hc : Tendsto (fun s => Real.sqrt (x s)) cold (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hx0
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hc
  have hbound : Tendsto (fun s => 4 * Real.sqrt C * Real.sqrt (Real.sqrt (x s))) cold (𝓝 0) := by
    simpa only [mul_zero] using hroot.const_mul (4 * Real.sqrt C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [hx, cold_pos, hx0.eventually_lt_const zero_lt_one] with s hxs hs hs'
    exact div_nonneg (Real.negMulLog_nonneg hxs.1 hs'.le) hs.le
  · filter_upwards [hx, cold_pos] with s hxs hs
    have hh := Real.sqrt_le_sqrt hxs.2
    rw [Real.sqrt_mul hC, Real.sqrt_sq hs.le] at hh
    apply (div_le_iff₀ hs).2
    refine (negMulLog_le_sqrt_roots (x s) hxs.1).trans ?_
    have h := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg (Real.sqrt (x s))))
    linarith only [h, show
      (Real.sqrt C * s) * (4 * Real.sqrt (Real.sqrt (x s))) =
        (4 * Real.sqrt C * Real.sqrt (Real.sqrt (x s))) * s by ring,
      show Real.sqrt (x s) * (4 * Real.sqrt (Real.sqrt (x s))) =
        4 * Real.sqrt (x s) * Real.sqrt (Real.sqrt (x s)) by ring]

private theorem derivative_quotient {f : ℝ → ℝ} {a : ℝ} (hf : HasDerivAt f a 0) :
    Tendsto (fun s => (f s - f 0) / s) cold (𝓝 a) := by
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hf.tendsto_slope_zero_right

/-- The actual cold binary Holevo expression has the stated derivative
when the rare-letter fraction is a*s. -/
theorem cold_binary_slope (p a : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    HasDerivAt (fun s => binaryEntropy ((1 - a * s) * p) -
      (1 - a * s) * binaryEntropy p) (a * Real.logb 2 (1 / (1 - p))) 0 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hp1 : p ≠ 1 := hp₁.ne
  have hh : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub (1 : ℝ)
  have hhp : HasDerivAt (fun s : ℝ => (1 - a * s) * p) (-a * p) 0 := hh.mul_const p
  have hbin : HasDerivAt binaryEntropy ((Real.log (1 - p) - Real.log p) / Real.log 2) p :=
    (Real.hasDerivAt_binEntropy hp0 hp1).div_const _
  have hcomp' : HasDerivAt (fun s => binaryEntropy ((1 - a * s) * p))
      (((Real.log (1 - p) - Real.log p) / Real.log 2) * (-a * p)) 0 := by
    have hb : HasDerivAt binaryEntropy ((Real.log (1 - p) - Real.log p) / Real.log 2)
        ((1 - a * 0) * p) := by simpa using hbin
    exact hb.comp 0 hhp
  convert hcomp'.sub (hh.mul_const (binaryEntropy p)) using 1
  unfold binaryEntropy Real.binEntropy Real.logb
  rw [Real.log_inv, Real.log_inv, one_div, Real.log_inv]
  ring


/-- The optimizing ground prior in the root bath coordinate. -/
noncomputable def bias (s : ℝ) : ℝ := s / (s + Real.sqrt (1-s^2))

@[simp] theorem bias_zero : bias 0 = 0 := by simp [bias]

private theorem bias_slope : HasDerivAt bias 1 0 := by
  have h := (hasDerivAt_pow 2 (0 : ℝ)).const_sub 1
  have hroot := h.sqrt (by norm_num : (1 - (0 : ℝ)^2) ≠ 0)
  have hden := (hasDerivAt_id (0 : ℝ)).add hroot
  simpa [bias] using (hasDerivAt_id (0 : ℝ)).div hden (by simp)

private theorem bias_unit : ∀ᶠ s in cold, 0 ≤ bias s ∧ bias s ≤ 1 := by
  filter_upwards [cold_pos] with s hs
  have hden : 0 < s + Real.sqrt (1-s^2) := add_pos_of_pos_of_nonneg hs (Real.sqrt_nonneg _)
  exact ⟨div_nonneg hs.le hden.le, (div_le_iff₀ hden).2 (by linarith [Real.sqrt_nonneg (1-s^2)])⟩

/-- Population transition probabilities with the bath parameter written as s². -/
noncomputable def up (p s : ℝ) : ℝ := p * s^2
noncomputable def down (p s : ℝ) : ℝ := p * (1 - s^2)
noncomputable def upMass (p s : ℝ) : ℝ := bias s * up p s
noncomputable def downMass (p s : ℝ) : ℝ := (1 - bias s) * down p s
noncomputable def noJumpTrace (p s : ℝ) : ℝ := 1 - upMass p s - downMass p s
noncomputable def noJumpDet (p s : ℝ) : ℝ := bias s * (1 - bias s) * up p s * down p s
noncomputable def discriminant (p s : ℝ) : ℝ := noJumpTrace p s ^ 2 - 4 * noJumpDet p s
noncomputable def lambdaPlus (p s : ℝ) : ℝ :=
  (noJumpTrace p s + Real.sqrt (discriminant p s)) / 2
noncomputable def lambdaMinus (p s : ℝ) : ℝ :=
  (noJumpTrace p s - Real.sqrt (discriminant p s)) / 2

/-- Scalar Holevo expression for the supplied four-eigenvalue spectrum,
measured in bits. The two letter entropies are the binary entropies. -/
noncomputable def holevoRoot (p s : ℝ) : ℝ :=
  (Real.negMulLog (upMass p s) + Real.negMulLog (downMass p s) +
    Real.negMulLog (lambdaPlus p s) + Real.negMulLog (lambdaMinus p s) -
    (bias s * Real.binEntropy (up p s) + (1 - bias s) * Real.binEntropy (down p s))) /
    Real.log 2

private theorem complement_slope :
    HasDerivAt (fun s : ℝ => 1 - bias s) (-1) 0 :=
  bias_slope.const_sub 1

private theorem up_slope (p : ℝ) : HasDerivAt (up p) 0 0 := by
  simpa [up] using (hasDerivAt_pow 2 (0 : ℝ)).const_mul p

private theorem down_slope (p : ℝ) : HasDerivAt (down p) 0 0 := by
  simpa [down] using ((hasDerivAt_pow 2 (0 : ℝ)).const_sub 1).const_mul p

private theorem upMass_slope (p : ℝ) : HasDerivAt (upMass p) 0 0 := by
  simpa [upMass, up] using bias_slope.mul (up_slope p)

private theorem downMass_slope (p : ℝ) :
    HasDerivAt (downMass p) (-p) 0 := by
  simpa [downMass, down] using complement_slope.mul (down_slope p)

private theorem trace_slope (p : ℝ) :
    HasDerivAt (noJumpTrace p) (p) 0 := by
  simpa [noJumpTrace] using ((upMass_slope p).const_sub 1).sub (downMass_slope p)

private theorem det_slope (p : ℝ) : HasDerivAt (noJumpDet p) 0 0 := by
  simpa [noJumpDet, up, down] using
    ((bias_slope.mul complement_slope).mul (up_slope p)).mul (down_slope p)

@[simp] private theorem trace_zero (p : ℝ) : noJumpTrace p 0 = 1 - p := by
  simp [noJumpTrace, upMass, downMass, up, down]

@[simp] private theorem det_zero (p : ℝ) : noJumpDet p 0 = 0 := by
  simp [noJumpDet]

@[simp] private theorem discriminant_zero (p : ℝ) :
    discriminant p 0 = (1-p)^2 := by simp [discriminant]

private theorem disc_slope (p : ℝ) :
    HasDerivAt (discriminant p) (2 * (1-p) * (p)) 0 := by
  simpa [discriminant] using
    ((trace_slope p).pow 2).sub ((det_slope p).const_mul 4)

private theorem lambdaPlus_slope (p : ℝ) (hp : p < 1) :
    HasDerivAt (lambdaPlus p) (p) 0 := by
  have hp' : 0 < 1 - p := sub_pos.mpr hp
  have hne : discriminant p 0 ≠ 0 := by
    rw [discriminant_zero]
    positivity
  have hs := (disc_slope p).sqrt hne
  have hder := ((trace_slope p).add hs).div_const 2
  convert hder using 1
  rw [discriminant_zero, Real.sqrt_sq hp'.le]
  field_simp [hp'.ne']
  ring

private theorem lambdaPlus_zero (p : ℝ) (hp : p < 1) :
    lambdaPlus p 0 = 1 - p := by
  simp [lambdaPlus, Real.sqrt_sq (sub_nonneg.mpr hp.le)]

private theorem lambdaMinus_bound (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    ∀ᶠ s in cold, 0 ≤ lambdaMinus p s ∧
      lambdaMinus p s ≤ (4 * p^2 / (1 - p)) * s^2 := by
  have hη : 0 < 1 - p := sub_pos.mpr hp₁
  have hT : Tendsto (noJumpTrace p) cold (𝓝 (1-p)) := by
    simpa using (trace_slope p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (discriminant p) cold (𝓝 ((1-p)^2)) := by
    simpa using (disc_slope p).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [cold_pos, id_cold.eventually_lt_const zero_lt_one,
    bias_unit, hT.eventually_const_lt (by linarith : (1-p)/2 < 1-p),
    hD.eventually_const_lt (sq_pos_of_pos hη)] with s _hs hs₁ hh hTν hdisc
  have hTpos : 0 < noJumpTrace p s := by linarith
  have hdet : 0 ≤ noJumpDet p s := by
    unfold noJumpDet up down
    have hs2 : 0 ≤ 1 - s^2 := by nlinarith [mul_nonneg _hs.le (sub_nonneg.mpr hs₁.le)]
    have hh2 : 0 ≤ 1 - bias s := sub_nonneg.mpr hh.2
    exact mul_nonneg (mul_nonneg (mul_nonneg hh.1 hh2) (by positivity)) (mul_nonneg hp.le hs2)
  have hdetBound : noJumpDet p s ≤ (p^2) * s^2 := by
    have hs2 : 0 ≤ 1 - s^2 := by nlinarith [mul_nonneg _hs.le (sub_nonneg.mpr hs₁.le)]
    have hprod : bias s * (1 - bias s) * (1 - s^2) ≤ 1 := by
      calc
        bias s * (1 - bias s) * (1 - s^2) ≤ 1 * 1 * 1 := by
          gcongr <;> first | exact hh.1 | exact hh.2 | positivity | linarith | nlinarith
        _ = 1 := by norm_num
    have hb := mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ p^2 * s^2 by positivity)
    unfold noJumpDet up down
    nlinarith only [hb]
  have hroot : Real.sqrt (discriminant p s) ≤ noJumpTrace p s := by
    rw [← Real.sqrt_sq hTpos.le]
    apply Real.sqrt_le_sqrt
    unfold discriminant
    linarith
  have hrat : lambdaMinus p s =
      (2 * noJumpDet p s) / (noJumpTrace p s + Real.sqrt (discriminant p s)) := by
    have hds := Real.sq_sqrt hdisc.le
    have hden : 0 < noJumpTrace p s + Real.sqrt (discriminant p s) :=
      add_pos_of_pos_of_nonneg hTpos (Real.sqrt_nonneg _)
    apply (eq_div_iff hden.ne').2
    unfold lambdaMinus
    change Real.sqrt (discriminant p s)^2 =
      noJumpTrace p s ^ 2 - 4 * noJumpDet p s at hds
    nlinarith only [hds]
  refine ⟨by unfold lambdaMinus; linarith, ?_⟩
  rw [hrat]
  calc
    _ ≤ (2 * noJumpDet p s) / ((1-p)/2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by linarith)
      linarith [Real.sqrt_nonneg (discriminant p s)]
    _ ≤ (2 * (p^2 * s^2)) / ((1-p)/2) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = _ := by
      field_simp [hη.ne']
      ring

private theorem upMass_bound (p : ℝ) (hp : 0 < p) :
    ∀ᶠ s in cold, 0 ≤ upMass p s ∧ upMass p s ≤ (p)*s^2 := by
  filter_upwards [bias_unit] with s hh
  unfold upMass up
  exact ⟨mul_nonneg hh.1 (by positivity), by
    have h := mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ p*s^2 by positivity)
    simpa only [one_mul] using h⟩

/-- The nonzero limiting eigenvalues and the predominant letter give a
smooth contribution in the root parameter. -/
noncomputable def smoothNatural (p s : ℝ) : ℝ :=
  Real.negMulLog (downMass p s) + Real.negMulLog (lambdaPlus p s) -
    (1 - bias s) * Real.binEntropy (down p s)

private theorem smoothNatural_zero (p : ℝ) (hp₁ : p < 1) :
    smoothNatural p 0 = 0 := by
  simp [smoothNatural, downMass, down, lambdaPlus_zero p hp₁,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private theorem smoothNatural_slope (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    HasDerivAt (smoothNatural p) ((-Real.log (1-p))) 0 := by
  have hd : down p 0 = p := by simp [down]
  have hdm : downMass p 0 = p := by simp [downMass, hd]
  have hl := lambdaPlus_zero p hp₁
  have hdm' : downMass p 0 ≠ 0 := by rw [hdm]; exact hp.ne'
  have hl' : lambdaPlus p 0 ≠ 0 := by rw [hl]; exact (sub_pos.mpr hp₁).ne'
  have hd' : down p 0 ≠ 0 := by rw [hd]; exact hp.ne'
  have hd'' : down p 0 ≠ 1 := by rw [hd]; exact hp₁.ne
  have h₁ := (Real.hasDerivAt_negMulLog hdm').comp 0 (downMass_slope p)
  have h₂ := (Real.hasDerivAt_negMulLog hl').comp 0 (lambdaPlus_slope p hp₁)
  have h₃ := (Real.hasDerivAt_binEntropy hd' hd'').comp 0 (down_slope p)
  have h₄ := complement_slope.mul h₃
  have h := (h₁.add h₂).sub h₄
  convert h using 1
  simp [Function.comp_apply, hd, hdm, hl, Real.binEntropy, Real.log_inv]
  ring

/-- Exact first-order entropy of the four-weight complementary GAD model.
All parameters and weights are given above; no spectral error is assumed. -/
theorem holevoRoot_first_order (p : ℝ) (hp : 0 < p) (hp₁ : p < 1) :
    Tendsto (fun s => holevoRoot p s / s) cold (𝓝 (Real.logb 2 (1 / (1-p)))) := by
  have hsm : Tendsto (fun s => smoothNatural p s / s) cold
      (𝓝 ((-Real.log (1-p)))) := by
    simpa only [smoothNatural_zero p hp₁, sub_zero] using
      derivative_quotient (smoothNatural_slope p hp hp₁)
  have hUp := small_entropy (upMass p) (p) (by positivity) (upMass_bound p hp)
  have hMinus := small_entropy (lambdaMinus p) (4*p^2/(1-p))
    (div_nonneg (by positivity) (sub_nonneg.mpr hp₁.le)) (lambdaMinus_bound p hp hp₁)
  have hs : Tendsto (up p) cold (𝓝 0) := by
    simpa [up] using power_cold.const_mul p
  have hBias : Tendsto (fun s => bias s / s) cold (𝓝 1) := by
    simpa only [bias_zero, sub_zero] using derivative_quotient bias_slope
  have hBin : Tendsto (fun s => (bias s / s) * Real.binEntropy (up p s)) cold (𝓝 0) := by
    simpa only [Real.binEntropy_zero, mul_zero] using
      hBias.mul (Real.binEntropy_continuous.continuousAt.tendsto.comp hs)
  have h := (((hsm.add hUp).add hMinus).sub hBin).div_const (Real.log 2)
  simp only [add_zero, sub_zero] at h
  rw [show ((-Real.log (1-p))) / Real.log 2 = Real.logb 2 (1 / (1-p)) by
    rw [Real.logb, one_div, Real.log_inv]] at h
  refine h.congr' ?_
  filter_upwards [cold_pos] with s hs'
  unfold holevoRoot smoothNatural
  field_simp [hs'.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

/-- The physical population coordinate is ν. -/
noncomputable def holevo (p ν : ℝ) : ℝ := holevoRoot p (Real.sqrt ν)

theorem holevo_first_order (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2) :
    Tendsto (fun ν => holevo p ν / Real.sqrt ν) cold
      (𝓝 (Real.logb 2 (1 / (1-p)))) := by
  have hs : Tendsto Real.sqrt cold cold := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp id_cold,
      cold_pos.mono fun _ h => Real.sqrt_pos.2 h⟩
  exact (holevoRoot_first_order p hp (hhalf.trans (by norm_num))).comp hs

/-- Same four-weight Holevo formula directly in the physical bath coordinate
and arbitrary ground prior. This is the interface for a matrix-spectrum proof. -/
noncomputable def spectralHolevo (p ν h : ℝ) : ℝ :=
  let u := p * ν
  let d := p * (1 - ν)
  let U := h * u
  let L := (1 - h) * d
  let T := 1 - U - L
  let D := h * (1 - h) * u * d
  let disc := Real.sqrt (T^2 - 4*D)
  (Real.negMulLog U + Real.negMulLog L + Real.negMulLog ((T + disc) / 2) +
    Real.negMulLog ((T - disc) / 2) -
    (h * Real.binEntropy u + (1 - h) * Real.binEntropy d)) / Real.log 2

theorem holevo_eq_spectralHolevo (p ν : ℝ) (hν : 0 ≤ ν) :
    holevo p ν = spectralHolevo p ν (bias (Real.sqrt ν)) := by
  simp [holevo, holevoRoot, spectralHolevo, upMass, downMass, lambdaPlus, lambdaMinus,
    discriminant, noJumpTrace, noJumpDet, up, down, Real.sq_sqrt hν]

/-- First-order entropy in the exact physical-coordinate interface. -/
theorem spectralHolevo_first_order (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2) :
    Tendsto (fun ν => spectralHolevo p ν (bias (Real.sqrt ν)) / Real.sqrt ν) cold
      (𝓝 (Real.logb 2 (1 / (1-p)))) := by
  refine (holevo_first_order p hp hhalf).congr' ?_
  filter_upwards [cold_pos] with ν hν
  rw [holevo_eq_spectralHolevo p ν hν.le]

/-- The exact entropy coefficient written with the physical optimizing prior. -/
theorem assisted_prior_entropy_first_order (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2) :
    Tendsto (fun ν => spectralHolevo p ν
      (Real.sqrt ν / (Real.sqrt ν + Real.sqrt (1 - ν))) / Real.sqrt ν) cold
      (𝓝 (Real.logb 2 (1 / (1 - p)))) := by
  refine (spectralHolevo_first_order p hp hhalf).congr' ?_
  filter_upwards [cold_pos] with ν hν
  rw [bias, Real.sq_sqrt hν.le]

noncomputable def coldRate (p : ℝ) : ℝ := 4 * (1 - p) / p
noncomputable def memoryRate (p : ℝ) : ℝ := (1 - 2 * p) / 2
noncomputable def entropySlope (p : ℝ) : ℝ := Real.logb 2 (1 / (1 - p))
noncomputable def memorySlope (p : ℝ) : ℝ := 2 * entropySlope p / (1 - 2 * p)
noncomputable def assistedDenominator (ν : ℝ) : ℝ :=
  1 + 2 * Real.sqrt (ν * (1 - ν))

noncomputable def charge (χ q : ℝ → ℝ) (ν : ℝ) : ℝ := 1 + χ ν / q ν

noncomputable def assistedCeiling (p ν : ℝ) : ℝ := coldRate p / assistedDenominator ν


/-- Per-wire accounting for the assisted numerator divided by the memory charge. -/
noncomputable def chargedAssisted (p : ℝ) (q : ℝ → ℝ) (ν : ℝ) : ℝ :=
  coldRate p / (assistedDenominator ν *
    charge (fun x => spectralHolevo p x (bias (Real.sqrt x))) q ν)

noncomputable def loss (p : ℝ) (R : ℝ → ℝ) (ν : ℝ) : ℝ :=
  (1 - R ν / coldRate p) / Real.sqrt ν

private theorem sqrt_tendsto : Tendsto Real.sqrt cold (𝓝 0) := by
  simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp id_cold

private theorem memoryRate_pos (p : ℝ) (hhalf : p < 1 / 2) : 0 < memoryRate p := by
  unfold memoryRate
  linarith

private theorem from_first_order (D : ℝ → ℝ) (c : ℝ)
    (h : Tendsto (fun ν => (D ν - 1) / Real.sqrt ν) cold (𝓝 c)) :
    Tendsto D cold (𝓝 1) := by
  have hh : Tendsto (fun ν => 1 + (D ν - 1) / Real.sqrt ν * Real.sqrt ν)
      cold (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (h.mul sqrt_tendsto).const_add (1 : ℝ)
  refine hh.congr' ?_
  filter_upwards [cold_pos] with ν hν
  rw [div_mul_cancel₀ _ (Real.sqrt_pos.2 hν).ne']
  ring

/-- Derives the first-order deficit of any reciprocal denominator tending to one. -/
private theorem reciprocal_first_order (D : ℝ → ℝ) (c : ℝ)
    (h : Tendsto (fun ν => (D ν - 1) / Real.sqrt ν) cold (𝓝 c)) :
    Tendsto (fun ν => (1 - 1 / D ν) / Real.sqrt ν) cold (𝓝 c) := by
  have hD := from_first_order D c h
  have hh : Tendsto (fun ν => ((D ν - 1) / Real.sqrt ν) / D ν) cold (𝓝 c) := by
    simpa only [div_one] using h.div hD one_ne_zero
  refine hh.congr' ?_
  filter_upwards [hD.eventually_const_lt zero_lt_one, cold_pos] with ν hDν hν
  field_simp [(ne_of_gt hDν), (Real.sqrt_pos.2 hν).ne']

theorem memory_first_order (p a : ℝ) (hhalf : p < 1 / 2) (χ q : ℝ → ℝ)
    (hχ : Tendsto (fun ν => χ ν / Real.sqrt ν) cold (𝓝 (a * entropySlope p)))
    (hq : Tendsto q cold (𝓝 (memoryRate p))) :
    Tendsto (fun ν => (χ ν / q ν) / Real.sqrt ν) cold (𝓝 (a * memorySlope p)) := by
  have hh := hχ.div hq (memoryRate_pos p hhalf).ne'
  have hc : (a * entropySlope p) / memoryRate p = a * memorySlope p := by
    unfold memoryRate memorySlope
    have h : 1 - 2 * p ≠ 0 := by linarith
    field_simp
  rw [hc] at hh
  convert hh using 1
  funext ν
  change (χ ν / q ν) / Real.sqrt ν = (χ ν / Real.sqrt ν) / q ν
  simp only [div_div]
  rw [mul_comm (q ν)]

private theorem assisted_first_order :
    Tendsto (fun ν => (assistedDenominator ν - 1) / Real.sqrt ν) cold (𝓝 2) := by
  have h : Tendsto (fun ν : ℝ => 1 - ν) cold (𝓝 1) := by
    simpa using id_cold.const_sub (1 : ℝ)
  have hs : Tendsto (fun ν : ℝ => Real.sqrt (1 - ν)) cold (𝓝 1) := by
    simpa only [Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hh : Tendsto (fun ν : ℝ => 2 * Real.sqrt (1 - ν)) cold (𝓝 2) := by
    simpa only [mul_one] using hs.const_mul (2 : ℝ)
  refine hh.congr' ?_
  filter_upwards [cold_pos] with ν hν
  dsimp [assistedDenominator]
  rw [add_sub_cancel_left, Real.sqrt_mul hν.le]
  field_simp [(Real.sqrt_pos.2 hν).ne']


private theorem charged_first_order (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2)
    (q : ℝ → ℝ) (hq : Tendsto q cold (𝓝 (memoryRate p))) :
    let χ := fun ν => spectralHolevo p ν (bias (Real.sqrt ν))
    Tendsto (fun ν => (assistedDenominator ν * charge χ q ν - 1) / Real.sqrt ν)
      cold (𝓝 (2 + memorySlope p)) := by
  let χ := fun ν => spectralHolevo p ν (bias (Real.sqrt ν))
  have hs : Tendsto (fun ν => (χ ν / q ν) / Real.sqrt ν) cold
      (𝓝 (memorySlope p)) := by
    simpa only [one_mul] using memory_first_order p 1 hhalf χ q
      (by simpa only [one_mul, entropySlope, χ] using spectralHolevo_first_order p hp hhalf) hq
  have hD := from_first_order assistedDenominator 2 assisted_first_order
  have h := assisted_first_order.add (hD.mul hs)
  simp only [one_mul] at h
  refine h.congr' ?_
  filter_upwards [cold_pos] with ν hν
  change _ = (assistedDenominator ν * charge χ q ν - 1) / Real.sqrt ν
  unfold charge
  ring

theorem loss_eventually (p : ℝ) (hp : 0 < p) (hhalf : p < 1 / 2)
    (R q : ℝ → ℝ)
    (hCeiling : ∀ᶠ ν in cold, R ν ≤ assistedCeiling p ν)
    (hAchievable : ∀ᶠ ν in cold, chargedAssisted p q ν ≤ R ν)
    (hq : Tendsto q cold (𝓝 (memoryRate p))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ ν in cold,
      2 - ε ≤ loss p R ν ∧ loss p R ν ≤ (2 + memorySlope p) + ε := by
  intro ε hε
  have hR : 0 < coldRate p := div_pos (by linarith) hp
  have hL := reciprocal_first_order assistedDenominator 2 assisted_first_order
  have hU := reciprocal_first_order (fun ν => assistedDenominator ν *
    charge (fun x => spectralHolevo p x (bias (Real.sqrt x))) q ν)
    ((2 + memorySlope p)) (charged_first_order p hp hhalf q hq)
  filter_upwards [cold_pos, hCeiling, hAchievable,
    hL.eventually_const_lt (sub_lt_self 2 hε),
    hU.eventually_lt_const (lt_add_of_pos_right ((2 + memorySlope p)) hε)]
    with ν hν hUpper hLower hLν hUν
  have hs := (Real.sqrt_pos.2 hν).le
  have hUpper' := div_le_div_of_nonneg_right hUpper hR.le
  have hLower' := div_le_div_of_nonneg_right hLower hR.le
  rw [assistedCeiling, div_right_comm, div_self hR.ne'] at hUpper'
  rw [chargedAssisted, div_right_comm, div_self hR.ne'] at hLower'
  exact ⟨hLν.le.trans (div_le_div_of_nonneg_right (sub_le_sub_left hUpper' 1) hs),
    (div_le_div_of_nonneg_right (sub_le_sub_left hLower' 1) hs).trans hUν.le⟩

end AssistedBiasEntropy

#print axioms AssistedBiasEntropy.negMulLog_le_sqrt_roots
#print axioms AssistedBiasEntropy.small_entropy
#print axioms AssistedBiasEntropy.cold_binary_slope
#print axioms AssistedBiasEntropy.holevoRoot_first_order
#print axioms AssistedBiasEntropy.holevo_first_order
#print axioms AssistedBiasEntropy.holevo_eq_spectralHolevo
#print axioms AssistedBiasEntropy.spectralHolevo_first_order

#print axioms AssistedBiasEntropy.loss_eventually

#print axioms AssistedBiasEntropy.assisted_prior_entropy_first_order
