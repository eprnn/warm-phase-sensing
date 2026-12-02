import Mathlib

/-! Flag trace, exact finite sensor occupation, and the recovered leading quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix
open scoped Matrix BigOperators

namespace WarmFlaggedPopulation

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev EncodedIndex := Fin 2 × Fin 2 × Fin 2

/-- The sensor, purification index, and orthogonal logical flag, in that order. -/
def encoding (amplitudes : Fin 2 → QubitMatrix) : Matrix EncodedIndex (Fin 2) ℂ :=
  fun index logical => if index.2.2 = logical then amplitudes logical index.1 index.2.1 else 0

/-- Sum over equal row and column indices for the two discarded registers. -/
noncomputable def traceRegisters (state : Matrix EncodedIndex EncodedIndex ℂ) : QubitMatrix :=
  fun i j => ∑ purifier : Fin 2, ∑ flag : Fin 2, state (i, purifier, flag) (j, purifier, flag)

noncomputable def sensorReduction (amplitudes : Fin 2 → QubitMatrix) (logical : QubitMatrix) : QubitMatrix :=
  traceRegisters (encoding amplitudes * logical * (encoding amplitudes)ᴴ)

/-- Even arbitrary logical off-diagonal entries disappear under the actual flag trace. -/
theorem sensorReduction_eq (amplitudes : Fin 2 → QubitMatrix) (logical : QubitMatrix) :
    sensorReduction amplitudes logical =
      logical 0 0 • (amplitudes 0 * (amplitudes 0)ᴴ) +
      logical 1 1 • (amplitudes 1 * (amplitudes 1)ᴴ) := by
  ext i j
  simp [sensorReduction, traceRegisters, encoding, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

noncomputable def diagonalAmplitudes (a₀ a₁ b₀ b₁ : ℝ) (logical : Fin 2) : QubitMatrix :=
  if logical = 0 then Matrix.diagonal ![(a₀ : ℂ), (a₁ : ℂ)]
  else Matrix.diagonal ![(b₀ : ℂ), (b₁ : ℂ)]

private theorem diagonalAmplitudes_sensor (a₀ a₁ b₀ b₁ w : ℝ) (logical : QubitMatrix)
    (ground : logical 0 0 = (w : ℂ)) (excited : logical 1 1 = ((1 - w : ℝ) : ℂ)) :
    sensorReduction (diagonalAmplitudes a₀ a₁ b₀ b₁) logical =
      Matrix.diagonal ![((w * a₀ ^ 2 + (1 - w) * b₀ ^ 2 : ℝ) : ℂ),
        ((w * a₁ ^ 2 + (1 - w) * b₁ ^ 2 : ℝ) : ℂ)] := by
  rw [sensorReduction_eq, ground, excited]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalAmplitudes, smul_eq_mul, pow_two]

noncomputable def perturbationCode (h e : ℝ) : Fin 2 → QubitMatrix :=
  let a := Real.sqrt h
  let b := Real.sqrt (1 - h)
  let s := Real.sqrt (1 - e ^ 2)
  diagonalAmplitudes (s * a + e * b) (s * b - e * a) (s * a - e * b) (s * b + e * a)

noncomputable def sensorGround (h e w : ℝ) : ℝ :=
  h + (1 - 2 * h) * e ^ 2 +
    2 * Real.sqrt (1 - e ^ 2) * e * Real.sqrt h * Real.sqrt (1 - h) * (2 * w - 1)

private theorem groundExpansion (h e w a b s : ℝ) (ha : a ^ 2 = h)
    (hb : b ^ 2 = 1 - h) (hs : s ^ 2 = 1 - e ^ 2) :
    w * (s * a + e * b) ^ 2 + (1 - w) * (s * a - e * b) ^ 2 =
      h + (1 - 2 * h) * e ^ 2 + 2 * s * e * a * b * (2 * w - 1) := by
  calc
    _ = s ^ 2 * a ^ 2 + e ^ 2 * b ^ 2 + 2 * s * e * a * b * (2 * w - 1) := by ring
    _ = _ := by rw [ha, hb, hs]; ring

private theorem branchNorms (h e a b s : ℝ) (ha : a ^ 2 = h)
    (hb : b ^ 2 = 1 - h) (hs : s ^ 2 = 1 - e ^ 2) :
    (s * a + e * b) ^ 2 + (s * b - e * a) ^ 2 = 1 ∧
      (s * a - e * b) ^ 2 + (s * b + e * a) ^ 2 = 1 := by
  have normalized : (s ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2) = 1 := by rw [ha, hb, hs]; ring
  constructor <;> calc
    _ = (s ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2) := by ring
    _ = 1 := normalized

/-- Both perturbation branches have squared norm one. -/
theorem perturbationCode_normalized {h e : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (he : e ^ 2 ≤ 1)
    (logical : Fin 2) : ∑ i : Fin 2, ∑ j : Fin 2, ‖perturbationCode h e logical i j‖ ^ 2 = 1 := by
  obtain ⟨plus, minus⟩ := branchNorms h e _ _ _ (Real.sq_sqrt hh₀)
    (Real.sq_sqrt (sub_nonneg.mpr hh₁)) (Real.sq_sqrt (sub_nonneg.mpr he))
  fin_cases logical
  · simpa [Fin.sum_univ_two, perturbationCode, diagonalAmplitudes, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, sq_abs] using plus
  · simpa [Fin.sum_univ_two, perturbationCode, diagonalAmplitudes, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, ← Complex.ofReal_sub, sq_abs] using minus

/-- The normalized logical diagonal pair may have any complex off-diagonal entries. -/
theorem sensorReduction_perturbed {h e : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) (he : e ^ 2 ≤ 1)
    (logical : QubitMatrix) (w : ℝ) (ground : logical 0 0 = (w : ℂ))
    (excited : logical 1 1 = ((1 - w : ℝ) : ℂ)) :
    sensorReduction (perturbationCode h e) logical =
      Matrix.diagonal ![(sensorGround h e w : ℂ), ((1 - sensorGround h e w : ℝ) : ℂ)] := by
  have ha := Real.sq_sqrt hh₀
  have hb := Real.sq_sqrt (sub_nonneg.mpr hh₁)
  have hs := Real.sq_sqrt (sub_nonneg.mpr he)
  have expandGround := groundExpansion h e w _ _ _ ha hb hs
  obtain ⟨plus, minus⟩ := branchNorms h e _ _ _ ha hb hs
  unfold perturbationCode
  rw [diagonalAmplitudes_sensor _ _ _ _ w logical ground excited]
  have expandExcited :
      w * (Real.sqrt (1 - e ^ 2) * Real.sqrt (1 - h) - e * Real.sqrt h) ^ 2 +
        (1 - w) * (Real.sqrt (1 - e ^ 2) * Real.sqrt (1 - h) + e * Real.sqrt h) ^ 2 =
        1 - sensorGround h e w := by
    unfold sensorGround
    linear_combination w * plus + (1 - w) * minus - expandGround
  rw [show _ = sensorGround h e w from expandGround, expandExcited]

/-- The finite change of the code centre needed for a prescribed sensor mean. -/
noncomputable def preTilt (h e : ℝ) : ℝ := (h - e ^ 2) / (1 - 2 * e ^ 2)

theorem preTilt_interior {h e : ℝ} (hlow : e ^ 2 < h) (hhigh : e ^ 2 < 1 - h) :
    0 < preTilt h e ∧ preTilt h e < 1 := by
  have hden : 0 < 1 - 2 * e ^ 2 := by linarith
  constructor
  · exact div_pos (sub_pos.mpr hlow) hden
  · exact (div_lt_iff₀ hden).2 (by linarith)

theorem preTilt_mean {h e : ℝ} (hlow : e ^ 2 < h) (hhigh : e ^ 2 < 1 - h) :
    sensorGround (preTilt h e) e (1 / 2) = h := by
  have hden : 1 - 2 * e ^ 2 ≠ 0 := ne_of_gt (by linarith)
  unfold sensorGround
  have cross : (2 * (1 / 2 : ℝ) - 1) = 0 := by norm_num
  rw [cross, mul_zero, add_zero]
  unfold preTilt
  calc
    _ = (h - e ^ 2) / (1 - 2 * e ^ 2) * (1 - 2 * e ^ 2) + e ^ 2 := by ring
    _ = h := by rw [div_mul_cancel₀ _ hden]; ring

/-- Balanced logical populations give the exact prescribed sensor matrix after pre-tilt. -/
theorem sensorReduction_preTilt {h e : ℝ} (hlow : e ^ 2 < h) (hhigh : e ^ 2 < 1 - h)
    (logical : QubitMatrix) (ground : logical 0 0 = (1 / 2 : ℂ))
    (excited : logical 1 1 = (1 / 2 : ℂ)) :
    sensorReduction (perturbationCode (preTilt h e) e) logical =
      Matrix.diagonal ![(h : ℂ), ((1 - h : ℝ) : ℂ)] := by
  obtain ⟨hpos, hlt⟩ := preTilt_interior hlow hhigh
  have he : e ^ 2 ≤ 1 := by linarith
  have ground' : logical 0 0 = ((1 / 2 : ℝ) : ℂ) := by simpa using ground
  have excited' : logical 1 1 = ((1 - 1 / 2 : ℝ) : ℂ) := by
    rw [excited]
    norm_num
  rw [sensorReduction_perturbed hpos.le hlt.le he logical (1 / 2) ground' excited',
    preTilt_mean hlow hhigh]

abbrev RegisterMatrix := Matrix (Fin 4) (Fin 4) ℂ

/-- Rotate the phase sector and act as the identity on the two jump sectors. -/
noncomputable def terminalRotation (angle : ℝ) : RegisterMatrix :=
  !![(Real.cos angle : ℂ), 0, 0, -(Real.sin angle : ℂ);
     0, 1, 0, 0;
     0, 0, 1, 0;
     (Real.sin angle : ℂ), 0, 0, (Real.cos angle : ℂ)]

theorem terminalRotation_unitary (angle : ℝ) :
    (terminalRotation angle)ᴴ * terminalRotation angle = 1 := by
  have norm : (Real.cos angle : ℂ) * (Real.cos angle : ℂ) +
      (Real.sin angle : ℂ) * (Real.sin angle : ℂ) = 1 := by
    exact_mod_cast (show Real.cos angle * Real.cos angle + Real.sin angle * Real.sin angle = 1 by
      simpa [pow_two, add_comm] using Real.sin_sq_add_cos_sq angle)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [terminalRotation, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, norm,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  all_goals first | simpa only [add_comm] using norm | ring

noncomputable def crossAtZero (a d jumpDown jumpUp b c : ℝ) : RegisterMatrix :=
  !![(a : ℂ), 0, 0, ((b + c : ℝ) : ℂ);
     0, (jumpDown : ℂ), 0, 0;
     0, 0, (jumpUp : ℂ), 0;
     ((b - c : ℝ) : ℂ), 0, 0, (d : ℂ)]

/-- Tangent of the displayed cross matrix under the generator |1⟩⟨1|. -/
noncomputable def crossTangent (b c : ℝ) : RegisterMatrix :=
  !![0, 0, 0, Complex.I * ((b + c : ℝ) : ℂ);
     0, 0, 0, 0;
     0, 0, 0, 0;
     -Complex.I * ((b - c : ℝ) : ℂ), 0, 0, 0]

/-- The diagonal jump trace and phase trace produce the recovered coherence. -/
theorem recoveredCoherence (a d jumpDown jumpUp b c angle : ℝ) :
    Matrix.trace (terminalRotation angle * crossAtZero a d jumpDown jumpUp b c) =
      ((jumpDown + jumpUp + (a + d) * Real.cos angle + 2 * c * Real.sin angle : ℝ) : ℂ) := by
  norm_num [terminalRotation, crossAtZero, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ]
  ring

/-- The recovered tangent is purely imaginary and independent of the skew amplitude. -/
theorem recoveredTangent (b c angle : ℝ) :
    Matrix.trace (terminalRotation angle * crossTangent b c) =
      Complex.I * ((2 * b * Real.sin angle : ℝ) : ℂ) := by
  norm_num [terminalRotation, crossTangent, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_succ]
  ring

/-- Evaluate the recovered leading quotient at the exhibited recovery slope. -/
theorem measuredLeadingQuotient {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    let k := Real.sqrt (1 - p)
    let x := 2 / k
    let noJump := 1 - p * (ν * h + (1 - ν) * (1 - h))
    (4 * k ^ 2 * h * (1 - h) * x ^ 2) / (4 + noJump * x ^ 2 - 4 * k * x) =
      4 * (1 - p) * h * (1 - h) / (p * ((1 - ν) * h + ν * (1 - h))) := by
  let k := Real.sqrt (1 - p)
  have hk : 0 < k := Real.sqrt_pos.2 (sub_pos.2 hp₁)
  have hkSq : k ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp₁.le)
  let d := p * ((1 - ν) * h + ν * (1 - h))
  have hd : 0 < d := mul_pos hp₀ (add_pos (mul_pos (sub_pos.2 hν₁) hh₀)
    (mul_pos hν₀ (sub_pos.2 hh₁)))
  let x := 2 / k
  have hx : k * x = 2 := by dsimp [x]; field_simp
  have hxne : x ≠ 0 := div_ne_zero (by norm_num) hk.ne'
  have split : 1 - p * (ν * h + (1 - ν) * (1 - h)) = k ^ 2 + d := by
    rw [hkSq]
    dsimp [d]
    ring
  have denom : 4 + (k ^ 2 + d) * x ^ 2 - 4 * k * x = d * x ^ 2 := by
    calc
      _ = (k * x - 2) ^ 2 + d * x ^ 2 := by ring
      _ = _ := by rw [hx]; ring
  change (4 * k ^ 2 * h * (1 - h) * x ^ 2) /
    (4 + (1 - p * (ν * h + (1 - ν) * (1 - h))) * x ^ 2 - 4 * k * x) =
      4 * (1 - p) * h * (1 - h) / d
  rw [split, denom, hkSq]
  field_simp

#print axioms sensorReduction_eq
#print axioms perturbationCode_normalized
#print axioms sensorReduction_perturbed
#print axioms preTilt_interior
#print axioms preTilt_mean
#print axioms sensorReduction_preTilt
#print axioms terminalRotation_unitary
#print axioms recoveredCoherence
#print axioms recoveredTangent
#print axioms measuredLeadingQuotient

end WarmFlaggedPopulation
