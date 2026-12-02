import Mathlib

/-!
# Charge-sector reduction of the thermal Kraus gauge

The two no-jump coordinates share one environment charge. The up and down
jumps have distinct charges. A real projection onto these three blocks
preserves the full operator constraint and decreases the weighted residual.
-/

set_option autoImplicit false

namespace WarmThermalGaugeReduction

noncomputable section

abbrev Gauge := Matrix (Fin 4) (Fin 4) ℂ
abbrev Vec2 := Fin 2 → ℝ
abbrev Amplitudes := Fin 2 → Fin 2 → Fin 4 → ℝ

/-- Environment amplitude indexed by input, receiver output, environment.
The first two environment coordinates are no-jump, then up, then down. -/
def columns (v w : Vec2) (r s : ℝ) : Amplitudes :=
  ![![![v 0, v 1, 0, 0], ![0, 0, r, 0]],
    ![![0, 0, 0, s], ![w 0, w 1, 0, 0]]]

def groundNoJump (p ν : ℝ) : Vec2 :=
  ![Real.sqrt (1 - ν), Real.sqrt ν * Real.sqrt (1 - p)]

def excitedNoJump (p ν : ℝ) : Vec2 :=
  ![Real.sqrt (1 - ν) * Real.sqrt (1 - p), Real.sqrt ν]

def thermalColumns (p ν : ℝ) : Amplitudes :=
  columns (groundNoJump p ν) (excitedNoJump p ν)
    (Real.sqrt (p * ν)) (Real.sqrt (p * (1 - ν)))

def charge (i : Fin 4) : Fin 3 := ![0, 0, 1, 2] i

private def requiredCharge (x y : Fin 2) : Fin 3 :=
  if x = y then 0 else if x = 0 then 1 else 2

private theorem requiredCharge_injective (y : Fin 2) :
    Function.Injective (fun x => requiredCharge x y) := by
  intro x z eq
  fin_cases x <;> fin_cases z <;> fin_cases y <;> simp_all [requiredCharge]

private theorem columns_zero_if_inactive (v w : Vec2) (r s : ℝ)
    (x y : Fin 2) (i : Fin 4) (hi : charge i ≠ requiredCharge x y) :
    columns v w r s x y i = 0 := by
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    simp_all [columns, charge, requiredCharge]

def phase (x : Fin 2) : ℝ := if x = 0 then 0 else 1

/-- Entry of VG - (I ⊗ H)V in the real Stinespring basis. -/
def residual (V : Amplitudes) (H : Gauge)
    (x y : Fin 2) (i : Fin 4) : ℂ :=
  (phase x * V x y i : ℝ) - ∑ j : Fin 4, H i j * (V x y j : ℂ)

/-- Entry of V†R(H). The displayed Stinespring coefficients are real. -/
def beta (V : Amplitudes) (H : Gauge) (x z : Fin 2) : ℂ :=
  ∑ y : Fin 2, ∑ i : Fin 4, (V x y i : ℂ) * residual V H z y i

/-- Squared Hilbert–Schmidt norm of R(H)C for C with diagonal
entries √h and √(1-h), in population coordinates. -/
def cost (V : Amplitudes) (h : ℝ) (H : Gauge) : ℝ :=
  h * (∑ y : Fin 2, ∑ i : Fin 4, Complex.normSq (residual V H 0 y i)) +
  (1 - h) * (∑ y : Fin 2, ∑ i : Fin 4, Complex.normSq (residual V H 1 y i))

/-- Keep the real part within each allowed charge block. -/
def projection (H : Gauge) : Gauge :=
  fun i j => if charge i = charge j then ((H i j).re : ℂ) else 0

theorem projection_apply (H : Gauge) :
    projection H =
      (!![↑(H 0 0).re, ↑(H 0 1).re, 0, 0;
         ↑(H 1 0).re, ↑(H 1 1).re, 0, 0;
         0, 0, ↑(H 2 2).re, 0;
         0, 0, 0, ↑(H 3 3).re] : Gauge) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [projection, charge]

theorem projection_hermitian (H : Gauge) (hH : H.IsHermitian) :
    (projection H).IsHermitian := by
  apply Matrix.ext
  intro i j
  have he := congrFun (congrFun hH j) i
  change star (H i j) = H j i at he
  have hre : (H j i).re = (H i j).re := by
    rw [← he]
    rfl
  change star (projection H j i) = projection H i j
  by_cases hc : charge i = charge j
  · unfold projection
    rw [if_pos hc.symm, if_pos hc, hre]
    simp
  · unfold projection
    rw [if_neg (Ne.symm hc), if_neg hc, star_zero]

private theorem projection_residual
    {V : Amplitudes} (hV : ∀ x y i, charge i ≠ requiredCharge x y → V x y i = 0)
    (H : Gauge) (x y : Fin 2) (i : Fin 4) :
    residual V (projection H) x y i =
      if charge i = requiredCharge x y then ((residual V H x y i).re : ℂ) else 0 := by
  by_cases hi : charge i = requiredCharge x y
  · simp only [hi, if_true, residual]
    rw [Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.ofReal_sub, Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : charge j = requiredCharge x y
    · simp [projection, hi, hj, Complex.mul_re]
    · simp [hV x y j hj]
  · simp only [hi, if_false, residual, hV x y i hi, mul_zero, Complex.ofReal_zero,
      zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : charge j = requiredCharge x y
    · simp [projection, hj, hi]
    · simp [hV x y j hj]

private theorem projection_beta
    {V : Amplitudes} (hV : ∀ x y i, charge i ≠ requiredCharge x y → V x y i = 0)
    (H : Gauge) (x z : Fin 2) :
    beta V (projection H) x z = if x = z then ((beta V H x x).re : ℂ) else 0 := by
  by_cases hxz : x = z
  · subst z
    simp only [if_true, beta, Complex.re_sum, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : charge i = requiredCharge x y
    · simp [projection_residual hV H, hi, Complex.mul_re]
    · simp [hV x y i hi]
  · simp only [hxz, if_false, beta]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : charge i = requiredCharge x y
    · have hnot : charge i ≠ requiredCharge z y := by
        intro he
        exact hxz (requiredCharge_injective y (hi.symm.trans he))
      simp [projection_residual hV H, hnot]
    · simp [hV x y i hi]

private theorem projection_cost_le
    {V : Amplitudes} (hV : ∀ x y i, charge i ≠ requiredCharge x y → V x y i = 0)
    (H : Gauge) {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    cost V h (projection H) ≤ cost V h H := by
  have pointwise (x y : Fin 2) (i : Fin 4) :
      Complex.normSq (residual V (projection H) x y i) ≤
        Complex.normSq (residual V H x y i) := by
    rw [projection_residual hV H]
    split
    · simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
      linarith [mul_self_nonneg (residual V H x y i).im]
    · simpa only [map_zero] using Complex.normSq_nonneg (residual V H x y i)
  have column (x : Fin 2) :
      (∑ y : Fin 2, ∑ i : Fin 4, Complex.normSq (residual V (projection H) x y i)) ≤
        ∑ y : Fin 2, ∑ i : Fin 4, Complex.normSq (residual V H x y i) :=
    Finset.sum_le_sum (fun y _ => Finset.sum_le_sum (fun i _ => pointwise x y i))
  exact add_le_add (mul_le_mul_of_nonneg_left (column 0) hh₀)
    (mul_le_mul_of_nonneg_left (column 1) (sub_nonneg.mpr hh₁))

/-- Projection preserves the full complex operator equation and can only
improve the fixed-population residual, including for all off-sector entries. -/
theorem columns_projection {v w : Vec2} {r s : ℝ} (H : Gauge)
    (hH : H.IsHermitian) (hβ : ∀ x z, beta (columns v w r s) H x z = 0)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (projection H).IsHermitian ∧
      (∀ x z, beta (columns v w r s) (projection H) x z = 0) ∧
      cost (columns v w r s) h (projection H) ≤ cost (columns v w r s) h H := by
  refine ⟨projection_hermitian H hH, ?_, ?_⟩
  · intro x z
    rw [projection_beta (columns_zero_if_inactive v w r s) H, hβ]
    simp
  · exact projection_cost_le (columns_zero_if_inactive v w r s) H hh₀ hh₁

theorem thermal_projection (p ν : ℝ) (H : Gauge)
    (hH : H.IsHermitian) (hβ : ∀ x z, beta (thermalColumns p ν) H x z = 0)
    {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    (projection H).IsHermitian ∧
      (∀ x z, beta (thermalColumns p ν) (projection H) x z = 0) ∧
      cost (thermalColumns p ν) h (projection H) ≤ cost (thermalColumns p ν) h H :=
  columns_projection H hH hβ hh₀ hh₁

#print axioms projection_apply
#print axioms projection_hermitian
#print axioms columns_projection
#print axioms thermal_projection

end

end WarmThermalGaugeReduction
