import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Matrix
open scoped Matrix BigOperators ComplexOrder

namespace ListRisk

variable {J S E : Type*} [Fintype J] [Fintype S] [Fintype E]
variable [DecidableEq J] [DecidableEq S] [DecidableEq E]

/-- Purification with one orthogonal receiver label per list entry. -/
noncomputable def purification (a : J → ℂ) (V : J → Matrix S E ℂ) :
    Matrix (J × S) E ℂ :=
  fun i e => a i.1 * V i.1 i.2 e

/-- Count generator on the orthogonal labels. -/
noncomputable def countGenerator (k : J → ℝ) : Matrix (J × S) (J × S) ℂ :=
  diagonal (fun i => (k i.1 : ℂ))

/-- Bath density has the transposed Gram convention for coefficient matrices. -/
noncomputable def bath (V : Matrix S E ℂ) : Matrix E E ℂ := (Vᴴ * V)ᵀ

omit [DecidableEq J] [DecidableEq S] [DecidableEq E] in
private theorem gram_trace (X : Matrix S E ℂ) :
    (X * Xᴴ).trace.re = ∑ s, ∑ e, Complex.normSq (X s e) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro e _
  rw [show X s e * star (X s e) = (Complex.normSq (X s e) : ℂ) from Complex.mul_conj _]
  exact Complex.ofReal_re _

omit [Fintype E] [DecidableEq E] in
private theorem transpose_hermitian (H : Matrix E E ℂ) (hH : H.IsHermitian) :
    Hᵀ.IsHermitian := by
  ext i j
  exact hH.apply j i

private theorem residual_block (a : J → ℂ) (V : J → Matrix S E ℂ)
    (k : J → ℝ) (H : Matrix E E ℂ) (j : J) (s : S) (e : E) :
    (countGenerator (S := S) k * purification a V - purification a V * Hᵀ) (j,s) e =
      a j * (V j * ((k j : ℂ) • (1 : Matrix E E ℂ) - H)ᵀ) s e := by
  rw [Matrix.sub_apply, countGenerator, Matrix.diagonal_mul]
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_one]
  simp only [purification, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  rw [mul_sub, Finset.mul_sum]
  simp only [← mul_assoc, mul_comm (a j) (↑(k j) : ℂ)]

omit [DecidableEq J] [DecidableEq S] [DecidableEq E] in
private theorem bath_trace (V : Matrix S E ℂ) (D : Matrix E E ℂ) (hD : D.IsHermitian) :
    (V * Dᵀ * (V * Dᵀ)ᴴ).trace.re = (bath V * (D * D)).trace.re := by
  classical
  have ht := (transpose_hermitian D hD).eq
  congr 1
  calc
    _ = (V * ((D * D)ᵀ * Vᴴ)).trace := by
      simp only [Matrix.conjTranspose_mul, ht, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = ((D * D)ᵀ * (Vᴴ * V)).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [← Matrix.trace_transpose (bath V * (D * D)), Matrix.transpose_mul]
      simp [bath]

/-- Entrywise list expansion of the rectangular purification residual. The
    physical observable is H and the right-acting gauge is its transpose. -/
theorem residual_trace_eq_list (a : J → ℂ) (V : J → Matrix S E ℂ)
    (k : J → ℝ) (H : Matrix E E ℂ) (hH : H.IsHermitian) :
    let Y := countGenerator (S := S) k * purification a V - purification a V * Hᵀ
    (Y * Yᴴ).trace.re =
      ∑ j, Complex.normSq (a j) * (bath (V j) * (((k j : ℂ) • (1 : Matrix E E ℂ) - H) *
        ((k j : ℂ) • (1 : Matrix E E ℂ) - H))).trace.re := by
  dsimp only
  rw [gram_trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp only [residual_block, map_mul, ← Finset.mul_sum]
  congr 1
  rw [← gram_trace]
  apply bath_trace
  simp [Matrix.IsHermitian, hH.eq]

/-- All attainable squared residuals, keeping the Hermitian gauges explicit. -/
noncomputable def gaugeValues (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ) :
    Set ℝ :=
  Set.range fun H : {H : Matrix E E ℂ // H.IsHermitian} =>
    let Y := countGenerator (S := S) k * purification a V - purification a V * H.val
    (Y * Yᴴ).trace.re

/-- All bath-observable risk values for the same list. -/
noncomputable def riskValues (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ) :
    Set ℝ :=
  Set.range fun H : {H : Matrix E E ℂ // H.IsHermitian} =>
    ∑ j, Complex.normSq (a j) *
      (bath (V j) * (((k j : ℂ) • (1 : Matrix E E ℂ) - H.val) *
        ((k j : ℂ) • (1 : Matrix E E ℂ) - H.val))).trace.re

/-- Transposition yields an exact equality of attainable values, so both
infima and any attained least values agree. -/
theorem gaugeValues_eq_riskValues (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ) :
    gaugeValues a V k = riskValues a V k := by
  ext x
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨⟨H.valᵀ, transpose_hermitian H.val H.property⟩, ?_⟩
    have h := (residual_trace_eq_list a V k _ (transpose_hermitian H.val H.property)).symm
    simpa only [Matrix.transpose_transpose] using h
  · rintro ⟨H, rfl⟩
    exact ⟨⟨H.valᵀ, transpose_hermitian H.val H.property⟩,
      residual_trace_eq_list a V k H.val H.property⟩

#print axioms residual_trace_eq_list
#print axioms gaugeValues_eq_riskValues

end ListRisk
