import Mathlib
import MetrologyCore.SLDMeasurement

namespace SLDExistence
open Matrix
open scoped Matrix ComplexOrder BigOperators
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every Hermitian score admits a complete family of positive, orthogonal
projections on which it is scalar, allowing arbitrary degeneracies. -/
theorem spectral_measurement (L : Matrix n n ℂ) (hL : L.IsHermitian) :
    ∃ (E : n → Matrix n n ℂ) (value : n → ℝ),
      (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
      (∀ i j, E i * E j = if i=j then E i else 0) ∧
      (∀ i, L * E i = (value i : ℂ) • E i) := by
  let U : Matrix n n ℂ := hL.eigenvectorUnitary
  let P (i : n) := diagonal (fun k : n => if k=i then (1:ℂ) else 0)
  let C (X : Matrix n n ℂ) := U * X * Uᴴ
  have inv : Uᴴ * U = 1 := unitary.coe_star_mul_self hL.eigenvectorUnitary
  have inv' : U * Uᴴ = 1 := unitary.coe_mul_star_self hL.eigenvectorUnitary
  have cancel (X : Matrix n n ℂ) : Uᴴ * (U * X) = X := by rw [← Matrix.mul_assoc,inv,one_mul]
  have mult (X Y : Matrix n n ℂ) : C X * C Y = C (X*Y) := by
    simp only [C,Matrix.mul_assoc,cancel]
  let lam := hL.eigenvalues
  let Δ := diagonal (fun j => (lam j : ℂ))
  have hs : L = C Δ := hL.spectral_theorem
  refine ⟨fun i => C (P i), lam, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same _ U
    apply posSemidef_diagonal_iff.mpr
    intro k
    split <;> simp
  · have H : ∑ i, P i = 1 := by
      ext k l
      by_cases h : k=l
      · subst l; simp [P, Matrix.sum_apply]
      · simp [P, Matrix.sum_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    simp only [C, ← Matrix.sum_mul, ← Matrix.mul_sum, H, mul_one, inv']
  · intro i j
    rw [mult]
    by_cases h : i=j
    · subst j
      rw [if_pos rfl]
      apply congrArg C
      ext k l
      by_cases h' : k=l
      · subst l; simp [P]
      · simp [P,diagonal_apply_ne _ h']
    · rw [if_neg h]
      have hp : P i * P j = 0 := by
        ext k l
        by_cases h' : k=l
        · subst l
          by_cases h'' : k=i
          · subst k; simp [P,h]
          · simp [P,h'']
        · simp [P,diagonal_apply_ne _ h']
      simp [hp,C]
  · intro i
    rw [hs,mult]
    have hΔ : Δ * P i = (lam i : ℂ) • P i := by
      ext k l
      by_cases h : k=l
      · subst l
        by_cases h' : k=i
        · subst k; simp [Δ,P]
        · simp [Δ,P,h']
      · simp [Δ,P,diagonal_apply_ne _ h]
    rw [hΔ]
    simp [C]

/-- A projective measurement in the SLD eigenbasis attains the trace-square
information. The probability derivative is the ordinary derivative of Born's rule. -/
theorem exists_attaining (ρ : ℝ → Matrix n n ℂ) (D L : Matrix n n ℂ) (θ : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hL : FlaggedSLD.IsSLD (ρ θ) D L) :
    ∃ E : n → Matrix n n ℂ, (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧
      (∀ i j, E i * E j = if i=j then E i else 0) ∧
      ∑ i, (deriv (fun t => (trace (ρ t * E i)).re) θ)^2 / (trace (ρ θ*E i)).re =
        FlaggedSLD.information (ρ θ) L := by
  obtain ⟨E,v,hE,hI,hP,he⟩ := spectral_measurement L hL.1
  refine ⟨E,hE,hI,hP,?_⟩
  have hright (i) : E i * L = (v i : ℂ) • E i := by
    have H := congrArg Matrix.conjTranspose (he i)
    simpa [hL.1.eq,(hE i).isHermitian.eq] using H
  have hscore (i) : (trace (D*E i)).re = v i * (trace (ρ θ*E i)).re := by
    have H := congrArg (fun X : Matrix n n ℂ => trace (X * E i)) hL.2
    change trace ((L * ρ θ + ρ θ * L) * E i) = trace (((2:ℂ) • D)*E i) at H
    rw [Matrix.add_mul,trace_add,trace_mul_cycle L (ρ θ) (E i),hright,Matrix.smul_mul,
      trace_smul, trace_mul_comm (E i), Matrix.mul_assoc, he, Matrix.mul_smul,trace_smul,
      Matrix.smul_mul,trace_smul] at H
    have H' := congrArg Complex.re H
    norm_num [smul_eq_mul,Complex.mul_re] at H'
    linarith
  have hinfo (i) : (trace (ρ θ*(L^2*E i))).re = (v i)^2 * (trace (ρ θ*E i)).re := by
    rw [pow_two, Matrix.mul_assoc L, he, Matrix.mul_smul,he,Matrix.mul_smul,
      Matrix.mul_smul,trace_smul,trace_smul]
    simp [smul_eq_mul,Complex.mul_re,pow_two,mul_assoc]
  simp_rw [(SLDMeasurement.born_hasDerivAt ρ D _ θ hD).deriv, hscore]
  calc
    _ = ∑ i, (trace (ρ θ*(L^2*E i))).re := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hinfo]
      by_cases hz : (trace (ρ θ*E i)).re = 0
      · simp [hz]
      · field_simp
    _ = _ := by
      unfold FlaggedSLD.information
      rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.mul_sum,hI,mul_one]

end SLDExistence
