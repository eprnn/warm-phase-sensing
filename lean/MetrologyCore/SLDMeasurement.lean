import Mathlib
import MetrologyCore.FlaggedSLD

/-! Classical Fisher information of an arbitrary finite POVM is bounded by
the trace-square information of each physical SLD. No inverse state is used. -/
namespace SLDMeasurement

open Matrix
open scoped BigOperators Matrix ComplexOrder MatrixOrder
variable {n o : Type*} [Fintype n] [DecidableEq n] [Fintype o]

private theorem pairing_nonneg {ρ B : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (trace (ρ * B)).re := by
  obtain ⟨C,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  change 0 ≤ (trace (Cᴴ * C * B)).re
  rw [Matrix.mul_assoc, trace_mul_comm Cᴴ]
  exact (Complex.nonneg_iff.mp (hB.mul_mul_conjTranspose_same C).trace_nonneg).1

omit [DecidableEq n] in
private theorem score_pairing {ρ D L : Matrix n n ℂ} (E : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD ρ D L) :
    trace (ρ * (L * E)) + trace (ρ * (E * L)) = 2 * trace (D * E) := by
  have H := congrArg (fun M : Matrix n n ℂ => trace (M * E)) hL.2
  simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul] at H
  rw [trace_mul_cycle L ρ E, trace_mul_comm (E*L) ρ, Matrix.mul_assoc ρ L E] at H
  rwa [add_comm] at H

/-- The nonnegative trace of the completed square gives the variational
Fisher bound for any real outcome score, including zero-probability effects. -/
theorem one_effect (ρ D L E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) (hL : FlaggedSLD.IsSLD ρ D L) (t : ℝ) :
    2*t*(trace (D*E)).re - t^2*(trace (ρ*E)).re ≤ (trace (ρ*(L*E*L))).re := by
  let T : Matrix n n ℂ := L - (t : ℂ) • 1
  have ht : Tᴴ = T := by
    simp [T, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hL.1.eq]
  have hpos := hE.conjTranspose_mul_mul_same T
  rw [ht] at hpos
  have H := pairing_nonneg hρ hpos
  have hs := congrArg Complex.re (score_pairing E hL)
  norm_num [Complex.mul_re] at hs
  simp only [T, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at H
  nlinarith only [H, congrArg (fun x : ℝ => t*x) hs]

/-- A zero-probability outcome has zero score numerator, also at singular states. -/
theorem zero_probability_tangent (ρ D L E : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (hE : E.PosSemidef) (hL : FlaggedSLD.IsSLD ρ D L) (hp : (trace (ρ*E)).re = 0) :
    (trace (D*E)).re = 0 := by
  by_contra hd
  let c := (trace (ρ*(L*E*L))).re
  have H := one_effect ρ D L E hρ hE hL ((c+1)/(2*(trace (D*E)).re))
  rw [hp, mul_zero, sub_zero] at H
  have hcancel : 2*((c+1)/(2*(trace (D*E)).re))*(trace (D*E)).re = c+1 := by
    field_simp
  rw [hcancel] at H
  change c + 1 ≤ c at H
  linarith

omit [DecidableEq n] in
/-- Derivative of the actual Born probability along an entrywise differentiable
physical state path. -/
theorem born_hasDerivAt (ρ : ℝ → Matrix n n ℂ) (D E : Matrix n n ℂ) (θ : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ) :
    HasDerivAt (fun t => (trace (ρ t * E)).re) (trace (D*E)).re θ := by
  have H : HasDerivAt (fun t => trace (ρ t * E)) (trace (D*E)) θ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hD i j).mul_const (E j i)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ H

/-- Finite POVM Fisher information, with a zero contribution when the outcome
has probability zero (real division in Lean is total). -/
theorem measurement_fisher_le (ρ D L : Matrix n n ℂ) (E : o → Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (hL : FlaggedSLD.IsSLD ρ D L)
    (hE : ∀ i, (E i).PosSemidef) (hPOVM : ∑ i, E i = 1) :
    ∑ i, (trace (D*E i)).re^2 / (trace (ρ*E i)).re ≤ FlaggedSLD.information ρ L := by
  calc
    _ ≤ ∑ i, (trace (ρ*(L*E i*L))).re := by
      apply Finset.sum_le_sum
      intro i _
      let p := (trace (ρ*E i)).re
      let d := (trace (D*E i)).re
      change d^2 / p ≤ _
      by_cases hp : p = 0
      · rw [hp, div_zero]
        simpa using one_effect ρ D L (E i) hρ (hE i) hL 0
      · have H := one_effect ρ D L (E i) hρ (hE i) hL (d/p)
        change 2*(d/p)*d-(d/p)^2*p ≤ _ at H
        convert H using 1
        field_simp
        ring
    _ = _ := by
      unfold FlaggedSLD.information
      rw [← Complex.re_sum, ← Matrix.trace_sum]
      congr 2
      rw [← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, hPOVM, mul_one, pow_two]

/-- Operational form for the ordinary derivative of each Born probability. -/
theorem born_fisher_le (ρ : ℝ → Matrix n n ℂ) (D L : Matrix n n ℂ) (θ : ℝ)
    (E : o → Matrix n n ℂ) (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : (ρ θ).PosSemidef) (hL : FlaggedSLD.IsSLD (ρ θ) D L)
    (hE : ∀ i, (E i).PosSemidef) (hPOVM : ∑ i, E i = 1) :
    ∑ i, (deriv (fun t => (trace (ρ t * E i)).re) θ)^2 / (trace (ρ θ*E i)).re ≤
      FlaggedSLD.information (ρ θ) L := by
  simp_rw [(born_hasDerivAt ρ D _ θ hD).deriv]
  exact measurement_fisher_le (ρ θ) D L E hρ hL hE hPOVM

end SLDMeasurement
