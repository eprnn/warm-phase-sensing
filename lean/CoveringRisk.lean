import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Tactic

set_option autoImplicit false

open Matrix Complex
open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace CoveringRisk

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Op (ι : Type*) := Matrix ι ι ℂ

structure Density (ι : Type*) [Fintype ι] where
  matrix : Op ι
  positive : matrix.PosSemidef
  normalized : matrix.trace = 1

/-- Real expectation of an effect against a Hermitian operator. -/
noncomputable def mean (A C : Op ι) : ℝ := ((A * C).trace).re

private theorem mean_nonneg {A C : Op ι} (hA : A.PosSemidef) (hC : C.PosSemidef) :
    0 ≤ mean A C := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hC)
  have hc : C = Bᴴ * B := hB
  unfold mean
  rw [hc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa only [Matrix.mul_assoc] using
    (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same B).trace_nonneg).1

private theorem mean_bounded {A C : Op ι} {b : ℝ} (hA : A.PosSemidef)
    (hC : (b • (1 : Op ι) - C).PosSemidef) :
    mean A C ≤ b * A.trace.re := by
  have h := mean_nonneg hA hC
  simpa [mean, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul] using h

/-- Half of the trace norm of a Hermitian trace-zero difference, expressed as
the trace of its positive Jordan part. -/
noncomputable def jordanDistance (ρ σ : Density ι) : ℝ :=
  ((ρ.matrix - σ.matrix)⁺).trace.re

theorem jordanDistance_nonneg (ρ σ : Density ι) :
    0 ≤ jordanDistance ρ σ :=
  (Complex.nonneg_iff.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg (ρ.matrix - σ.matrix))).trace_nonneg).1

theorem effect_stability (ρ σ : Density ι) (C : Op ι) (b : ℝ)
    (hC : C.PosSemidef) (hB : (b • (1 : Op ι) - C).PosSemidef) :
    |mean ρ.matrix C - mean σ.matrix C| ≤ b * jordanDistance ρ σ := by
  let Δ := ρ.matrix - σ.matrix
  let P := Δ⁺
  let N := Δ⁻
  have hΔ : IsSelfAdjoint Δ :=
    (show IsSelfAdjoint ρ.matrix from ρ.positive.isHermitian).sub
      (show IsSelfAdjoint σ.matrix from σ.positive.isHermitian)
  have hdiff : P - N = Δ := CFC.posPart_sub_negPart _ hΔ
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _)
  have hN : N.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg _)
  have ht := congrArg (fun A : Op ι => A.trace.re) hdiff
  have heq : P.trace.re = N.trace.re := by
    change (P - N).trace.re = (ρ.matrix - σ.matrix).trace.re at ht
    apply sub_eq_zero.mp
    simpa [Matrix.trace_sub, ρ.normalized, σ.normalized] using ht
  have hm := congrArg (fun A : Op ι => mean A C) hdiff
  change mean (P - N) C = mean (ρ.matrix - σ.matrix) C at hm
  simp only [mean, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hm
  change mean P C - mean N C = mean ρ.matrix C - mean σ.matrix C at hm
  change |mean ρ.matrix C - mean σ.matrix C| ≤ b * P.trace.re
  rw [← hm, abs_le]
  have hPN := mean_nonneg hP hC
  have hNN := mean_nonneg hN hC
  have hPB := mean_bounded hP hB
  have hNB := mean_bounded hN hB
  rw [← heq] at hNB
  exact ⟨by linarith, by linarith⟩

private theorem infimum_stability {X : Type*} [Nonempty X]
    (f g : X → ℝ) (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z)
    (d : ℝ) (h : ∀ z, |f z - g z| ≤ d) :
    |sInf (Set.range f) - sInf (Set.range g)| ≤ d := by
  have bf : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hf z⟩
  have bg : BddBelow (Set.range g) := ⟨0, by rintro _ ⟨z, rfl⟩; exact hg z⟩
  apply abs_le.mpr
  constructor
  · have H : sInf (Set.range g) - d ≤ sInf (Set.range f) := by
      apply le_csInf (Set.range_nonempty f)
      rintro _ ⟨z, rfl⟩
      have h₁ := (abs_le.mp (h z)).1
      have h₂ := csInf_le bg ⟨z, rfl⟩
      linarith
    linarith
  · have H : sInf (Set.range f) - d ≤ sInf (Set.range g) := by
      apply le_csInf (Set.range_nonempty g)
      rintro _ ⟨z, rfl⟩
      have h₁ := (abs_le.mp (h z)).2
      have h₂ := csInf_le bf ⟨z, rfl⟩
      linarith
    linarith

/-- Count law of a common ensemble, with possible zero-weight shells. -/
structure CountLaw (n : ℕ) where
  weight : Fin (n+1) → ℝ
  nonnegative : ∀ k, 0 ≤ weight k
  normalized : ∑ k, weight k = 1

variable {n : ℕ}

/-- Half trace distance of count-block-diagonal states with the same count law,
using the positive Jordan part on each normalized conditional state. -/
noncomputable def cqDistance (law : CountLaw n)
    (ρ σ : Fin (n+1) → Density ι) : ℝ :=
  ∑ k, law.weight k * jordanDistance (ρ k) (σ k)

noncomputable def risk {X : Type*} (law : CountLaw n) (ρ : Fin (n+1) → Density ι)
    (cost : X → Fin (n+1) → Op ι) : ℝ :=
  sInf (Set.range fun z => ∑ k, law.weight k * mean (ρ k).matrix (cost z k))

/-- Uniform effect bound passes to the optimized finite cq risk. -/
theorem optimized_effect_risk_stability {X : Type*} [Nonempty X]
    (law : CountLaw n) (ρ σ : Fin (n+1) → Density ι)
    (cost : X → Fin (n+1) → Op ι) (b : ℝ)
    (h_pos : ∀ z k, (cost z k).PosSemidef)
    (h_upper : ∀ z k, (b • (1 : Op ι) - cost z k).PosSemidef) :
    |risk law ρ cost - risk law σ cost| ≤ b * cqDistance law ρ σ := by
  unfold risk
  apply infimum_stability
  · intro z
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (law.nonnegative k) (mean_nonneg (ρ k).positive (h_pos z k))
  · intro z
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (law.nonnegative k) (mean_nonneg (σ k).positive (h_pos z k))
  · intro z
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k, |law.weight k * mean (ρ k).matrix (cost z k) -
          law.weight k * mean (σ k).matrix (cost z k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, b * (law.weight k * jordanDistance (ρ k) (σ k)) := by
        apply Finset.sum_le_sum
        intro k _
        rw [← mul_sub, abs_mul, abs_of_nonneg (law.nonnegative k), mul_left_comm b]
        exact mul_le_mul_of_nonneg_left
          (effect_stability (ρ k) (σ k) (cost z k) b (h_pos z k) (h_upper z k))
          (law.nonnegative k)
      _ = _ := by rw [cqDistance, Finset.mul_sum]

/-- A real spectrum in an orthonormal basis, represented by an actual matrix. -/
noncomputable def spectral (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℝ) : Op ι :=
  (U : Op ι) * diagonal (fun i => (v i : ℂ)) * (U : Op ι)ᴴ

private theorem spectral_nonneg (U : Matrix.unitaryGroup ι ℂ)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) : (spectral U v).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0 : ℂ) ≤ (v i : ℂ)
  exact Complex.nonneg_iff.mpr ⟨by simpa using hv i, by simp⟩

private theorem spectral_sub (U : Matrix.unitaryGroup ι ℂ) (v w : ι → ℝ) :
    spectral U (fun i => v i - w i) = spectral U v - spectral U w := by
  simp only [spectral, Complex.ofReal_sub]
  rw [← diagonal_sub, Matrix.mul_sub, Matrix.sub_mul]

private theorem spectral_const (U : Matrix.unitaryGroup ι ℂ) (b : ℝ) :
    spectral U (fun _ => b) = b • (1 : Op ι) := by
  have hd : diagonal (fun _ : ι => (b : ℂ)) = b • (1 : Op ι) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [spectral, hd, Matrix.mul_smul, Matrix.smul_mul, mul_one]
  exact congrArg (b • ·) (Matrix.mem_unitaryGroup_iff.mp U.property)

private theorem spectral_square (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℝ) :
    spectral U (fun i => (v i)^2) = (spectral U v)^2 := by
  let M := (U : Op ι)
  let D := diagonal (fun i => (v i : ℂ))
  have hd : diagonal (fun i => (((v i)^2 : ℝ) : ℂ)) = D * D := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    simp [pow_two]
  have hu : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  unfold spectral
  rw [hd, pow_two]
  change M * (D * D) * Mᴴ = (M * D * Mᴴ) * (M * D * Mᴴ)
  calc
    _ = M * (D * (Mᴴ * M) * D) * Mᴴ := by rw [hu, mul_one]
    _ = _ := by noncomm_ring

abbrev ClippedEstimator (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :=
  Matrix.unitaryGroup ι ℂ × (ι → Set.Icc (0 : ℝ) (n : ℝ))

private instance clipped_nonempty : Nonempty (ClippedEstimator ι n) :=
  ⟨(1, fun _ => ⟨0, le_rfl, Nat.cast_nonneg n⟩)⟩

/-- Hermitian estimator with all eigenvalues clipped to the count interval. -/
noncomputable def estimator (e : ClippedEstimator ι n) : Op ι :=
  spectral e.1 (fun i => e.2 i)

noncomputable def quadraticCost (e : ClippedEstimator ι n) (k : Fin (n+1)) : Op ι :=
  spectral e.1 (fun i => ((k.val : ℝ) - (e.2 i : ℝ))^2)

theorem quadraticCost_eq (e : ClippedEstimator ι n) (k : Fin (n+1)) :
    quadraticCost e k = ((k.val : ℝ) • (1 : Op ι) - estimator e)^2 := by
  rw [quadraticCost, spectral_square, spectral_sub, spectral_const, estimator]

private theorem quadraticCost_bounds (e : ClippedEstimator ι n) (k : Fin (n+1)) :
    (quadraticCost e k).PosSemidef ∧
      (((n : ℝ)^2) • (1 : Op ι) - quadraticCost e k).PosSemidef := by
  constructor
  · exact spectral_nonneg e.1 (fun i => sq_nonneg _)
  · rw [quadraticCost, ← spectral_const e.1, ← spectral_sub]
    apply spectral_nonneg
    intro i
    have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have h₀ : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hi₀ : (0 : ℝ) ≤ (e.2 i : ℝ) := (e.2 i).property.1
    have hi₁ : (e.2 i : ℝ) ≤ n := (e.2 i).property.2
    have h_abs : |(k.val : ℝ) - (e.2 i : ℝ)| ≤ n :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    exact sub_nonneg.mpr (sq_le_sq.mpr (by simpa using h_abs))

noncomputable def quadraticRisk (law : CountLaw n) (ρ : Fin (n+1) → Density ι) : ℝ :=
  risk law ρ quadraticCost

private theorem spectral_hermitian (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℝ) :
    (spectral U v).IsHermitian := by
  have hd : (diagonal (fun i => (v i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => by simp)
  show (spectral U v)ᴴ = spectral U v
  unfold spectral
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hd.eq,
    Matrix.mul_assoc]

private theorem hermitian_spectral {H : Op ι} (hH : H.IsHermitian) :
    H = spectral hH.eigenvectorUnitary hH.eigenvalues := by
  simpa only [spectral, ← star_eq_conjTranspose, Function.comp_apply] using hH.spectral_theorem

private theorem spectral_cost (U : Matrix.unitaryGroup ι ℂ) (v : ι → ℝ) (k : ℝ) :
    ((k • (1 : Op ι)) - spectral U v)^2 =
      spectral U (fun i => (k-v i)^2) := by
  rw [spectral_square, spectral_sub, spectral_const]

private noncomputable def clip (n : ℕ) (x : ℝ) : Set.Icc (0 : ℝ) (n : ℝ) :=
  ⟨max 0 (min (n : ℝ) x), le_max_left _ _,
    max_le (Nat.cast_nonneg n) (min_le_left _ _)⟩

private theorem clip_square_le (k x : ℝ) (h₀ : 0 ≤ k) (h₁ : k ≤ (n : ℝ)) :
    (k - (clip n x : ℝ))^2 ≤ (k-x)^2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply sq_le_sq.mpr
  by_cases hx₀ : x < 0
  · have hx₁ : x ≤ n := le_trans hx₀.le hn
    simp only [clip, min_eq_right hx₁, max_eq_left hx₀.le, sub_zero, abs_of_nonneg h₀,
      abs_of_nonneg (show 0 ≤ k-x by linarith)]
    linarith
  · by_cases hx₁ : x ≤ n
    · simp [clip, min_eq_right hx₁, max_eq_right (le_of_not_gt hx₀)]
    · have hnx : (n : ℝ) ≤ x := le_of_not_ge hx₁
      simp only [clip, min_eq_left hnx, max_eq_right hn, abs_of_nonpos (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr (h₁.trans hnx))]
      linarith

private theorem mean_mono {A C D : Op ι} (hA : A.PosSemidef) (h : (D-C).PosSemidef) :
    mean A C ≤ mean A D := by
  have H := mean_nonneg hA h
  simp only [mean, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at H ⊢
  linarith

abbrev HermitianEstimator (ι : Type*) := {H : Op ι // H.IsHermitian}

private noncomputable def hermitianCost (H : HermitianEstimator ι) (k : Fin (n+1)) : Op ι :=
  ((k.val : ℝ) • (1 : Op ι) - H.val)^2

/-- The infimum over all Hermitian operators, without bounds on their spectra. -/
noncomputable def hermitianRisk (law : CountLaw n) (ρ : Fin (n+1) → Density ι) : ℝ :=
  risk law ρ hermitianCost

theorem clipping_preserves_risk (law : CountLaw n) (ρ : Fin (n+1) → Density ι) :
    quadraticRisk law ρ = hermitianRisk law ρ := by
  let f (z : ClippedEstimator ι n) := ∑ k, law.weight k * mean (ρ k).matrix (quadraticCost z k)
  let g (H : HermitianEstimator ι) :=
    ∑ k, law.weight k * mean (ρ k).matrix (hermitianCost H k)
  have bf : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact Finset.sum_nonneg fun k _ =>
      mul_nonneg (law.nonnegative k) (mean_nonneg (ρ k).positive (quadraticCost_bounds z k).1)
  have hg (H : HermitianEstimator ι) (k : Fin (n+1)) :
      hermitianCost H k =
        spectral H.property.eigenvectorUnitary (fun i => ((k.val : ℝ) - H.property.eigenvalues i)^2) := by
    exact (congrArg (fun A : Op ι => ((k.val : ℝ) • (1 : Op ι) - A)^2)
      (hermitian_spectral H.property)).trans (spectral_cost _ _ _)
  have bg : BddBelow (Set.range g) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨H, rfl⟩
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg (law.nonnegative k)
    apply mean_nonneg (ρ k).positive
    rw [hg]
    exact spectral_nonneg _ (fun i => sq_nonneg _)
  letI : Nonempty (HermitianEstimator ι) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩
  change sInf (Set.range f) = sInf (Set.range g)
  apply le_antisymm
  · apply le_csInf (Set.range_nonempty g)
    rintro _ ⟨H, rfl⟩
    let e : ClippedEstimator ι n :=
      (H.property.eigenvectorUnitary, fun i => clip n (H.property.eigenvalues i))
    apply (csInf_le bf (Set.mem_range_self e)).trans
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (law.nonnegative k)
    apply mean_mono (ρ k).positive
    rw [hg, quadraticCost, ← spectral_sub]
    apply spectral_nonneg
    intro i
    apply sub_nonneg.mpr (clip_square_le _ _ (Nat.cast_nonneg _ ) ?_)
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  · apply le_csInf (Set.range_nonempty f)
    rintro _ ⟨e, rfl⟩
    let H : HermitianEstimator ι := ⟨estimator e, spectral_hermitian e.1 _⟩
    apply (csInf_le bg (Set.mem_range_self H)).trans
    apply Finset.sum_le_sum
    intro k _
    rw [quadraticCost_eq]
    exact le_rfl

theorem quadratic_risk_stability (law : CountLaw n) (ρ σ : Fin (n+1) → Density ι) :
    |quadraticRisk law ρ - quadraticRisk law σ| ≤ (n : ℝ)^2 * cqDistance law ρ σ :=
  optimized_effect_risk_stability law ρ σ quadraticCost _ (fun e k => (quadraticCost_bounds e k).1)
    (fun e k => (quadraticCost_bounds e k).2)

/-- The comparison also holds for the original unrestricted Hermitian estimator. -/
theorem hermitian_risk_stability (law : CountLaw n) (ρ σ : Fin (n+1) → Density ι) :
    |hermitianRisk law ρ - hermitianRisk law σ| ≤ (n : ℝ)^2 * cqDistance law ρ σ := by
  rw [← clipping_preserves_risk, ← clipping_preserves_risk]
  exact quadratic_risk_stability law ρ σ

/-- The purification-to-QFI identities are independent physical inputs. -/
theorem qfi_stability_of_risk_identity (law : CountLaw n) (ρ σ : Fin (n+1) → Density ι)
    (F₁ F₂ : ℝ) (h₁ : F₁ = 4 * hermitianRisk law ρ) (h₂ : F₂ = 4 * hermitianRisk law σ) :
    |F₁ - F₂| ≤ 4 * (n : ℝ)^2 * cqDistance law ρ σ := by
  rw [h₁, h₂, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hermitian_risk_stability law ρ σ) (by norm_num)

#print axioms effect_stability
#print axioms optimized_effect_risk_stability
#print axioms clipping_preserves_risk
#print axioms quadratic_risk_stability
#print axioms hermitian_risk_stability
#print axioms qfi_stability_of_risk_identity

end CoveringRisk
