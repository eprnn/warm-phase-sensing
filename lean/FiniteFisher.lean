import Mathlib
import MetrologyCore.SLDExistence
import MetrologyCore.SLDExistenceAttainment

/-!
Finite measurement Fisher information for the operational definition in the
thermal full-shell specification. The SLD lemmas used below are in MetrologyCore.
This file connects their arbitrary finite measurement types to the original
supremum indexed by Fin m, and isolates the scalar information carried by
a derivative of a calibrated outcome statistic.
-/

set_option autoImplicit false

open Filter Matrix Topology
open scoped BigOperators Matrix ComplexOrder

namespace WarmComplementary

noncomputable def finiteFisher {o : Type*} [Fintype o] (p d : o → ℝ) : ℝ :=
  ∑ i, d i ^ 2 / p i

noncomputable def scoreObjective {o : Type*} [Fintype o]
    (p d a : o → ℝ) : ℝ :=
  ∑ i, (2 * a i * d i - p i * a i ^ 2)

/-- The score \(d_i/p_i\) maximizes the quadratic objective. Outcomes of zero
probability may have arbitrary score when their derivative also vanishes. -/
theorem scoreObjective_max {o : Type*} [Fintype o] (p d : o → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, p i = 0 → d i = 0) :
    IsGreatest (Set.range (scoreObjective p d)) (finiteFisher p d) := by
  constructor
  · refine ⟨fun i => d i / p i, ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    by_cases hz : p i = 0
    · simp [hz, hd i hz]
    · field_simp
      ring
  · rintro _ ⟨a, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    by_cases hz : p i = 0
    · simp [hz, hd i hz]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      apply (le_div_iff₀ hpos).2
      nlinarith only [sq_nonneg (p i * a i - d i)]

/-- A real statistic with nonzero second moment gives a Fisher lower bound.
Choosing a centered statistic replaces the second moment by its variance. -/
theorem moment_lower_bound {o : Type*} [Fintype o] (p d a : o → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hd : ∀ i, p i = 0 → d i = 0)
    (hvar : 0 < ∑ i, p i * a i ^ 2) :
    (∑ i, a i * d i) ^ 2 / (∑ i, p i * a i ^ 2) ≤ finiteFisher p d := by
  let s := ∑ i, a i * d i
  let v := ∑ i, p i * a i ^ 2
  let c := s / v
  have hc : scoreObjective p d (fun i => c * a i) = 2 * c * s - c ^ 2 * v := by
    unfold scoreObjective s v
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h := (scoreObjective_max p d hp hd).2 ⟨fun i => c * a i, rfl⟩
  rw [hc] at h
  have hEq : 2 * c * s - c ^ 2 * v = s ^ 2 / v := by
    dsimp [c]
    field_simp [show v ≠ 0 from ne_of_gt hvar]
    ring
  simpa only [hEq] using h

/-- Positivity on a two-sided neighborhood forces the tangent to vanish at
every zero-probability outcome. -/
theorem tangent_zero_at_kernel {o : Type*}
    (p : o → ℝ → ℝ) (d : o → ℝ) {θ : ℝ}
    (hp : ∀ i, ∀ᶠ t in 𝓝 θ, 0 ≤ p i t)
    (hderiv : ∀ i, HasDerivAt (p i) (d i) θ)
    (i : o) (hi : p i θ = 0) : d i = 0 := by
  have hmin : IsLocalMin (p i) θ := by
    filter_upwards [hp i] with t ht
    simpa [hi] using ht
  rw [← (hderiv i).deriv]
  exact hmin.deriv_eq_zero

section Operational

variable {n : Type*} [Fintype n] [DecidableEq n]

def FinitePOVM {m : ℕ} (M : Fin m → Matrix n n ℂ) : Prop :=
  (∀ a, (M a).PosSemidef) ∧ ∑ a, M a = 1

noncomputable def operationalFisher {m : ℕ}
    (ρ : ℝ → Matrix n n ℂ) (M : Fin m → Matrix n n ℂ) (θ : ℝ) : ℝ :=
  ∑ a, (deriv (fun t => (trace (ρ t * M a)).re) θ)^2 / (trace (ρ θ * M a)).re

noncomputable def operationalInfo (ρ : ℝ → Matrix n n ℂ) (θ : ℝ) : ℝ :=
  sSup {v | ∃ (m : ℕ) (M : Fin m → Matrix n n ℂ),
    FinitePOVM M ∧ v = operationalFisher ρ M θ}

/-- The SLD information is the greatest finite-POVM Fisher value. The
eigenbasis POVM is explicitly brought into the historical Fin m domain. -/
theorem operationalInfo_eq_sld (ρ : ℝ → Matrix n n ℂ) (D L : Matrix n n ℂ) (θ : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : (ρ θ).PosSemidef) (hL : FlaggedSLD.IsSLD (ρ θ) D L) :
    operationalInfo ρ θ = FlaggedSLD.information (ρ θ) L := by
  unfold operationalInfo
  apply IsGreatest.csSup_eq
  constructor
  · classical
    obtain ⟨E, hE, hsum, _, hF⟩ := SLDExistence.exists_attaining ρ D L θ hD hL
    let e := (Fintype.equivFin n).symm
    refine ⟨Fintype.card n, E ∘ e, ⟨fun i => hE (e i), ?_⟩, ?_⟩
    · change ∑ i, E (e i) = 1
      rwa [Equiv.sum_comp e E]
    · unfold operationalFisher
      let g (i : n) := (deriv (fun t => (trace (ρ t * E i)).re) θ)^2 /
        (trace (ρ θ * E i)).re
      change FlaggedSLD.information (ρ θ) L = ∑ i, g (e i)
      rw [Equiv.sum_comp e g]
      exact hF.symm
  · rintro _ ⟨m, M, ⟨hM, hsum⟩, rfl⟩
    exact SLDMeasurement.born_fisher_le ρ D L θ M hD hρ hL hM hsum

/-- An entrywise two-sided differentiable positive matrix path has an SLD
realizing its operational information, including at a singular state. -/
theorem exists_operational_sld (ρ : ℝ → Matrix n n ℂ) (D : Matrix n n ℂ) (θ : ℝ)
    (hD : ∀ i j, HasDerivAt (fun t => ρ t i j) (D i j) θ)
    (hρ : ∀ᶠ t in 𝓝 θ, (ρ t).PosSemidef) :
    ∃ L, FlaggedSLD.IsSLD (ρ θ) D L ∧
      operationalInfo ρ θ = FlaggedSLD.information (ρ θ) L := by
  obtain ⟨L, hL⟩ := SLDExistence.exists_isSLD ρ D θ hD hρ
  exact ⟨L, hL, operationalInfo_eq_sld ρ D L θ hD hρ.self_of_nhds hL⟩

end Operational


section Purification

variable {n e : Type*} [Fintype n] [Fintype e] [DecidableEq n]

/-- Squared Frobenius length of a rectangular purification tangent. -/
noncomputable def tangentLengthSq (Y : Matrix n e ℂ) : ℝ := (trace (Y * Yᴴ)).re

omit [DecidableEq n] in
private theorem tangentLengthSq_nonneg (Y : Matrix n e ℂ) : 0 ≤ tangentLengthSq Y :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose Y).trace_nonneg).1

omit [DecidableEq n] in
private theorem split_tangent_length (X Y : Matrix n e ℂ) (C : Matrix n n ℂ)
    (hC : C.IsHermitian) (hY : Y * Xᴴ + X * Yᴴ = 0) :
    tangentLengthSq (C * X + Y) = tangentLengthSq (C * X) + tangentLengthSq Y := by
  have hcross : trace ((C * X) * Yᴴ) + trace (Y * (C * X)ᴴ) = 0 := by
    calc
      _ = trace (C * (Y * Xᴴ + X * Yᴴ)) := by
        rw [conjTranspose_mul, hC.eq, Matrix.mul_add, trace_add,
          trace_mul_comm C (Y * Xᴴ)]
        simp only [Matrix.mul_assoc, add_comm]
      _ = 0 := by simp [hY]
  have hcrossRe := congrArg Complex.re hcross
  simp only [Complex.add_re, Complex.zero_re] at hcrossRe
  unfold tangentLengthSq
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, trace_add, Complex.add_re]
  linarith only [hcrossRe]

/-- Any purification tangent of the specified density tangent costs at least
one quarter of SLD information. The gap is the squared length of its
component with zero receiver tangent. This identity allows singular states
and distinct dimensions on the receiver and environment. -/
theorem purification_pythagoras (X V : Matrix n e ℂ) (L : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ) (V * Xᴴ + X * Vᴴ) L) :
    4 * tangentLengthSq V =
      FlaggedSLD.information (X * Xᴴ) L +
        4 * tangentLengthSq (V - (1 / 2 : ℂ) • (L * X)) := by
  let c : ℂ := 1 / 2
  let C := c • L
  let Y := V - C * X
  have hc : star c = c := by simp [c]
  have hC : C.IsHermitian := by
    change Cᴴ = C
    simp [C, hc, hL.1.eq]
  have hT : (C * X) * Xᴴ + X * (C * X)ᴴ = V * Xᴴ + X * Vᴴ := by
    calc
      _ = c • (L * (X * Xᴴ) + (X * Xᴴ) * L) := by
        rw [conjTranspose_mul, hC.eq]
        simp only [C, Matrix.smul_mul, Matrix.mul_smul,
          smul_add, Matrix.mul_assoc]
      _ = _ := by
        rw [hL.2, smul_smul]
        norm_num [c]
  have hY : Y * Xᴴ + X * Yᴴ = 0 := by
    simp only [Y, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
    rw [sub_add_sub_comm, hT, sub_self]
  have hV : V = C * X + Y := by simp [Y]
  have htrace : trace ((L * X) * (L * X)ᴴ) = trace ((X * Xᴴ) * L^2) := by
    calc
      _ = trace (L * ((X * Xᴴ) * L)) := by
        simp only [conjTranspose_mul, hL.1.eq, Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_comm L, Matrix.mul_assoc, pow_two]
  have hnormC : 4 * tangentLengthSq (C * X) = FlaggedSLD.information (X * Xᴴ) L := by
    unfold tangentLengthSq FlaggedSLD.information
    simp only [C, Matrix.smul_mul, conjTranspose_smul, hc, Matrix.mul_smul, trace_smul,
      htrace, smul_eq_mul, ← mul_assoc]
    norm_num [c, Complex.mul_re]
    ring
  calc
    4 * tangentLengthSq V = 4 * tangentLengthSq (C * X) + 4 * tangentLengthSq Y := by
      conv_lhs => rw [hV, split_tangent_length X Y C hC hY, mul_add]
    _ = _ := by rw [hnormC]; simp [Y, C, c, Matrix.smul_mul]

omit [DecidableEq n] [Fintype n] in
/-- Subtracting an anti-Hermitian environment gauge from the purification
velocity preserves the reduced-state tangent. -/
theorem gauge_preserves_tangent (X V : Matrix n e ℂ) (K : Matrix e e ℂ)
    (hK : Kᴴ = -K) :
    (V - X * K) * Xᴴ + X * (V - X * K)ᴴ = V * Xᴴ + X * Vᴴ := by
  simp only [conjTranspose_sub, conjTranspose_mul, hK, Matrix.neg_mul,
    Matrix.sub_mul, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_assoc]
  abel

/-- For every anti-Hermitian bath gauge the gauge risk bounds the receiver's
SLD information after multiplication by four. -/
theorem sld_le_four_gauge_risk (X V : Matrix n e ℂ) (L : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ) (V * Xᴴ + X * Vᴴ) L)
    (K : Matrix e e ℂ) (hK : Kᴴ = -K) :
    FlaggedSLD.information (X * Xᴴ) L ≤ 4 * tangentLengthSq (V - X * K) := by
  have h := purification_pythagoras X (V - X * K) L (by
    rw [gauge_preserves_tangent X V K hK]
    exact hL)
  linarith only [h, tangentLengthSq_nonneg (V - X * K - (1 / 2 : ℂ) • (L * X))]

/-- Constructive reduction of the minimization to finding one bath gauge
whose residual equals the receiver SLD tangent lift. -/
theorem gauge_risk_isLeast_of_attaining (X V : Matrix n e ℂ) (L : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ) (V * Xᴴ + X * Vᴴ) L)
    (K : Matrix e e ℂ) (hK : Kᴴ = -K)
    (hlift : V - X * K = (1 / 2 : ℂ) • (L * X)) :
    IsLeast (Set.range (fun A : { A : Matrix e e ℂ // Aᴴ = -A } =>
      tangentLengthSq (V - X * A.val))) (FlaggedSLD.information (X * Xᴴ) L / 4) := by
  constructor
  · refine ⟨⟨K, hK⟩, ?_⟩
    change tangentLengthSq (V - X * K) = _
    have h := purification_pythagoras X (V - X * K) L (by
      rw [gauge_preserves_tangent X V K hK]
      exact hL)
    have hzero : tangentLengthSq (0 : Matrix n e ℂ) = 0 := by simp [tangentLengthSq]
    rw [hlift, sub_self, hzero] at h
    rw [hlift]
    linarith only [h]
  · rintro _ ⟨A, rfl⟩
    have h := sld_le_four_gauge_risk X V L hL A.val A.property
    linarith only [h]


omit [DecidableEq n] in
private theorem tangentLengthSq_phase (X : Matrix n e ℂ) :
    tangentLengthSq (Complex.I • X) = tangentLengthSq X := by
  unfold tangentLengthSq
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    Complex.star_def, Complex.conj_I, smul_eq_mul]
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

omit [Fintype e] in
private theorem phaseGauge_antiHermitian (H : Matrix e e ℂ) (hH : H.IsHermitian) :
    (Complex.I • H)ᴴ = -(Complex.I • H) := by
  simp only [conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul]

/-- The factor-four lower bound stated in the real Hermitian gauge
convention of the phase-estimation problem. -/
theorem sld_le_four_hermitian_gauge_risk (X : Matrix n e ℂ) (G L : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ)
      ((Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ) L)
    (H : Matrix e e ℂ) (hH : H.IsHermitian) :
    FlaggedSLD.information (X * Xᴴ) L ≤ 4 * tangentLengthSq (G * X - X * H) := by
  have h := sld_le_four_gauge_risk X (Complex.I • (G * X)) L hL
    (Complex.I • H) (phaseGauge_antiHermitian H hH)
  rwa [Matrix.mul_smul, ← smul_sub, tangentLengthSq_phase] at h

/-- If a Hermitian environment operator realizes the SLD lift, the minimum
Hermitian gauge risk is attained and equals one quarter of SLD information.
The lift hypothesis expresses a distinct linear algebra obligation. -/
theorem hermitian_gauge_risk_isLeast_of_attaining (X : Matrix n e ℂ) (G L : Matrix n n ℂ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ)
      ((Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ) L)
    (H : Matrix e e ℂ) (hH : H.IsHermitian)
    (hlift : Complex.I • (G * X - X * H) = (1 / 2 : ℂ) • (L * X)) :
    IsLeast (Set.range (fun A : { A : Matrix e e ℂ // A.IsHermitian } =>
      tangentLengthSq (G * X - X * A.val))) (FlaggedSLD.information (X * Xᴴ) L / 4) := by
  constructor
  · have hLift' : Complex.I • (G * X) - X * (Complex.I • H) =
        (1 / 2 : ℂ) • (L * X) := by
      rwa [Matrix.mul_smul, ← smul_sub]
    have hEq : tangentLengthSq (Complex.I • (G * X) - X * (Complex.I • H)) =
        FlaggedSLD.information (X * Xᴴ) L / 4 := by
      have hpy := purification_pythagoras X (Complex.I • (G * X) - X * (Complex.I • H)) L (by
        rw [gauge_preserves_tangent X _ _ (phaseGauge_antiHermitian H hH)]
        exact hL)
      have hzero : tangentLengthSq (0 : Matrix n e ℂ) = 0 := by simp [tangentLengthSq]
      rw [← hLift', sub_self, hzero] at hpy
      linarith only [hpy]
    refine ⟨⟨H, hH⟩, ?_⟩
    change tangentLengthSq (G * X - X * H) = _
    rwa [Matrix.mul_smul, ← smul_sub, tangentLengthSq_phase] at hEq
  · rintro _ ⟨A, rfl⟩
    have h := sld_le_four_hermitian_gauge_risk X G L hL A.val A.property
    linarith only [h]


omit [DecidableEq n] in
/-- A Hermitian generator moving the purification on the receiver gives
the standard commutator tangent of the reduced density. -/
theorem phase_tangent_eq_commutator (X : Matrix n e ℂ) (G : Matrix n n ℂ)
    (hG : G.IsHermitian) :
    (Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ =
      Complex.I • (G * (X * Xᴴ) - (X * Xᴴ) * G) := by
  simp only [conjTranspose_smul, conjTranspose_mul, hG.eq, Complex.star_def,
    Complex.conj_I, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    neg_smul, Matrix.mul_neg, smul_add, smul_neg, sub_eq_add_neg]

/-- Conditional operational form of the complementary minimum. It is
parameterized by the actual rectangular purification, its phase generator,
and a minimizing bath gauge. -/
theorem operationalInfo_eq_four_inf_gauge_risk (ρ : ℝ → Matrix n n ℂ) (θ : ℝ)
    (X : Matrix n e ℂ) (G L : Matrix n n ℂ)
    (hfactor : ρ θ = X * Xᴴ)
    (hD : ∀ i j, HasDerivAt (fun t => ρ t i j)
      (((Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ) i j) θ)
    (hL : FlaggedSLD.IsSLD (X * Xᴴ)
      ((Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ) L)
    (H : Matrix e e ℂ) (hH : H.IsHermitian)
    (hlift : Complex.I • (G * X - X * H) = (1 / 2 : ℂ) • (L * X)) :
    operationalInfo ρ θ = 4 * sInf (Set.range (fun A : { A : Matrix e e ℂ // A.IsHermitian } =>
      tangentLengthSq (G * X - X * A.val))) := by
  have hPSD : (ρ θ).PosSemidef := hfactor ▸ posSemidef_self_mul_conjTranspose X
  have hSLD := operationalInfo_eq_sld ρ _ L θ hD hPSD (hfactor ▸ hL)
  rw [hfactor] at hSLD
  rw [hSLD, (hermitian_gauge_risk_isLeast_of_attaining X G L hL H hH hlift).csInf_eq]
  ring

end Purification

/-- The probability vectors at the operating point agree exactly in this
example, including a zero-probability outcome. Distinct tangents give
distinct Fisher information despite this agreement. -/
theorem same_probability_different_fisher :
    let p : Fin 3 → ℝ := ![1/2, 1/2, 0]
    let flat : Fin 3 → ℝ := ![0, 0, 0]
    let moving : Fin 3 → ℝ := ![1, -1, 0]
    finiteFisher p flat = 0 ∧ finiteFisher p moving = 4 := by
  norm_num [finiteFisher, Fin.sum_univ_succ]

end WarmComplementary

#print axioms WarmComplementary.scoreObjective_max
#print axioms WarmComplementary.moment_lower_bound
#print axioms WarmComplementary.tangent_zero_at_kernel
#print axioms WarmComplementary.operationalInfo_eq_sld
#print axioms WarmComplementary.exists_operational_sld
#print axioms WarmComplementary.same_probability_different_fisher

#print axioms WarmComplementary.purification_pythagoras
#print axioms WarmComplementary.gauge_preserves_tangent
#print axioms WarmComplementary.sld_le_four_gauge_risk
#print axioms WarmComplementary.gauge_risk_isLeast_of_attaining

#print axioms WarmComplementary.hermitian_gauge_risk_isLeast_of_attaining

#print axioms WarmComplementary.sld_le_four_hermitian_gauge_risk
#print axioms WarmComplementary.operationalInfo_eq_four_inf_gauge_risk
#print axioms WarmComplementary.phase_tangent_eq_commutator
