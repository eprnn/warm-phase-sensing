import ThermalGaugeReduction
import FixedPopulationGauge

/-!
# Attained thermal gauge minimum

The two jump coordinates follow the two real no-jump coordinates in the
thermal environment. The generator is the excited-state projector, and the
residual has the convention `VG - (I ⊗ H)V`.
-/

set_option autoImplicit false

namespace WarmThermalGaugeMinimum

noncomputable section

open scoped BigOperators Kronecker Matrix

open WarmThermalGaugeReduction (Gauge Amplitudes projection projection_apply phase columns
  thermalColumns beta cost thermal_projection)
open WarmFixedPopulationGauge (RealBlock Vec2 dot blockAction blockFeasible blockCost
  groundNoJump excitedNoJump thermalBlockGauge_isLeast)

/-- Embed the symmetric no-jump block and both jump scalars in the
four-dimensional complex environment. -/
def lift (D : RealBlock) (up down : ℝ) : Gauge :=
  !![(D 0 0 : ℂ), (D 0 1 : ℂ), 0, 0;
     (D 1 0 : ℂ), (D 1 1 : ℂ), 0, 0;
     0, 0, (up : ℂ), 0;
     0, 0, 0, (down : ℂ)]

private theorem lift_hermitian (D : RealBlock) (up down : ℝ)
    (hD : D 0 1 = D 1 0) : (lift D up down).IsHermitian := by
  apply Matrix.ext
  intro i j
  change star (lift D up down j i) = lift D up down i j
  fin_cases i <;> fin_cases j <;> simp [lift, hD]

private def realBlock (H : Gauge) : RealBlock :=
  !![(H 0 0).re, (H 0 1).re; (H 1 0).re, (H 1 1).re]

private theorem realBlock_symmetric (H : Gauge) (hH : H.IsHermitian) :
    realBlock H 0 1 = realBlock H 1 0 := by
  have he := congrFun (congrFun hH 0) 1
  change star (H 1 0) = H 0 1 at he
  simpa [realBlock] using (congrArg Complex.re he).symm

private theorem projection_eq_lift (H : Gauge) :
    projection H = lift (realBlock H) (H 2 2).re (H 3 3).re := by
  rw [projection_apply]
  rfl

/-- Entrywise residual for the block gauge, with the ground column carrying
the minus signs from the generator convention. -/
private def blockResidual (v w : Vec2) (r s : ℝ) (D : RealBlock) (up down : ℝ) :
    Fin 2 → Fin 2 → Fin 4 → ℂ :=
  let a := blockAction D v
  let b := w - blockAction D w
  ![![![-(a 0 : ℂ), -(a 1 : ℂ), 0, 0], ![0, 0, -(r * up : ℝ), 0]],
    ![![0, 0, 0, ((1 - down) * s : ℝ)], ![(b 0 : ℂ), (b 1 : ℂ), 0, 0]]]

private theorem residual_lift (v w : Vec2) (r s : ℝ) (D : RealBlock) (up down : ℝ) :
    WarmThermalGaugeReduction.residual (columns v w r s) (lift D up down) =
      blockResidual v w r s D up down := by
  funext x y i
  fin_cases x <;> fin_cases y <;> fin_cases i <;>
    simp [WarmThermalGaugeReduction.residual, phase, columns, lift, blockResidual,
      blockAction, Fin.sum_univ_succ] <;> ring

private def blockBeta (v w : Vec2) (r s : ℝ) (D : RealBlock) (up down : ℝ) :
    Fin 2 → Fin 2 → ℂ :=
  ![![Complex.ofReal (-(dot v (blockAction D v) + r ^ 2 * up)), 0],
    ![0, Complex.ofReal (dot w (w - blockAction D w) + s ^ 2 * (1 - down))]]

private theorem beta_lift (v w : Vec2) (r s : ℝ) (D : RealBlock) (up down : ℝ) :
    beta (columns v w r s) (lift D up down) = blockBeta v w r s D up down := by
  unfold beta
  rw [residual_lift]
  funext x z
  fin_cases x <;> fin_cases z <;>
    simp [columns, blockResidual, blockBeta, dot, Fin.sum_univ_succ] <;>
    ring

private theorem beta_lift_iff (v w : Vec2) (r s : ℝ) (D : RealBlock) (up down : ℝ) :
    (∀ x z, beta (columns v w r s) (lift D up down) x z = 0) ↔
      blockFeasible (r ^ 2) (s ^ 2) v w D up down := by
  rw [beta_lift]
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 1
    change Complex.ofReal (-(dot v (blockAction D v) + r ^ 2 * up)) = 0 at h0
    change Complex.ofReal (dot w (w - blockAction D w) + s ^ 2 * (1 - down)) = 0 at h1
    exact ⟨neg_eq_zero.mp (Complex.ofReal_eq_zero.mp h0), Complex.ofReal_eq_zero.mp h1⟩
  · rintro ⟨h0, h1⟩ x z
    fin_cases x <;> fin_cases z <;>
      simp only [blockBeta, h0, h1, neg_zero, Complex.ofReal_zero] <;> rfl

private theorem cost_lift (v w : Vec2) (r s h : ℝ) (D : RealBlock) (up down : ℝ) :
    cost (columns v w r s) h (lift D up down) =
      blockCost h (r ^ 2) (s ^ 2) v w D up down := by
  unfold cost
  rw [residual_lift]
  simp [blockResidual, blockCost, dot, Fin.sum_univ_succ, Complex.normSq_apply]
  ring

private theorem thermal_beta_lift {p ν : ℝ} (hu : 0 ≤ p * ν) (hd : 0 ≤ p * (1 - ν))
    (D : RealBlock) (up down : ℝ) :
    (∀ x z, beta (thermalColumns p ν) (lift D up down) x z = 0) ↔
      blockFeasible (p * ν) (p * (1 - ν))
        (groundNoJump p ν) (excitedNoJump p ν) D up down := by
  simpa only [thermalColumns, Real.sq_sqrt hu, Real.sq_sqrt hd] using
    beta_lift_iff (groundNoJump p ν) (excitedNoJump p ν)
      (Real.sqrt (p * ν)) (Real.sqrt (p * (1 - ν))) D up down

private theorem thermal_cost_lift {p ν : ℝ} (hu : 0 ≤ p * ν) (hd : 0 ≤ p * (1 - ν))
    (h : ℝ) (D : RealBlock) (up down : ℝ) :
    cost (thermalColumns p ν) h (lift D up down) =
      blockCost h (p * ν) (p * (1 - ν))
        (groundNoJump p ν) (excitedNoJump p ν) D up down := by
  simpa only [thermalColumns, Real.sq_sqrt hu, Real.sq_sqrt hd] using
    cost_lift (groundNoJump p ν) (excitedNoJump p ν)
      (Real.sqrt (p * ν)) (Real.sqrt (p * (1 - ν))) h D up down

/-- The weighted squared residual has an attained minimum over every
Hermitian complex gauge with zero full operator constraint. -/
theorem thermalGauge_isLeast {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsLeast {q : ℝ | ∃ H : Gauge,
      H.IsHermitian ∧ (∀ x z, beta (thermalColumns p ν) H x z = 0) ∧
      q = cost (thermalColumns p ν) h H}
      ((1 - p) / (p * ν / h + p * (1 - ν) / (1 - h))) := by
  have hu := mul_nonneg hp₀.le hν₀.le
  have hd := mul_nonneg hp₀.le (sub_nonneg.mpr hν₁.le)
  obtain ⟨hattain, hlower⟩ := thermalBlockGauge_isLeast hp₀ hp₁ hν₀ hν₁ hh₀ hh₁
  constructor
  · obtain ⟨D, up, down, hD, hβ, he⟩ := hattain
    exact ⟨lift D up down, lift_hermitian D up down hD,
      (thermal_beta_lift hu hd D up down).mpr hβ,
      he.trans (thermal_cost_lift hu hd h D up down).symm⟩
  · rintro q ⟨H, hH, hβ, rfl⟩
    obtain ⟨_, hβp, hp⟩ := thermal_projection p ν H hH hβ hh₀.le hh₁.le
    rw [projection_eq_lift H] at hβp hp
    apply le_trans _ hp
    rw [thermal_cost_lift hu hd]
    apply hlower
    exact ⟨realBlock H, (H 2 2).re, (H 3 3).re, realBlock_symmetric H hH,
      (thermal_beta_lift hu hd _ _ _).mp hβp, rfl⟩

/-! ## Operator expressions in the receiver–environment basis -/

/-- The matrix of the Stinespring map with row order (receiver, environment). -/
def stinespring (V : Amplitudes) : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ :=
  fun i x => (V x i.1 i.2 : ℂ)

/-- The input phase generator is the excited-state projector. -/
def generator : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![0, 1]

/-- The diagonal input coefficient matrix with ground population `h`. -/
def inputRoot (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun x => ((![Real.sqrt h, Real.sqrt (1 - h)] : Fin 2 → ℝ) x : ℂ))

/-- The residual `VG - (I ⊗ H)V` with its system and environment indices. -/
def operatorResidual (V : Amplitudes) (H : Gauge) : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ :=
  stinespring V * generator -
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H) * stinespring V

def operatorBeta (V : Amplitudes) (H : Gauge) : Matrix (Fin 2) (Fin 2) ℂ :=
  (stinespring V)ᴴ * operatorResidual V H

/-- The real trace of `C†αC`, with `α = R†R`. -/
def operatorCost (V : Amplitudes) (h : ℝ) (H : Gauge) : ℝ :=
  (Matrix.trace ((inputRoot h)ᴴ * ((operatorResidual V H)ᴴ * operatorResidual V H) *
    inputRoot h)).re

private theorem operatorResidual_apply (V : Amplitudes) (H : Gauge) (x y : Fin 2)
    (i : Fin 4) : operatorResidual V H (y, i) x = WarmThermalGaugeReduction.residual V H x y i := by
  have henv :
      (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H) * stinespring V) (y, i) x =
        ∑ j : Fin 4, H i j * (V x y j : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kronecker_apply, Matrix.one_apply, stinespring]
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel]
    simp
  rw [operatorResidual, Matrix.sub_apply, henv, generator, Matrix.mul_diagonal]
  fin_cases x <;> simp [stinespring, WarmThermalGaugeReduction.residual, phase]

private theorem operatorBeta_apply (V : Amplitudes) (H : Gauge) (x z : Fin 2) :
    operatorBeta V H x z = beta V H x z := by
  simp [operatorBeta, beta, Matrix.mul_apply, Fintype.sum_prod_type, stinespring,
    operatorResidual_apply]

theorem operatorBeta_zero_iff (V : Amplitudes) (H : Gauge) :
    operatorBeta V H = 0 ↔ ∀ x z, beta V H x z = 0 := by
  constructor
  · intro h x z
    rw [← operatorBeta_apply, h, Matrix.zero_apply]
  · intro h
    apply Matrix.ext
    intro x z
    rw [operatorBeta_apply, h, Matrix.zero_apply]

private theorem trace_conjTranspose_mul_self_re (A : Matrix (Fin 2 × Fin 4) (Fin 2) ℂ) :
    (Matrix.trace (Aᴴ * A)).re = ∑ x : Fin 2, ∑ y : Fin 2,
      ∑ i : Fin 4, Complex.normSq (A (y, i) x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.re_sum,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

/-- The coordinate cost is precisely the trace objective in the original
operator problem, with each column weighted by its population. -/
theorem operatorCost_eq (V : Amplitudes) (H : Gauge) {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1) :
    operatorCost V h H = cost V h H := by
  have hgram : (inputRoot h)ᴴ * ((operatorResidual V H)ᴴ * operatorResidual V H) * inputRoot h =
      (operatorResidual V H * inputRoot h)ᴴ * (operatorResidual V H * inputRoot h) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  unfold operatorCost
  rw [hgram, trace_conjTranspose_mul_self_re, Fin.sum_univ_two]
  simp only [inputRoot, Matrix.mul_diagonal, operatorResidual_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two,
    Real.sq_sqrt hh₀, Real.sq_sqrt (sub_nonneg.mpr hh₁), ← Finset.sum_mul]
  unfold cost
  ring

/-- The operator-level optimum is attained by a Hermitian four-Kraus gauge.
Every Hermitian gauge with `V† R = 0` has cost at least this value. -/
theorem thermalOperatorGauge_isLeast {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsLeast {q : ℝ | ∃ H : Gauge,
      H.IsHermitian ∧ operatorBeta (thermalColumns p ν) H = 0 ∧
      q = operatorCost (thermalColumns p ν) h H}
      ((1 - p) / (p * ν / h + p * (1 - ν) / (1 - h))) := by
  simpa only [operatorBeta_zero_iff, operatorCost_eq _ _ hh₀.le hh₁.le] using
    thermalGauge_isLeast hp₀ hp₁ hν₀ hν₁ hh₀ hh₁

/-- The factor-four convention for the optimized channel-extension bound. -/
theorem thermalFisherGauge_isLeast {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsLeast {q : ℝ | ∃ H : Gauge,
      H.IsHermitian ∧ operatorBeta (thermalColumns p ν) H = 0 ∧
      q = 4 * operatorCost (thermalColumns p ν) h H}
      (4 * (1 - p) * h * (1 - h) / (p * ((1 - ν) * h + ν * (1 - h)))) := by
  have hh : 0 < 1 - h := sub_pos.mpr hh₁
  have hscale : 4 * ((1 - p) / (p * ν / h + p * (1 - ν) / (1 - h))) =
      4 * (1 - p) * h * (1 - h) / (p * ((1 - ν) * h + ν * (1 - h))) := by
    have hden := add_pos (div_pos (mul_pos hp₀ hν₀) hh₀)
      (div_pos (mul_pos hp₀ (sub_pos.mpr hν₁)) hh)
    have hpop := add_pos (mul_pos (sub_pos.mpr hν₁) hh₀) (mul_pos hν₀ hh)
    field_simp [hh₀.ne', hh.ne', hden.ne', hp₀.ne', hpop.ne']
    ring
  rw [← hscale]
  obtain ⟨hattain, hlower⟩ := thermalOperatorGauge_isLeast hp₀ hp₁ hν₀ hν₁ hh₀ hh₁
  constructor
  · obtain ⟨H, hH, hβ, he⟩ := hattain
    exact ⟨H, hH, hβ, congrArg (fun q : ℝ => 4 * q) he⟩
  · rintro q ⟨H, hH, hβ, rfl⟩
    exact mul_le_mul_of_nonneg_left (hlower ⟨H, hH, hβ, rfl⟩) (by norm_num)

end

end WarmThermalGaugeMinimum

#print axioms WarmThermalGaugeMinimum.thermalGauge_isLeast
#print axioms WarmThermalGaugeMinimum.operatorBeta_zero_iff
#print axioms WarmThermalGaugeMinimum.operatorCost_eq
#print axioms WarmThermalGaugeMinimum.thermalOperatorGauge_isLeast
#print axioms WarmThermalGaugeMinimum.thermalFisherGauge_isLeast
