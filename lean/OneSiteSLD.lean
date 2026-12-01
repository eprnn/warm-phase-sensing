import Mathlib

/-!
Explicit symmetric logarithmic derivative for the complementary GAD
one-site population family. The tangent estimates excitation probability,
so it is the excited-word state minus the ground-word state. The proof
uses the actual real Kraus amplitudes embedded in complex matrices.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Matrix
open scoped Matrix BigOperators

namespace WarmOneSite

noncomputable def v0 (p ν : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (1 - ν), Real.sqrt (ν * (1 - p))]

noncomputable def v1 (p ν : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt ((1 - ν) * (1 - p)), Real.sqrt ν]

noncomputable def ketProjector (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (v i : ℂ) * star (v j : ℂ)

noncomputable def noJumpState (p ν h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (h : ℂ) • ketProjector (v0 p ν) + ((1 - h : ℝ) : ℂ) • ketProjector (v1 p ν)

noncomputable def noJumpTangent (p ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ketProjector (v1 p ν) - ketProjector (v0 p ν)

noncomputable def crossAmplitude (p ν : ℝ) : ℝ :=
  Real.sqrt (1 - ν) * Real.sqrt ν * Real.sqrt (1 - p)

def a (p ν h : ℝ) : ℝ := (1 - ν) * (1 - p * (1 - h))
def b (p ν h : ℝ) : ℝ := ν * (1 - p * h)
def f (p ν : ℝ) : ℝ := -p * (1 - ν)
def g (p ν : ℝ) : ℝ := p * ν
def z (p ν h : ℝ) : ℝ := a p ν h + b p ν h
def denominator (p ν h : ℝ) : ℝ := z p ν h * h * (1 - h)

def n00 (p ν h : ℝ) : ℝ :=
  -p * h * (1 - h) + ν * (1 - p * h) * (h - (1 - h))

def n11 (p ν h : ℝ) : ℝ :=
  p * h * (1 - h) + (1 - ν) * (1 - p * (1 - h)) * (h - (1 - h))

def n01 (c h : ℝ) : ℝ := -c * (h - (1 - h))

noncomputable def noJumpSLD (p ν h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((n00 p ν h / denominator p ν h : ℝ) : ℂ),
      ((n01 (crossAmplitude p ν) h / denominator p ν h : ℝ) : ℂ);
      ((n01 (crossAmplitude p ν) h / denominator p ν h : ℝ) : ℂ),
      ((n11 p ν h / denominator p ν h : ℝ) : ℂ)]

private theorem cross_sq {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    crossAmplitude p ν * crossAmplitude p ν = ν * (1 - ν) * (1 - p) := by
  unfold crossAmplitude
  calc
    _ = (Real.sqrt ν * Real.sqrt ν) * (Real.sqrt (1 - ν) * Real.sqrt (1 - ν)) *
        (Real.sqrt (1 - p) * Real.sqrt (1 - p)) := by ring
    _ = _ := by
      rw [Real.mul_self_sqrt hν₀.le, Real.mul_self_sqrt (sub_nonneg.mpr hν₁.le),
        Real.mul_self_sqrt (sub_nonneg.mpr hp.le)]

private theorem projectors {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    ketProjector (v0 p ν) =
      !![((1 - ν : ℝ) : ℂ), (crossAmplitude p ν : ℂ);
      (crossAmplitude p ν : ℂ), ((ν * (1 - p) : ℝ) : ℂ)] ∧
    ketProjector (v1 p ν) =
      !![(((1 - ν) * (1 - p) : ℝ) : ℂ), (crossAmplitude p ν : ℂ);
      (crossAmplitude p ν : ℂ), (ν : ℂ)] := by
  have hp' := sub_nonneg.mpr hp.le
  have hν' := sub_nonneg.mpr hν₁.le
  have h00 := Real.mul_self_sqrt hν'
  have h11 := Real.mul_self_sqrt hν₀.le
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ketProjector, v0, v1, crossAmplitude, ← Complex.ofReal_mul,
      h00, h11, Real.sqrt_mul hν₀.le, Real.sqrt_mul hν'] <;> ring_nf
  all_goals
    rw [Real.sq_sqrt hp']
    first
    | rw [Real.sq_sqrt hν₀.le]
      ring
    | rw [Real.sq_sqrt hν']
      ring

/-- The off-diagonal entries are identical in the two pure components. -/
theorem noJumpState_eq {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1) (h : ℝ) :
    noJumpState p ν h =
      !![(a p ν h : ℂ), (crossAmplitude p ν : ℂ);
         (crossAmplitude p ν : ℂ), (b p ν h : ℂ)] := by
  obtain ⟨hv0, hv1⟩ := projectors hp hν₀ hν₁
  rw [noJumpState, hv0, hv1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_eq_mul, a, b] <;> ring

theorem noJumpTangent_eq {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    noJumpTangent p ν = !![(f p ν : ℂ), 0; 0, (g p ν : ℂ)] := by
  obtain ⟨hv0, hv1⟩ := projectors hp hν₀ hν₁
  rw [noJumpTangent, hv0, hv1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [f, g] <;> ring

/-- The no-jump determinant factors into damping, bath, and input
population factors. -/
theorem noJump_determinant {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν)
    (hν₁ : ν < 1) (h : ℝ) :
    (det (noJumpState p ν h)).re = p ^ 2 * ν * (1 - ν) * h * (1 - h) := by
  rw [noJumpState_eq hp hν₀ hν₁, det_fin_two]
  change ((a p ν h : ℂ) * (b p ν h : ℂ) -
    (crossAmplitude p ν : ℂ) * (crossAmplitude p ν : ℂ)).re = _
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
    cross_sq hp hν₀ hν₁, a, b]
  ring

private theorem z_positive {p ν h : ℝ} (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    0 < z p ν h := by
  have ha : 0 < 1 - p * (1 - h) := by
    nlinarith [mul_pos (sub_pos.mpr hp₁) (sub_pos.mpr hh₁)]
  have hb : 0 < 1 - p * h := by
    nlinarith [mul_pos (sub_pos.mpr hp₁) hh₀]
  exact add_pos (mul_pos (sub_pos.mpr hν₁) ha) (mul_pos hν₀ hb)

private theorem numerator_equations (p ν h c : ℝ)
    (hc : c * c = ν * (1 - ν) * (1 - p)) :
    a p ν h * n00 p ν h + c * n01 c h = f p ν * denominator p ν h ∧
    b p ν h * n11 p ν h + c * n01 c h = g p ν * denominator p ν h ∧
    z p ν h * n01 c h + c * (n00 p ν h + n11 p ν h) = 0 := by
  simp only [a, b, n00, n01, n11, f, g, denominator, z]
  constructor
  · linear_combination -(h - (1 - h)) * hc
  constructor
  · linear_combination -(h - (1 - h)) * hc
  · ring

private theorem normalized_equations {p ν h : ℝ} (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    let c := crossAmplitude p ν
    let r := denominator p ν h
    a p ν h * (n00 p ν h / r) + c * (n01 c h / r) = f p ν ∧
    b p ν h * (n11 p ν h / r) + c * (n01 c h / r) = g p ν ∧
    z p ν h * (n01 c h / r) + c * (n00 p ν h / r + n11 p ν h / r) = 0 := by
  have hr : denominator p ν h ≠ 0 :=
    (mul_pos (mul_pos (z_positive hp₁ hν₀ hν₁ hh₀ hh₁) hh₀) (sub_pos.mpr hh₁)).ne'
  obtain ⟨h0, h1, h01⟩ := numerator_equations p ν h _ (cross_sq hp₁ hν₀ hν₁)
  dsimp only
  constructor
  · field_simp [hr]
    simpa [mul_comm] using h0
  constructor
  · field_simp [hr]
    simpa [mul_comm] using h1
  · field_simp [hr]
    simpa using h01

/-- The displayed complex Hermitian matrix is an SLD for the unnormalized
no-jump block. The domain includes every physical parameter in the warm
calculation. -/
theorem noJumpSLD_spec {p ν h : ℝ} (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    (noJumpSLD p ν h).IsHermitian ∧
      noJumpSLD p ν h * noJumpState p ν h + noJumpState p ν h * noJumpSLD p ν h =
        (2 : ℂ) • noJumpTangent p ν := by
  constructor
  · change (noJumpSLD p ν h)ᴴ = noJumpSLD p ν h
    ext i j
    fin_cases i <;> fin_cases j <;> simp [noJumpSLD]
  rw [noJumpState_eq hp₁ hν₀ hν₁, noJumpTangent_eq hp₁ hν₀ hν₁]
  obtain ⟨h0, h1, h01⟩ := normalized_equations hp₁ hν₀ hν₁ hh₀ hh₁
  simp only [z] at h01
  have h0c := congrArg Complex.ofReal h0
  have h1c := congrArg Complex.ofReal h1
  have h01c := congrArg Complex.ofReal h01
  push_cast at h0c h1c h01c
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [noJumpSLD, smul_eq_mul]
  · linear_combination 2 * h0c
  · linear_combination h01c
  · linear_combination h01c
  · linear_combination 2 * h1c

private theorem trace_tangent_eq_trace_square {n : Type*} [Fintype n] [DecidableEq n]
    (ρ D L : Matrix n n ℂ) (hL : L * ρ + ρ * L = (2 : ℂ) • D) :
    trace (ρ * L ^ 2) = trace (D * L) := by
  have heq := congrArg (fun M => trace (M * L)) hL
  change trace ((L * ρ + ρ * L) * L) = trace (((2 : ℂ) • D) * L) at heq
  rw [Matrix.add_mul, trace_add, trace_mul_cycle L ρ L, trace_mul_comm (L * L) ρ,
    Matrix.mul_assoc ρ L L, ← pow_two, ← two_mul, Matrix.smul_mul, trace_smul,
    smul_eq_mul] at heq
  exact mul_left_cancel₀ two_ne_zero heq

private theorem noJump_trace_numerator (p ν h : ℝ) :
    f p ν * n00 p ν h + g p ν * n11 p ν h =
      (1 - p * ν) * z p ν h * (1 - h) +
      (1 - p * (1 - ν)) * z p ν h * h - (1 - p) := by
  simp only [f, g, n00, n11, z, a, b]
  ring

/-- The no-jump block retains its trace-square contribution, including
the classical information in the weight of the no-jump flag. -/
theorem noJump_information {p ν h : ℝ} (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    (trace (noJumpState p ν h * noJumpSLD p ν h ^ 2)).re =
      (1 - p * ν) / h + (1 - p * (1 - ν)) / (1 - h) -
        (1 - p) / denominator p ν h := by
  rw [trace_tangent_eq_trace_square _ _ _ (noJumpSLD_spec hp₁ hν₀ hν₁ hh₀ hh₁).2,
    noJumpTangent_eq hp₁ hν₀ hν₁]
  have hz := (z_positive hp₁ hν₀ hν₁ hh₀ hh₁).ne'
  have hx := (sub_pos.mpr hh₁).ne'
  simp [noJumpSLD, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Complex.mul_re]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, noJump_trace_numerator]
  unfold denominator
  field_simp [hz, hh₀.ne', hx]


/-- Last two coordinates are the orthogonal up and down jump flags. -/
noncomputable def jumpState (p ν h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![ ((h * (p * ν) : ℝ) : ℂ), (((1 - h) * (p * (1 - ν)) : ℝ) : ℂ)]

noncomputable def jumpTangent (p ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![ ((-(p * ν) : ℝ) : ℂ), ((p * (1 - ν) : ℝ) : ℂ)]

noncomputable def jumpSLD (h : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![ ((-1 / h : ℝ) : ℂ), ((1 / (1 - h) : ℝ) : ℂ)]

noncomputable def bathState (p ν h : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (noJumpState p ν h) 0 0 (jumpState p ν h)

noncomputable def bathTangent (p ν : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (noJumpTangent p ν) 0 0 (jumpTangent p ν)

noncomputable def bathSLD (p ν h : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fromBlocks (noJumpSLD p ν h) 0 0 (jumpSLD h)

private theorem jumpSLD_hermitian (h : ℝ) : (jumpSLD h).IsHermitian := by
  change (jumpSLD h)ᴴ = jumpSLD h
  rw [jumpSLD, diagonal_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem jumpSLD_equation {h : ℝ} (p ν : ℝ) (hh₀ : 0 < h) (hh₁ : h < 1) :
    jumpSLD h * jumpState p ν h + jumpState p ν h * jumpSLD h =
      (2 : ℂ) • jumpTangent p ν := by
  have hx : 1 - h ≠ 0 := (sub_pos.mpr hh₁).ne'
  have hu : (-1 / h) * (h * (p * ν)) + (h * (p * ν)) * (-1 / h) =
      2 * (-(p * ν)) := by
    field_simp
    ring
  have hd : (1 / (1 - h)) * ((1 - h) * (p * (1 - ν))) +
      ((1 - h) * (p * (1 - ν))) * (1 / (1 - h)) = 2 * (p * (1 - ν)) := by
    field_simp
    ring
  have huc := congrArg Complex.ofReal hu
  have hdc := congrArg Complex.ofReal hd
  push_cast at huc hdc
  simp only [jumpSLD, jumpState, jumpTangent, diagonal_mul_diagonal,
    diagonal_add, ← diagonal_smul]
  congr 1
  funext i
  fin_cases i
  · simpa [smul_eq_mul] using huc
  · simpa [smul_eq_mul] using hdc

/-- Hermitian SLD equation on all four complementary coordinates. -/
theorem bathSLD_spec {p ν h : ℝ} (hp₁ : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hh₀ : 0 < h) (hh₁ : h < 1) :
    (bathSLD p ν h).IsHermitian ∧
      bathSLD p ν h * bathState p ν h + bathState p ν h * bathSLD p ν h =
        (2 : ℂ) • bathTangent p ν := by
  obtain ⟨hHerm, hEq⟩ := noJumpSLD_spec hp₁ hν₀ hν₁ hh₀ hh₁
  constructor
  · change (bathSLD p ν h)ᴴ = bathSLD p ν h
    simp [bathSLD, fromBlocks_conjTranspose, hHerm.eq, (jumpSLD_hermitian h).eq]
  · simp only [bathSLD, bathState, bathTangent, fromBlocks_multiply, zero_mul,
      mul_zero, add_zero, zero_add, fromBlocks_add, fromBlocks_smul, smul_zero, hEq,
      jumpSLD_equation p ν hh₀ hh₁]

private theorem jump_information {h : ℝ} (p ν : ℝ) :
    (trace (jumpTangent p ν * jumpSLD h)).re = p * ν / h + p * (1 - ν) / (1 - h) := by
  simp only [jumpTangent, jumpSLD, diagonal_mul_diagonal, trace_diagonal,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  ring

private theorem trace_two_blocks (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    trace (fromBlocks A 0 0 B) = trace A + trace B := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- The physical no-jump and jump flags exhaust the trace. -/
theorem bathState_trace_one {p ν : ℝ} (hp : p < 1) (hν₀ : 0 < ν)
    (hν₁ : ν < 1) (h : ℝ) :
    trace (bathState p ν h) = 1 := by
  rw [bathState, trace_two_blocks, noJumpState_eq hp hν₀ hν₁]
  simp [jumpState, Matrix.trace, Matrix.diag, Fin.sum_univ_two, a, b]
  ring

/-- Exact one-copy SLD information for the complementary GAD mixture. -/
theorem bath_information {p ν h : ℝ} (hp₁ : p < 1) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hh₀ : 0 < h) (hh₁ : h < 1) :
    (trace (bathState p ν h * bathSLD p ν h ^ 2)).re =
      (1 - (1 - p) / z p ν h) / (h * (1 - h)) := by
  have htrace := (bathSLD_spec hp₁ hν₀ hν₁ hh₀ hh₁).2
  rw [trace_tangent_eq_trace_square _ _ _ htrace]
  simp only [bathTangent, bathSLD, fromBlocks_multiply, zero_mul, mul_zero,
    add_zero, zero_add, trace_two_blocks, Complex.add_re]
  rw [← trace_tangent_eq_trace_square _ _ _ (noJumpSLD_spec hp₁ hν₀ hν₁ hh₀ hh₁).2,
    noJump_information hp₁ hν₀ hν₁ hh₀ hh₁, jump_information p ν]
  unfold denominator
  have hz := (z_positive hp₁ hν₀ hν₁ hh₀ hh₁).ne'
  have hx : 1 - h ≠ 0 := (sub_pos.mpr hh₁).ne'
  field_simp [hz, hh₀.ne', hx]
  ring

/-- The variance subtraction in the Bayesian transfer recovers the
population-dependent complementary risk with the excitation tangent. -/
theorem information_reciprocal_sub_population {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    1 / (trace (bathState p ν h * bathSLD p ν h ^ 2)).re - h * (1 - h) =
      (1 - p) / (p * ν / h + p * (1 - ν) / (1 - h)) := by
  rw [bath_information hp₁ hν₀ hν₁ hh₀ hh₁]
  have hz := (z_positive hp₁ hν₀ hν₁ hh₀ hh₁).ne'
  have hx : 0 < 1 - h := sub_pos.mpr hh₁
  have hm : z p ν h - (1 - p) = (p * ν) * (1 - h) + (p * (1 - ν)) * h := by
    simp only [z, a, b]
    ring
  have hmpos : 0 < z p ν h - (1 - p) := by
    rw [hm]
    exact add_pos (mul_pos (mul_pos hp₀ hν₀) hx) (mul_pos (mul_pos hp₀ (sub_pos.mpr hν₁)) hh₀)
  have hden : 0 < p * ν / h + p * (1 - ν) / (1 - h) :=
    add_pos (div_pos (mul_pos hp₀ hν₀) hh₀) (div_pos (mul_pos hp₀ (sub_pos.mpr hν₁)) hx)
  have hadd : p * ν / h + p * (1 - ν) / (1 - h) = (z p ν h - (1 - p)) / (h * (1 - h)) := by
    rw [hm]
    field_simp
  have hdiv : 1 - (1 - p) / z p ν h = (z p ν h - (1 - p)) / z p ν h := by
    field_simp
  rw [hadd, hdiv]
  field_simp [hmpos.ne', hz, hh₀.ne', hx.ne']
  ring


/-- The path parameter \(t=1-h\) is the excitation probability. This
affine identity fixes the sign convention of the actual bath tangent. -/
theorem bathState_excitation_affine (p ν t : ℝ) :
    bathState p ν (1 - t) = bathState p ν 1 + (t : ℂ) • bathTangent p ν := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simp [bathState, bathTangent, noJumpState, noJumpTangent, smul_eq_mul]
    ring
  · simp [bathState, bathTangent]
  · simp [bathState, bathTangent]
  · fin_cases i <;> fin_cases j <;> simp [bathState, bathTangent, jumpState, jumpTangent]
    all_goals ring

/-- Entrywise ordinary derivative along the one-site physical bath path. -/
theorem bathState_hasDerivAt (p ν t : ℝ) (i j : Fin 2 ⊕ Fin 2) :
    HasDerivAt (fun s : ℝ => bathState p ν (1 - s) i j) (bathTangent p ν i j) t := by
  have hc : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have heq : (fun s : ℝ => bathState p ν (1 - s) i j) =
      fun s : ℝ => bathState p ν 1 i j + (s : ℂ) * bathTangent p ν i j := by
    funext s
    rw [bathState_excitation_affine]
    rfl
  rw [heq]
  simpa using (hc.mul_const (bathTangent p ν i j)).const_add (bathState p ν 1 i j)

noncomputable def maximizingGround (ν : ℝ) : ℝ :=
  Real.sqrt ν / (Real.sqrt ν + Real.sqrt (1 - ν))

/-- The nonnegative square controlling the population optimization. -/
theorem population_gap {ν h : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hh₀ : 0 < h) (hh₁ : h < 1) :
    ν / h + (1 - ν) / (1 - h) - (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2 =
      (Real.sqrt ν * (1 - h) - Real.sqrt (1 - ν) * h) ^ 2 / (h * (1 - h)) := by
  have hsq :
      (Real.sqrt ν * (1 - h) - Real.sqrt (1 - ν) * h) ^ 2 =
        (Real.sqrt ν)^2 * (1 - h) + (Real.sqrt (1 - ν))^2 * h -
          h * (1 - h) * (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2 := by ring
  rw [Real.sq_sqrt hν₀.le, Real.sq_sqrt (sub_pos.mpr hν₁).le] at hsq
  rw [hsq]
  field_simp [hh₀.ne', (sub_pos.mpr hh₁).ne']

theorem maximizingGround_interior {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    0 < maximizingGround ν ∧ maximizingGround ν < 1 := by
  have ha := Real.sqrt_pos.2 hν₀
  have hb := Real.sqrt_pos.2 (sub_pos.mpr hν₁)
  unfold maximizingGround
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).2 (lt_add_of_pos_right _ hb)⟩

/-- The population denominator has the unique interior minimizer stated in
the channel-extension converse. -/
theorem population_minimum {ν h : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hh₀ : 0 < h) (hh₁ : h < 1) :
    (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2 ≤ ν / h + (1 - ν) / (1 - h) ∧
    (ν / h + (1 - ν) / (1 - h) =
      (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2 ↔ h = maximizingGround ν) := by
  have hgap := population_gap hν₀ hν₁ hh₀ hh₁
  have hpos := mul_pos hh₀ (sub_pos.mpr hh₁)
  have hsum := add_pos (Real.sqrt_pos.2 hν₀) (Real.sqrt_pos.2 (sub_pos.mpr hν₁))
  constructor
  · linarith only [hgap, div_nonneg
      (sq_nonneg (Real.sqrt ν * (1 - h) - Real.sqrt (1 - ν) * h)) hpos.le]
  constructor
  · intro heq
    rw [heq, sub_self] at hgap
    have hz := (div_eq_zero_iff.mp hgap.symm).resolve_right hpos.ne'
    have hlinear : Real.sqrt ν * (1 - h) - Real.sqrt (1 - ν) * h = 0 :=
      pow_eq_zero hz
    unfold maximizingGround
    apply (eq_div_iff hsum.ne').2
    linarith only [hlinear]
  · intro heq
    have hmul := (eq_div_iff hsum.ne').1 heq
    have hlinear : Real.sqrt ν * (1 - h) - Real.sqrt (1 - ν) * h = 0 := by
      unfold maximizingGround at hmul
      linarith only [hmul]
    rw [hlinear, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at hgap
    exact sub_eq_zero.mp hgap


/-- The factor-four population expression reaches the analytic ceiling at
the unique interior ground fraction. -/
theorem population_ceiling {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    4 * (1 - p) / (p * ν / h + p * (1 - ν) / (1 - h)) ≤
      4 * (1 - p) / (p * (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2) ∧
    (4 * (1 - p) / (p * ν / h + p * (1 - ν) / (1 - h)) =
      4 * (1 - p) / (p * (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2) ↔
      h = maximizingGround ν) := by
  let c := 4 * (1 - p)
  let a := (Real.sqrt ν + Real.sqrt (1 - ν)) ^ 2
  let b := ν / h + (1 - ν) / (1 - h)
  have hc : 0 < c := mul_pos (by norm_num) (sub_pos.mpr hp₁)
  have ha : 0 < a := sq_pos_of_pos
    (add_pos (Real.sqrt_pos.2 hν₀) (Real.sqrt_pos.2 (sub_pos.mpr hν₁)))
  obtain ⟨hab, hEq⟩ := population_minimum hν₀ hν₁ hh₀ hh₁
  have hfactor : p * ν / h + p * (1 - ν) / (1 - h) = p * b := by
    unfold b
    rw [mul_add, ← mul_div_assoc, ← mul_div_assoc]
  have hapos : 0 < p * a := mul_pos hp₀ ha
  have hmam : p * a ≤ p * b := mul_le_mul_of_nonneg_left hab hp₀.le
  rw [hfactor]
  change c / (p * b) ≤ c / (p * a) ∧
    (c / (p * b) = c / (p * a) ↔ h = maximizingGround ν)
  refine ⟨div_le_div_of_nonneg_left hc.le hapos hmam, ?_⟩
  have hbpos := lt_of_lt_of_le hapos hmam
  constructor
  · intro heq
    have hc' := (div_eq_div_iff hbpos.ne' hapos.ne').1 heq
    have hpa := mul_left_cancel₀ hc.ne' hc'
    exact hEq.1 (mul_left_cancel₀ hp₀.ne' hpa.symm)
  · intro hh
    have hb : b = a := hEq.2 hh
    rw [hb]

end WarmOneSite

#print axioms WarmOneSite.noJumpState_eq
#print axioms WarmOneSite.noJumpTangent_eq
#print axioms WarmOneSite.noJumpSLD_spec
#print axioms WarmOneSite.noJump_information

#print axioms WarmOneSite.bathSLD_spec
#print axioms WarmOneSite.bath_information
#print axioms WarmOneSite.information_reciprocal_sub_population

#print axioms WarmOneSite.bathState_hasDerivAt
#print axioms WarmOneSite.population_minimum
#print axioms WarmOneSite.maximizingGround_interior

#print axioms WarmOneSite.population_ceiling

#print axioms WarmOneSite.noJump_determinant
#print axioms WarmOneSite.bathState_trace_one
