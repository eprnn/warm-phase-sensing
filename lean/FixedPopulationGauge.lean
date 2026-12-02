import Mathlib

/-!
# Exact reduced gauge minimum at fixed population

The vectors describe the real no-jump block of the thermal Stinespring
isometry. The jump gauges are eliminated using the two diagonal constraints.
-/

set_option autoImplicit false

namespace WarmFixedPopulationGauge

noncomputable section

abbrev Vec2 := Fin 2 → ℝ

def dot (x y : Vec2) : ℝ := x 0 * y 0 + x 1 * y 1

private theorem dot_comm (x y : Vec2) : dot x y = dot y x := by
  unfold dot
  ring

private theorem dot_smul_left (r : ℝ) (x y : Vec2) :
    dot (r • x) y = r * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dot_smul_right (r : ℝ) (x y : Vec2) :
    dot x (r • y) = r * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm y]

private theorem dot_nonneg (x : Vec2) : 0 ≤ dot x x := by
  unfold dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private def adjustment (v w : Vec2) : Vec2 := w - dot v w • v

private theorem dot_adjustment_left (v w x : Vec2) :
    dot (adjustment v w) x = dot w x - dot v w * dot v x := by
  simp only [adjustment, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem dot_adjustment_right (v w x : Vec2) :
    dot x (adjustment v w) = dot x w - dot v w * dot x v := by
  rw [dot_comm x, dot_adjustment_left, dot_comm w, dot_comm v x]

private theorem inverse_block (v w x : Vec2) {t : ℝ}
    (ht : t ≠ 0) (hnorm : dot v v = 1 - t) :
    dot (adjustment v w) x + dot v (adjustment v w) * dot v x / t = dot w x := by
  rw [dot_adjustment_left, dot_adjustment_right, hnorm]
  field_simp
  ring

/-- The quadratic objective after eliminating the two scalar jump gauges. -/
def weightedQuadratic (h u d : ℝ) (v₀ v₁ a b : Vec2) : ℝ :=
  h * (dot a a + (dot v₀ a) ^ 2 / u) +
    (1 - h) * (dot b b + (dot v₁ b) ^ 2 / d)

private def pairing (h u d : ℝ) (v₀ v₁ a₀ b₀ a b : Vec2) : ℝ :=
  h * (dot a₀ a + dot v₀ a₀ * dot v₀ a / u) +
    (1 - h) * (dot b₀ b + dot v₁ b₀ * dot v₁ b / d)

private theorem quadratic_difference (h u d : ℝ) (v₀ v₁ a₀ b₀ a b : Vec2) :
    weightedQuadratic h u d v₀ v₁ (a - a₀) (b - b₀) =
      weightedQuadratic h u d v₀ v₁ a b -
        2 * pairing h u d v₀ v₁ a₀ b₀ a b +
        weightedQuadratic h u d v₀ v₁ a₀ b₀ := by
  simp only [weightedQuadratic, pairing, dot, Pi.sub_apply, div_eq_mul_inv]
  ring

private theorem weightedQuadratic_nonneg {h u d : ℝ} (hh₀ : 0 < h) (hh₁ : h < 1)
    (hu : 0 < u) (hd : 0 < d) (v₀ v₁ a b : Vec2) :
    0 ≤ weightedQuadratic h u d v₀ v₁ a b :=
  add_nonneg
    (mul_nonneg hh₀.le (add_nonneg (dot_nonneg a) (div_nonneg (sq_nonneg _) hu.le)))
    (mul_nonneg (sub_nonneg.mpr hh₁.le)
      (add_nonneg (dot_nonneg b) (div_nonneg (sq_nonneg _) hd.le)))

private theorem pairing_scaled_inverse {h u d : ℝ} (hh₀ : h ≠ 0) (hh₁ : 1 - h ≠ 0)
    (hu : u ≠ 0) (hd : d ≠ 0) (v₀ v₁ a b : Vec2)
    (hn₀ : dot v₀ v₀ = 1 - u) (hn₁ : dot v₁ v₁ = 1 - d) (k : ℝ) :
    pairing h u d v₀ v₁ ((k / h) • adjustment v₀ v₁)
      ((k / (1 - h)) • adjustment v₁ v₀) a b = k * (dot v₁ a + dot v₀ b) := by
  simp only [pairing, dot_smul_left, dot_smul_right]
  calc
    _ = k * (dot (adjustment v₀ v₁) a + dot v₀ (adjustment v₀ v₁) * dot v₀ a / u) +
        k * (dot (adjustment v₁ v₀) b + dot v₁ (adjustment v₁ v₀) * dot v₁ b / d) := by
      field_simp
    _ = _ := by
      rw [inverse_block v₀ v₁ a hu hn₀, inverse_block v₁ v₀ b hd hn₁]
      ring

/-- The specified value is achieved, and every compatible pair has at
least this cost. The proof constructs the scaled inverse-form images and
compares each competitor by the nonnegative quadratic of its difference. -/
theorem reducedGauge_isLeast {h u d s : ℝ} {v₀ v₁ : Vec2}
    (hh₀ : 0 < h) (hh₁ : h < 1) (hu : 0 < u) (hd : 0 < d)
    (hn₀ : dot v₀ v₀ = 1 - u) (hn₁ : dot v₁ v₁ = 1 - d)
    (hcross : dot v₀ v₁ = s) (hs : s ^ 2 = 1 - u - d) :
    IsLeast {q : ℝ | ∃ a b : Vec2,
      dot v₁ a + dot v₀ b = s ∧ q = weightedQuadratic h u d v₀ v₁ a b}
      (s ^ 2 / (u / h + d / (1 - h))) := by
  let L := u / h + d / (1 - h)
  let k := s / L
  let a₀ := (k / h) • adjustment v₀ v₁
  let b₀ := (k / (1 - h)) • adjustment v₁ v₀
  have hh : 0 < 1 - h := sub_pos.mpr hh₁
  have hL : 0 < L := add_pos (div_pos hu hh₀) (div_pos hd hh)
  have hsym : dot v₁ v₀ = s := (dot_comm v₁ v₀).trans hcross
  have hadj₀ : dot v₁ (adjustment v₀ v₁) = u := by
    rw [dot_adjustment_right, hn₁, hcross, hsym, ← pow_two, hs]
    ring
  have hadj₁ : dot v₀ (adjustment v₁ v₀) = d := by
    rw [dot_adjustment_right, hn₀, hcross, hsym, ← pow_two, hs]
    ring
  have hfeasible : dot v₁ a₀ + dot v₀ b₀ = s := by
    simp only [a₀, b₀, dot_smul_right, hadj₀, hadj₁]
    calc
      _ = k * L := by
        unfold L
        ring
      _ = s := div_mul_cancel₀ _ hL.ne'
  have hpair (a b : Vec2) (hab : dot v₁ a + dot v₀ b = s) :
      pairing h u d v₀ v₁ a₀ b₀ a b = s ^ 2 / L := by
    rw [pairing_scaled_inverse hh₀.ne' hh.ne' hu.ne' hd.ne' v₀ v₁ a b hn₀ hn₁, hab]
    unfold k
    ring
  have hvalue : weightedQuadratic h u d v₀ v₁ a₀ b₀ = s ^ 2 / L := by
    simpa only [pairing, weightedQuadratic, pow_two] using hpair a₀ b₀ hfeasible
  constructor
  · exact ⟨a₀, b₀, hfeasible, hvalue.symm⟩
  · rintro q ⟨a, b, hab, rfl⟩
    have hdiff := weightedQuadratic_nonneg hh₀ hh₁ hu hd v₀ v₁ (a - a₀) (b - b₀)
    rw [quadratic_difference, hpair a b hab, hvalue] at hdiff
    linarith

/-- The ground and excited no-jump columns, in the thermal Kraus basis. -/
def groundNoJump (p ν : ℝ) : Vec2 :=
  ![Real.sqrt (1 - ν), Real.sqrt ν * Real.sqrt (1 - p)]

def excitedNoJump (p ν : ℝ) : Vec2 :=
  ![Real.sqrt (1 - ν) * Real.sqrt (1 - p), Real.sqrt ν]

/-- The thermal columns have the required norms and overlap and form a basis. -/
theorem thermalColumns_spec {p ν : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    dot (groundNoJump p ν) (groundNoJump p ν) = 1 - p * ν ∧
      dot (excitedNoJump p ν) (excitedNoJump p ν) = 1 - p * (1 - ν) ∧
      dot (groundNoJump p ν) (excitedNoJump p ν) = Real.sqrt (1 - p) ∧
      groundNoJump p ν 0 * excitedNoJump p ν 1 -
        groundNoJump p ν 1 * excitedNoJump p ν 0 ≠ 0 := by
  have hg := Real.sq_sqrt (sub_nonneg.mpr hν₁.le)
  have he := Real.sq_sqrt hν₀.le
  have hs := Real.sq_sqrt (sub_nonneg.mpr hp₁.le)
  simp only [groundNoJump, excitedNoJump, dot, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ = (Real.sqrt (1 - ν)) ^ 2 + (Real.sqrt ν) ^ 2 * (Real.sqrt (1 - p)) ^ 2 := by ring
      _ = _ := by rw [hg, he, hs]; ring
  · calc
      _ = (Real.sqrt (1 - ν)) ^ 2 * (Real.sqrt (1 - p)) ^ 2 + (Real.sqrt ν) ^ 2 := by ring
      _ = _ := by rw [hg, he, hs]; ring
  · calc
      _ = ((Real.sqrt (1 - ν)) ^ 2 + (Real.sqrt ν) ^ 2) * Real.sqrt (1 - p) := by ring
      _ = _ := by rw [hg, he]; ring
  · have hdet :
        Real.sqrt (1 - ν) * Real.sqrt ν -
          Real.sqrt ν * Real.sqrt (1 - p) * (Real.sqrt (1 - ν) * Real.sqrt (1 - p)) =
          p * Real.sqrt (1 - ν) * Real.sqrt ν := by
        calc
          _ = (1 - (Real.sqrt (1 - p)) ^ 2) * Real.sqrt (1 - ν) * Real.sqrt ν := by ring
          _ = _ := by rw [hs]; ring
    rw [hdet]
    exact (mul_pos (mul_pos hp₀ (Real.sqrt_pos.2 (sub_pos.mpr hν₁)))
      (Real.sqrt_pos.2 hν₀)).ne'

theorem thermalReducedGauge_isLeast {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsLeast {q : ℝ | ∃ a b : Vec2,
      dot (excitedNoJump p ν) a + dot (groundNoJump p ν) b = Real.sqrt (1 - p) ∧
      q = weightedQuadratic h (p * ν) (p * (1 - ν))
        (groundNoJump p ν) (excitedNoJump p ν) a b}
      ((1 - p) / (p * ν / h + p * (1 - ν) / (1 - h))) := by
  obtain ⟨hn₀, hn₁, hcross, _⟩ := thermalColumns_spec hp₀ hp₁ hν₀ hν₁
  have hs := Real.sq_sqrt (sub_nonneg.mpr hp₁.le)
  have hsum : (Real.sqrt (1 - p)) ^ 2 = 1 - p * ν - p * (1 - ν) := by
    rw [hs]
    ring
  have h := reducedGauge_isLeast hh₀ hh₁ (mul_pos hp₀ hν₀)
    (mul_pos hp₀ (sub_pos.mpr hν₁)) hn₀ hn₁ hcross hsum
  rw [hs] at h
  exact h

abbrev RealBlock := Matrix (Fin 2) (Fin 2) ℝ

/-- Action of the no-jump block on a real Kraus column. -/
def blockAction (D : RealBlock) (v : Vec2) : Vec2 :=
  fun i => D i 0 * v 0 + D i 1 * v 1

private theorem symmetric_compatibility (D : RealBlock) (v w : Vec2)
    (hD : D 0 1 = D 1 0) :
    dot w (blockAction D v) + dot v (w - blockAction D w) = dot v w := by
  simp only [dot, blockAction, Pi.sub_apply, hD]
  ring

/-- A compatible pair determines a real symmetric block. The determinant
hypothesis ensures that its prescribed action on the two columns is unique. -/
theorem exists_symmetric_block (v w a b : Vec2)
    (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0)
    (hcompat : dot w a + dot v b = dot v w) :
    ∃ D : RealBlock, D 0 1 = D 1 0 ∧ blockAction D v = a ∧ w - blockAction D w = b := by
  let Δ := v 0 * w 1 - v 1 * w 0
  let D : RealBlock := fun i j => ![
    (a i * w 1 - (w i - b i) * v 1) / Δ,
    ((w i - b i) * v 0 - a i * w 0) / Δ] j
  have hΔ : Δ ≠ 0 := hdet
  refine ⟨D, ?_, ?_, ?_⟩
  · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    unfold dot at hcompat
    linarith
  · ext i
    simp only [blockAction, D, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = a i * Δ / Δ := by simp only [Δ, div_eq_mul_inv]; ring
      _ = _ := mul_div_cancel_right₀ (a i) hΔ
  · ext i
    simp only [Pi.sub_apply, blockAction, D, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      _ = w i - (w i - b i) * Δ / Δ := by simp only [Δ, div_eq_mul_inv]; ring
      _ = b i := by rw [mul_div_cancel_right₀ _ hΔ]; ring

/-- The two diagonal entries of the operator gauge constraint in block form. -/
def blockFeasible (u d : ℝ) (v w : Vec2) (D : RealBlock) (up down : ℝ) : Prop :=
  dot v (blockAction D v) + u * up = 0 ∧
    dot w (w - blockAction D w) + d * (1 - down) = 0

/-- Squared weighted residual of a real symmetric no-jump block and two
real jump scalars, before using the diagonal constraints. -/
def blockCost (h u d : ℝ) (v w : Vec2) (D : RealBlock) (up down : ℝ) : ℝ :=
  h * (dot (blockAction D v) (blockAction D v) + u * up ^ 2) +
    (1 - h) * (dot (w - blockAction D w) (w - blockAction D w) + d * (1 - down) ^ 2)

private theorem blockCost_eq_quadratic {h u d : ℝ} (hu : u ≠ 0) (hd : d ≠ 0)
    {v w : Vec2} {D : RealBlock} {up down : ℝ} (hβ : blockFeasible u d v w D up down) :
    blockCost h u d v w D up down =
      weightedQuadratic h u d v w (blockAction D v) (w - blockAction D w) := by
  have hjump {z x t : ℝ} (ht : t ≠ 0) (hx : z + t * x = 0) :
      t * x ^ 2 = z ^ 2 / t := by
    have hz : z = -(t * x) := eq_neg_of_add_eq_zero_left hx
    rw [hz]
    field_simp
  unfold blockCost weightedQuadratic
  rw [hjump hu hβ.1, hjump hd hβ.2]

/-- The real block optimization includes construction of the no-jump block
and feasibility of both explicitly selected jump gauges. -/
theorem thermalBlockGauge_isLeast {p ν h : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hh₀ : 0 < h) (hh₁ : h < 1) :
    IsLeast {q : ℝ | ∃ (D : RealBlock) (up down : ℝ),
      D 0 1 = D 1 0 ∧ blockFeasible (p * ν) (p * (1 - ν))
        (groundNoJump p ν) (excitedNoJump p ν) D up down ∧
      q = blockCost h (p * ν) (p * (1 - ν)) (groundNoJump p ν) (excitedNoJump p ν) D up down}
      ((1 - p) / (p * ν / h + p * (1 - ν) / (1 - h))) := by
  obtain ⟨_, _, hcross, hdet⟩ := thermalColumns_spec hp₀ hp₁ hν₀ hν₁
  obtain ⟨hattain, hlower⟩ := thermalReducedGauge_isLeast hp₀ hp₁ hν₀ hν₁ hh₀ hh₁
  let v := groundNoJump p ν
  let w := excitedNoJump p ν
  let u := p * ν
  let d := p * (1 - ν)
  have hu : u ≠ 0 := (mul_pos hp₀ hν₀).ne'
  have hd : d ≠ 0 := (mul_pos hp₀ (sub_pos.mpr hν₁)).ne'
  constructor
  · obtain ⟨a, b, hab, hcost⟩ := hattain
    obtain ⟨D, hD, ha, hb⟩ := exists_symmetric_block v w a b hdet (hab.trans hcross.symm)
    let up := -(dot v (blockAction D v)) / u
    let down := 1 + dot w (w - blockAction D w) / d
    have hβ : blockFeasible u d v w D up down := by
      unfold blockFeasible up down
      constructor <;> field_simp <;> ring
    refine ⟨D, up, down, hD, hβ, ?_⟩
    rw [blockCost_eq_quadratic hu hd hβ, ha, hb]
    exact hcost
  · rintro q ⟨D, up, down, hD, hβ, rfl⟩
    rw [blockCost_eq_quadratic hu hd hβ]
    apply hlower
    exact ⟨blockAction D v, w - blockAction D w,
      (symmetric_compatibility D v w hD).trans hcross, rfl⟩

end

end WarmFixedPopulationGauge

#print axioms WarmFixedPopulationGauge.reducedGauge_isLeast
#print axioms WarmFixedPopulationGauge.thermalColumns_spec
#print axioms WarmFixedPopulationGauge.thermalReducedGauge_isLeast
#print axioms WarmFixedPopulationGauge.exists_symmetric_block
#print axioms WarmFixedPopulationGauge.thermalBlockGauge_isLeast
