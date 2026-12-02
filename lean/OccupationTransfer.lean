import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace OccupationTransfer

/-- A computational word on a finite set of sites. The bit `false` is ground. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The eigenvalue of the total ground projector on a computational word. -/
def groundCount {n : ℕ} (x : Word n) : ℕ :=
  ∑ i, if x i = false then 1 else 0

/-- The shell label records the ground count of the word. -/
def groundShell {n : ℕ} (x : Word n) : Fin (n + 1) :=
  ⟨groundCount x, Nat.lt_succ_of_le <| calc
    groundCount x ≤ ∑ _i : Fin n, (1 : ℕ) := by
      unfold groundCount
      exact Finset.sum_le_sum fun i _ => by split <;> simp
    _ = n := by simp⟩

/-- The sum of the site's ground probabilities from the computational weights.
For a pure input, the weights are the squared norms of its amplitudes. -/
noncomputable def groundTotal {n : ℕ} (w : Word n → ℝ) : ℝ :=
  ∑ i, ∑ x, if x i = false then w x else 0

/-- Sum the weights of indexed entries with the same label. Labels can be
physical words or their count shells, including empty fibers. -/
noncomputable def fiberMass {A B : Type*} [Fintype A] [DecidableEq B]
    (label : A → B) (w : A → ℝ) (b : B) : ℝ :=
  ∑ a, if label a = b then w a else 0

/-- Grouping by labels preserves any expectation of a label-dependent value. -/
theorem sum_fiberMass_mul {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (label : A → B) (w : A → ℝ) (f : B → ℝ) :
    (∑ b, fiberMass label w b * f b) = ∑ a, w a * f (label a) := by
  simp only [fiberMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

/-- Summing the diagonal site expectations gives the expectation of the actual
word count. -/
theorem groundTotal_eq_count {n : ℕ} (w : Word n → ℝ) :
    groundTotal w = ∑ x, w x * (groundCount x : ℝ) := by
  unfold groundTotal groundCount
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro i _
  by_cases hx : x i = false <;> simp [hx]

/-- A multiset of indexed occurrences prepares a single weight per physical
word by summing multiplicities. This preserves the physical count expectation. -/
theorem merged_groundTotal {n : ℕ} {A : Type*} [Fintype A]
    (word : A → Word n) (w : A → ℝ) :
    groundTotal (fiberMass word w) = ∑ a, w a * (groundCount (word a) : ℝ) := by
  rw [groundTotal_eq_count]
  exact sum_fiberMass_mul word w fun x => (groundCount x : ℝ)

/-- Two indexed lists of words of the same length can have different entries
and multiplicities. Equality of each finite shell mass preserves their
physical ground expectation after merging. -/
theorem same_shell_mass_groundTotal {n : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (x : A → Word n) (y : B → Word n) (w : A → ℝ) (v : B → ℝ)
    (hs : ∀ k, fiberMass (fun a => groundShell (x a)) w k =
      fiberMass (fun b => groundShell (y b)) v k) :
    groundTotal (fiberMass x w) = groundTotal (fiberMass y v) := by
  rw [merged_groundTotal, merged_groundTotal]
  calc
    _ = ∑ k, fiberMass (fun a => groundShell (x a)) w k * (k.val : ℝ) :=
      (sum_fiberMass_mul (fun a => groundShell (x a)) w fun k => (k.val : ℝ)).symm
    _ = ∑ k, fiberMass (fun b => groundShell (y b)) v k * (k.val : ℝ) := by
      simp only [hs]
    _ = _ := sum_fiberMass_mul (fun b => groundShell (y b)) v fun k => (k.val : ℝ)

/-- The merged weights of a nonnegative normalized list are realized by the
squared amplitudes of one pure computational-basis superposition. -/
theorem exists_normalized_merged_amplitudes {n : ℕ} {A : Type*} [Fintype A]
    (word : A → Word n) (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    ∃ c : Word n → ℂ, (∀ x, Complex.normSq (c x) = fiberMass word w x) ∧
      (∑ x, Complex.normSq (c x)) = 1 ∧
      groundTotal (fun x => Complex.normSq (c x)) =
        ∑ a, w a * (groundCount (word a) : ℝ) := by
  let c (x : Word n) : ℂ := (Real.sqrt (fiberMass word w x) : ℂ)
  have hc (x : Word n) : Complex.normSq (c x) = fiberMass word w x := by
    have hnonneg : 0 ≤ fiberMass word w x :=
      Finset.sum_nonneg fun a _ => by split <;> simp [hw]
    simp only [c, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt hnonneg]
  refine ⟨c, hc, ?_, ?_⟩
  · simp only [hc]
    simpa only [mul_one, hs] using (sum_fiberMass_mul word w fun _ => (1 : ℝ))
  · simp only [hc]
    exact merged_groundTotal word w

/-- A charged correction appends `m` ground/excited basis probes and one
probe with ground probability `s`. Of the basis probes, exactly `z` are
ground. The target equation counts all `m + 1` added wires, and the bound
makes the overhead explicit in the core occupation deficit. -/
theorem exact_charged_correction (n : ℕ) (g h : ℝ) (hh : 0 < h) (hh' : h < 1) :
    ∃ (m z : ℕ) (s : ℝ), z ≤ m ∧ 0 ≤ s ∧ s ≤ 1 ∧
      g + (z : ℝ) + s = ((n + m + 1 : ℕ) : ℝ) * h ∧
      ((m + 1 : ℕ) : ℝ) ≤ |(n : ℝ) * h - g| / min h (1 - h) + 2 := by
  let Δ := (n : ℝ) * h - g
  let d := min h (1 - h)
  let r := |Δ| / d
  let m := ⌈r⌉₊
  let u := ((m : ℝ) + 1) * h + Δ
  have hd : 0 < d := lt_min hh (sub_pos.mpr hh')
  have hr : 0 ≤ r := div_nonneg (abs_nonneg Δ) hd.le
  have hceil : r ≤ (m : ℝ) := Nat.le_ceil r
  have hcharge : |Δ| < ((m : ℝ) + 1) * d := by
    have hstrict : r < (m : ℝ) + 1 := by linarith
    have ht := (mul_lt_mul_of_pos_right hstrict hd)
    rwa [show r * d = |Δ| from div_mul_cancel₀ _ hd.ne'] at ht
  have hm : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hleft : |Δ| < ((m : ℝ) + 1) * h :=
    hcharge.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hm)
  have hright : |Δ| < ((m : ℝ) + 1) * (1 - h) :=
    hcharge.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) hm)
  have hu : 0 ≤ u := by
    dsimp [u]
    linarith [neg_abs_le Δ]
  have hu' : u < (m : ℝ) + 1 := by
    dsimp [u]
    linarith [le_abs_self Δ]
  let z := ⌊u⌋₊
  have hz : (z : ℝ) ≤ u := Nat.floor_le hu
  have hz' : u < (z : ℝ) + 1 := Nat.lt_floor_add_one u
  have hzm : z ≤ m := by
    have hlt : (z : ℝ) < ((m + 1 : ℕ) : ℝ) := by simpa using hz.trans_lt hu'
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  refine ⟨m, z, u - (z : ℝ), hzm, sub_nonneg.mpr hz, ?_, ?_, ?_⟩
  · linarith
  · push_cast
    dsimp [u, Δ]
    ring
  · push_cast
    change (m : ℝ) + 1 ≤ r + 2
    linarith [Nat.ceil_lt_add_one hr]

/-- Append ground basis probes, excited basis probes, and a final binary site. -/
def chargedWord {n : ℕ} (z e : ℕ) (x : Word n) (b : Bool) : Word (n + (z + e) + 1) :=
  Fin.append
    (Fin.append x (Fin.append (fun _ : Fin z => false) (fun _ : Fin e => true)))
    (fun _ : Fin 1 => b)

private theorem groundCount_chargedWord {n : ℕ} (z e : ℕ) (x : Word n) (b : Bool) :
    groundCount (chargedWord z e x b) = groundCount x + z + (if b = false then 1 else 0) := by
  simp only [chargedWord, groundCount, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  simp [add_assoc]

/-- A normalized core law has a pure exact-mean extension. Its computational
weights agree with the core law tensored with ground/excited basis probes
and one additional site of ground probability `s`. -/
theorem exists_pure_exact_repair {n : ℕ} (w : Word n → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hnorm : ∑ x, w x = 1) (h : ℝ) (hh : 0 < h) (hh' : h < 1) :
    ∃ (z e : ℕ) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      ∃ c : Word (n + (z + e) + 1) → ℂ,
        (∀ x, Complex.normSq (c x) =
          fiberMass (fun j : Word n × Bool => chargedWord z e j.1 j.2)
            (fun j => w j.1 * (if j.2 = false then s else 1 - s)) x) ∧
        (∑ x, Complex.normSq (c x)) = 1 ∧
        groundTotal (fun x => Complex.normSq (c x)) / ((n + (z + e) + 1 : ℕ) : ℝ) = h ∧
        ((z + e + 1 : ℕ) : ℝ) ≤ |(n : ℝ) * h - groundTotal w| / min h (1 - h) + 2 := by
  obtain ⟨m, z, s, hzm, hs, hs', htarget, hcost⟩ :=
    exact_charged_correction n (groundTotal w) h hh hh'
  let e := m - z
  have he : z + e = m := Nat.add_sub_of_le hzm
  let weight (j : Word n × Bool) := w j.1 * (if j.2 = false then s else 1 - s)
  have hweight (j : Word n × Bool) : 0 ≤ weight j := by
    apply mul_nonneg (hw j.1)
    split
    · exact hs
    · exact sub_nonneg.mpr hs'
  have hone : (∑ j, weight j) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x, w x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.sum_bool]
        simp only [weight, Bool.true_eq_false, if_false, if_true]
        ring
      _ = 1 := hnorm
  have htotal :
      (∑ j : Word n × Bool, weight j * (groundCount (chargedWord z e j.1 j.2) : ℝ)) =
        groundTotal w + (z : ℝ) + s := by
    rw [Fintype.sum_prod_type, groundTotal_eq_count]
    calc
      _ = ∑ x : Word n, (w x * (groundCount x : ℝ) + w x * ((z : ℝ) + s)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.sum_bool]
        simp only [weight, groundCount_chargedWord, Bool.true_eq_false, if_false, if_true,
          Nat.cast_add, Nat.cast_one, add_zero]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hnorm, one_mul, add_assoc]
  obtain ⟨c, hc, hcnorm, hctotal⟩ := exists_normalized_merged_amplitudes
    (fun j : Word n × Bool => chargedWord z e j.1 j.2) weight hweight hone
  refine ⟨z, e, s, hs, hs', c, hc, hcnorm, ?_, ?_⟩
  · rw [hctotal, htotal, he, htarget, mul_comm]
    exact mul_div_cancel_right₀ _ (by positivity)
  · simpa only [he] using hcost

/-- Exact block totals add. This counts a remainder whose charge is already
at the target ground probability. -/
theorem exact_mean_tiling (blocks width remainder : ℕ) (g h : ℝ)
    (hg : g = (width : ℝ) * h) :
    (blocks : ℝ) * g + (remainder : ℝ) * h =
      ((blocks * width + remainder : ℕ) : ℝ) * h := by
  rw [hg]
  push_cast
  ring

#print axioms groundTotal_eq_count
#print axioms merged_groundTotal
#print axioms same_shell_mass_groundTotal
#print axioms exists_normalized_merged_amplitudes
#print axioms exact_charged_correction
#print axioms exists_pure_exact_repair
#print axioms exact_mean_tiling

end OccupationTransfer
