import CoveringRisk
import ListRisk

set_option autoImplicit false

open Matrix Complex
open scoped Matrix ComplexOrder MatrixOrder BigOperators

namespace FiniteListRisk

variable {J G X : Type*} [Fintype J] [Fintype G]

/-- Optimization over a common estimator space, with one loss for each list entry. -/
noncomputable def optimizedRisk (w : J → ℝ) (cost : J → X → ℝ) : ℝ :=
  sInf (Set.range fun z => ∑ j, w j * cost j z)

/-- The infimum of linear objectives is concave under finite mixtures of priors.
The hypotheses ensure genuine real infima even for noncompact estimator spaces. -/
theorem mixture_le_risk [Nonempty X] (q : G → ℝ) (w : G → J → ℝ)
    (cost : J → X → ℝ) (hq : ∀ g, 0 ≤ q g) (hw : ∀ g j, 0 ≤ w g j)
    (hc : ∀ j z, 0 ≤ cost j z) :
    (∑ g, q g * optimizedRisk (w g) cost) ≤
      optimizedRisk (fun j => ∑ g, q g * w g j) cost := by
  unfold optimizedRisk
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  have hb (g : G) : BddBelow (Set.range fun z => ∑ j, w g j * cost j z) :=
    ⟨0, by
      rintro _ ⟨u, rfl⟩
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hw g j) (hc j u)⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro g _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (csInf_le (hb g) (Set.mem_range_self z)) (hq g)

/-- Transport along a permutation of list entries and a bijective change of
estimator. Its premise identifies individual losses, rather than their optima. -/
theorem risk_relabel (w : J → ℝ) (cost : J → X → ℝ)
    (perm : J ≃ J) (transport : X ≃ X)
    (hcost : ∀ j z, cost (perm j) (transport z) = cost j z) :
    optimizedRisk (fun j => w (perm.symm j)) cost = optimizedRisk w cost := by
  unfold optimizedRisk
  congr 1
  have heq (z : X) :
      (∑ j, w (perm.symm j) * cost j (transport z)) =
        ∑ j, w j * cost j z := by
    refine (Fintype.sum_equiv perm _ _ ?_).symm
    intro j
    rw [perm.symm_apply_apply, hcost]
  ext v
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨transport.symm z, by simpa only [transport.apply_symm_apply] using (heq (transport.symm z)).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨transport z, heq z⟩

/-- A mixture of loss-preserving permutations cannot decrease optimized risk. -/
theorem risk_le_symmetrized [Nonempty X] (q : G → ℝ) (w : J → ℝ)
    (cost : J → X → ℝ) (perm : G → J ≃ J) (transport : G → X ≃ X)
    (hq : ∀ g, 0 ≤ q g) (hq_sum : ∑ g, q g = 1) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ j z, 0 ≤ cost j z)
    (hcost : ∀ g j z, cost (perm g j) (transport g z) = cost j z) :
    optimizedRisk w cost ≤
      optimizedRisk (fun j => ∑ g, q g * w ((perm g).symm j)) cost := by
  have h := mixture_le_risk q (fun g j => w ((perm g).symm j)) cost hq
    (fun g j => hw ((perm g).symm j)) hc
  simp_rw [risk_relabel w cost (perm _) (transport _) (hcost _)] at h
  rwa [← Finset.sum_mul, hq_sum, one_mul] at h

variable {E : Type*} [Fintype E] [DecidableEq E] {n : ℕ}

/-- Weighted bath matrix of a count fiber, with an empty fiber contributing zero. -/
noncomputable def shellMatrix (w : J → ℝ) (k : J → Fin (n+1))
    (ρ : J → CoveringRisk.Op E) (i : Fin (n+1)) : CoveringRisk.Op E :=
  ∑ j, if k j = i then w j • ρ j else 0

/-- Count-dependent matrix losses can be grouped exactly by fibers. -/
theorem group_objective (w : J → ℝ) (k : J → Fin (n+1))
    (ρ : J → CoveringRisk.Op E) (cost : Fin (n+1) → CoveringRisk.Op E) :
    (∑ j, w j * CoveringRisk.mean (ρ j) (cost (k j))) =
      ∑ i, CoveringRisk.mean (shellMatrix w k ρ i) (cost i) := by
  classical
  unfold CoveringRisk.mean shellMatrix
  simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, Matrix.zero_mul]
  have entry (i : Fin (n+1)) :
      (trace (if k j = i then w j • (ρ j * cost i) else 0)).re =
      if k j = i then w j * (ρ j * cost i).trace.re else 0 := by
    split <;> simp [Matrix.trace_smul]
  simp [entry]

/-- The actual matrix square cost on a weighted list of bath states. -/
noncomputable def bathCost (k : J → Fin (n+1)) (ρ : J → CoveringRisk.Op E)
    (j : J) (H : CoveringRisk.HermitianEstimator E) : ℝ :=
  CoveringRisk.mean (ρ j) ((((k j).val : ℝ) • (1 : CoveringRisk.Op E) - H.val)^2)

/-- A list with specified weighted shell matrices has exactly the count risk.
This formulation allows zero-probability shells. -/
theorem listRisk_eq_countRisk (w : J → ℝ) (k : J → Fin (n+1))
    (ρ : J → CoveringRisk.Op E) (law : CoveringRisk.CountLaw n)
    (σ : Fin (n+1) → CoveringRisk.Density E)
    (h : ∀ i, shellMatrix w k ρ i = law.weight i • (σ i).matrix) :
    optimizedRisk w (bathCost k ρ) = CoveringRisk.hermitianRisk law σ := by
  unfold optimizedRisk CoveringRisk.hermitianRisk CoveringRisk.risk
  congr 1
  congr 1
  funext H
  unfold bathCost
  rw [group_objective w k ρ (fun i => (((i.val : ℝ) • (1 : CoveringRisk.Op E) - H.val)^2))]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  let C : CoveringRisk.Op E := ((i.val : ℝ) • (1 : CoveringRisk.Op E) - H.val)^2
  change CoveringRisk.mean (law.weight i • (σ i).matrix) C =
    law.weight i * CoveringRisk.mean (σ i).matrix C
  simp [CoveringRisk.mean, Matrix.trace_smul]

/-- Compare two different finite lists with the same count law, including
repeated word entries and different numbers of entries. -/
theorem listRisk_stability {L : Type*} [Fintype L]
    (w : J → ℝ) (k : J → Fin (n+1)) (ρ : J → CoveringRisk.Op E)
    (v : L → ℝ) (l : L → Fin (n+1)) (σ : L → CoveringRisk.Op E)
    (law : CoveringRisk.CountLaw n) (A B : Fin (n+1) → CoveringRisk.Density E)
    (ha : ∀ i, shellMatrix w k ρ i = law.weight i • (A i).matrix)
    (hb : ∀ i, shellMatrix v l σ i = law.weight i • (B i).matrix) :
    |optimizedRisk w (bathCost k ρ) - optimizedRisk v (bathCost l σ)| ≤
      (n : ℝ)^2 * CoveringRisk.cqDistance law A B := by
  rw [listRisk_eq_countRisk w k ρ law A ha, listRisk_eq_countRisk v l σ law B hb]
  exact CoveringRisk.hermitian_risk_stability law A B

/-- The list objective is the exact bath risk exported by the purification module. -/
theorem optimizedRisk_eq_listRiskValues {S : Type*} [Fintype S]
    (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → Fin (n+1)) :
    optimizedRisk (fun j => Complex.normSq (a j)) (bathCost k (fun j => ListRisk.bath (V j))) =
      sInf (ListRisk.riskValues a V (fun j => (k j).val)) := by
  unfold optimizedRisk ListRisk.riskValues
  congr 1
  congr 1
  funext H
  apply Finset.sum_congr rfl
  intro j _
  have hsmul :
      ((k j).val : ℝ) • (1 : CoveringRisk.Op E) =
        (((k j).val : ℝ) : ℂ) • (1 : CoveringRisk.Op E) := by
    ext i l
    rfl
  rw [bathCost, CoveringRisk.mean, pow_two, hsmul]

/-- Perturbation bound directly on the infima of the published labelled-list
risk sets, for two amplitude lists with the same count law. -/
theorem purificationRisk_stability {L S T : Type*} [Fintype L] [Fintype S] [Fintype T]
    (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → Fin (n+1))
    (b : L → ℂ) (W : L → Matrix T E ℂ) (l : L → Fin (n+1))
    (law : CoveringRisk.CountLaw n) (A B : Fin (n+1) → CoveringRisk.Density E)
    (ha : ∀ i, shellMatrix (fun j => Complex.normSq (a j)) k (fun j => ListRisk.bath (V j)) i =
      law.weight i • (A i).matrix)
    (hb : ∀ i, shellMatrix (fun j => Complex.normSq (b j)) l (fun j => ListRisk.bath (W j)) i =
      law.weight i • (B i).matrix) :
    |sInf (ListRisk.riskValues a V (fun j => (k j).val)) -
      sInf (ListRisk.riskValues b W (fun j => (l j).val))| ≤
      (n : ℝ)^2 * CoveringRisk.cqDistance law A B := by
  rw [← optimizedRisk_eq_listRiskValues a V k, ← optimizedRisk_eq_listRiskValues b W l]
  exact listRisk_stability _ k _ _ l _ law A B ha hb

/-- Permuting a bath basis bijectively transports Hermitian estimators. -/
noncomputable def reindexEstimator (e : E ≃ E) :
    CoveringRisk.HermitianEstimator E ≃ CoveringRisk.HermitianEstimator E where
  toFun H := ⟨Matrix.reindex e e H.val, H.property.submatrix e.symm⟩
  invFun H := ⟨Matrix.reindex e.symm e.symm H.val, H.property.submatrix e⟩
  left_inv H := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  right_inv H := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply, Matrix.submatrix_apply]

omit [Fintype J] in
private theorem bathCost_nonneg (k : J → Fin (n+1)) (ρ : J → CoveringRisk.Op E)
    (hρ : ∀ j, (ρ j).PosSemidef) (j : J) (H : CoveringRisk.HermitianEstimator E) :
    0 ≤ bathCost k ρ j H := by
  let D : CoveringRisk.Op E := ((k j).val : ℝ) • (1 : CoveringRisk.Op E) - H.val
  have hd : Dᴴ = D := by
    simp [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, H.property.eq]
  have h := (Complex.nonneg_iff.mp ((hρ j).mul_mul_conjTranspose_same D).trace_nonneg).1
  change 0 ≤ ((ρ j) * D^2).trace.re
  rw [pow_two, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simpa only [hd, Matrix.mul_assoc] using h

omit [Fintype J] in
/-- Count preservation and entrywise bath reindexing imply actual matrix
loss covariance on the unrestricted Hermitian estimator space. -/
theorem bathCost_relabel (k : J → Fin (n+1)) (ρ : J → CoveringRisk.Op E)
    (perm : J ≃ J) (e : E ≃ E)
    (hk : ∀ j, k (perm j) = k j)
    (hρ : ∀ j, ρ (perm j) = Matrix.reindex e e (ρ j))
    (j : J) (H : CoveringRisk.HermitianEstimator E) :
    bathCost k ρ (perm j) (reindexEstimator e H) = bathCost k ρ j H := by
  let f := Matrix.reindexAlgEquiv ℝ ℂ e
  have ht (A : CoveringRisk.Op E) : (f A).trace = A.trace := by
    unfold f
    simp only [Matrix.reindexAlgEquiv_apply, Matrix.trace, Matrix.diag,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  unfold bathCost CoveringRisk.mean
  rw [hk j, hρ j]
  change ((f (ρ j)) * (((k j).val : ℝ) • (1 : CoveringRisk.Op E) - f H.val)^2).trace.re = _
  have hf : f (((k j).val : ℝ) • (1 : CoveringRisk.Op E)) =
      ((k j).val : ℝ) • (1 : CoveringRisk.Op E) := by
    rw [map_smul, map_one]
  rw [← hf, ← map_sub f, ← map_pow f, ← map_mul f, ht, hf]

/-- Actual matrix risk for a finite joint word/bath permutation average. -/
theorem bathRisk_le_symmetrized (q : G → ℝ) (w : J → ℝ)
    (k : J → Fin (n+1)) (ρ : J → CoveringRisk.Op E)
    (perm : G → J ≃ J) (e : G → E ≃ E)
    (hq : ∀ g, 0 ≤ q g) (hq_sum : ∑ g, q g = 1) (hw : ∀ j, 0 ≤ w j)
    (hpos : ∀ j, (ρ j).PosSemidef)
    (hk : ∀ g j, k (perm g j) = k j)
    (hρ : ∀ g j, ρ (perm g j) = Matrix.reindex (e g) (e g) (ρ j)) :
    optimizedRisk w (bathCost k ρ) ≤
      optimizedRisk (fun j => ∑ g, q g * w ((perm g).symm j)) (bathCost k ρ) := by
  classical
  letI : Nonempty (CoveringRisk.HermitianEstimator E) := ⟨⟨0, by simp [Matrix.IsHermitian]⟩⟩
  exact risk_le_symmetrized q w _ perm (fun g => reindexEstimator (e g))
    hq hq_sum hw (bathCost_nonneg k ρ hpos)
    (fun g j H => bathCost_relabel k ρ (perm g) (e g) (hk g) (hρ g) j H)

/-- One-sided stability of an infimum under a uniform objective comparison. -/
theorem optimizedObjective_le [Nonempty X] (tag bare : X → ℝ) (err : ℝ)
    (htag : ∀ z, 0 ≤ tag z)
    (hcompare : ∀ z, tag z - err ≤ bare z) :
    sInf (Set.range tag) - err ≤ sInf (Set.range bare) := by
  have hb : BddBelow (Set.range tag) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact htag z⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨z, rfl⟩
  exact (sub_le_sub_right (csInf_le hb (Set.mem_range_self z)) err).trans (hcompare z)

/-- The factor-four receiver comparison from the bounded residual effect
estimate and the overlap-derived distance bound. These physical premises
are explicit, including the two identities for the information quantities. -/
theorem information_lower_of_residual_control [Nonempty X] (tag bare : X → ℝ)
    (n : ℕ) (e overlap distance Ftag Fbare : ℝ)
    (htag : ∀ z, 0 ≤ tag z)
    (hbounded : ∀ z, tag z - bare z ≤ (n : ℝ)^2 * distance)
    (he : e ≤ 1) (hoverlap : 1-e ≤ overlap)
    (hdistance : distance ≤ Real.sqrt (1-overlap^2))
    (hFtag : Ftag = 4 * sInf (Set.range tag))
    (hFbare : Fbare = 4 * sInf (Set.range bare)) :
    Ftag - 4 * (n : ℝ)^2 * Real.sqrt (2*e-e^2) ≤ Fbare := by
  have hsq : (1-e)^2 ≤ overlap^2 := by
    apply sq_le_sq₀ (sub_nonneg.mpr he) (le_trans (sub_nonneg.mpr he) hoverlap) |>.mpr
    exact hoverlap
  have hd : distance ≤ Real.sqrt (2*e-e^2) :=
    hdistance.trans (Real.sqrt_le_sqrt (by nlinarith only [hsq]))
  have hcompare (z : X) : tag z - (n : ℝ)^2 * Real.sqrt (2*e-e^2) ≤ bare z := by
    have hh := (hbounded z).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    linarith
  have h := optimizedObjective_le tag bare _ htag hcompare
  rw [hFtag, hFbare]
  linarith

end FiniteListRisk

#print axioms FiniteListRisk.mixture_le_risk
#print axioms FiniteListRisk.risk_relabel
#print axioms FiniteListRisk.risk_le_symmetrized
#print axioms FiniteListRisk.group_objective
#print axioms FiniteListRisk.listRisk_eq_countRisk
#print axioms FiniteListRisk.listRisk_stability

#print axioms FiniteListRisk.optimizedRisk_eq_listRiskValues
#print axioms FiniteListRisk.purificationRisk_stability
#print axioms FiniteListRisk.bathCost_relabel
#print axioms FiniteListRisk.bathRisk_le_symmetrized
#print axioms FiniteListRisk.optimizedObjective_le
#print axioms FiniteListRisk.information_lower_of_residual_control
