import ListRisk
import FiniteFisher
import Attain

set_option autoImplicit false

open Matrix WarmComplementary
open Filter Topology
open scoped Matrix ComplexOrder

namespace ListRisk

variable {J S E : Type*} [Fintype J] [Fintype S] [Fintype E]
variable [DecidableEq J] [DecidableEq S] [DecidableEq E]

/-- The operational FI of a list equals four times the attained least bath
risk. The model supplies the nominal purification and count-generated
entrywise tangent. No assumptions on its rank or repeated word values. -/
theorem operationalInfo_eq_four_listRisk
    (ρ : ℝ → Matrix (J × S) (J × S) ℂ) (θ : ℝ)
    (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ)
    (hfactor : let X := purification a V; ρ θ = X * Xᴴ)
    (hPSD : ∀ᶠ t in nhds θ, (ρ t).PosSemidef)
    (hD : let X := purification a V; let G := countGenerator (S := S) k
      ∀ i j, HasDerivAt (fun t => ρ t i j)
        (((Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ) i j) θ) :
    ∃ r : ℝ, IsLeast (riskValues a V k) r ∧ operationalInfo ρ θ = 4 * r := by
  let X := purification a V
  let G := countGenerator (S := S) k
  let D := (Complex.I • (G * X)) * Xᴴ + X * (Complex.I • (G * X))ᴴ
  have hG : G.IsHermitian := by
    change (diagonal (fun i : J × S => (k i.1 : ℂ))).IsHermitian
    simp [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  obtain ⟨L, hL, _⟩ := exists_operational_sld ρ D θ hD hPSD
  have hL' : FlaggedSLD.IsSLD (X * Xᴴ) D L := by
    rwa [← hfactor]
  have hs : L * (X * Xᴴ) + (X * Xᴴ) * L =
      (2 : ℂ) • (Complex.I • (G * (X * Xᴴ) - (X * Xᴴ) * G)) := by
    rw [← phase_tangent_eq_commutator X G hG]
    exact hL'.2
  obtain ⟨H, hH, hLift⟩ := exists_purification_gauge X G L hG hL'.1 hs
  have hLift' : Complex.I • (G * X - X * H) = (1/2 : ℂ) • (L * X) := by
    rwa [smul_sub]
  have hmin := hermitian_gauge_risk_isLeast_of_attaining X G L hL' H hH hLift'
  change IsLeast (gaugeValues a V k) _ at hmin
  refine ⟨_, (gaugeValues_eq_riskValues a V k) ▸ hmin, ?_⟩
  have hq := operationalInfo_eq_four_inf_gauge_risk ρ θ X G L hfactor hD hL' H hH hLift'
  change operationalInfo ρ θ = 4 * sInf (gaugeValues a V k) at hq
  rw [hq, hmin.csInf_eq]

/-- The canonical local phase family of an arbitrary finite labelled list. -/
noncomputable def phasePurification (a : J → ℂ) (V : J → Matrix S E ℂ)
    (k : J → ℝ) (t : ℝ) : Matrix (J × S) E ℂ :=
  fun i e => purification a V i e * Complex.exp ((t : ℂ) * ((k i.1 : ℂ) * Complex.I))

noncomputable def phaseReceiver (a : J → ℂ) (V : J → Matrix S E ℂ)
    (k : J → ℝ) (t : ℝ) : Matrix (J × S) (J × S) ℂ :=
  phasePurification a V k t * (phasePurification a V k t)ᴴ

omit [Fintype J] [Fintype S] [Fintype E] [DecidableEq J] [DecidableEq S] [DecidableEq E] in
private theorem phasePurification_zero (a : J → ℂ) (V : J → Matrix S E ℂ)
    (k : J → ℝ) : phasePurification a V k 0 = purification a V := by
  ext i e
  simp [phasePurification]

omit [Fintype E] [DecidableEq E] in
private theorem phasePurification_hasDerivAt_zero
    (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ) (i : J × S) (e : E) :
    HasDerivAt (fun t => phasePurification a V k t i e)
      ((Complex.I • (countGenerator (S := S) k * purification a V)) i e) 0 := by
  let c := (k i.1 : ℂ) * Complex.I
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have h := ((hc.mul_const c).cexp).const_mul (purification a V i e)
  convert h using 1
  simp only [Matrix.smul_apply, smul_eq_mul, countGenerator, Matrix.diagonal_mul,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, c]
  ring

/-- The list orbit itself satisfies the physical adapter's derivative and
positivity hypotheses. The label type counts entries, so repetitions of
physical words need no identification or quotient. -/
theorem phaseReceiver_eq_four_listRisk (a : J → ℂ) (V : J → Matrix S E ℂ) (k : J → ℝ) :
    ∃ r : ℝ, IsLeast (riskValues a V k) r ∧
      operationalInfo (phaseReceiver a V k) 0 = 4 * r := by
  apply operationalInfo_eq_four_listRisk _ 0 a V k
  · simp [phaseReceiver, phasePurification_zero]
  · exact Filter.Eventually.of_forall fun _ => posSemidef_self_mul_conjTranspose _
  · dsimp only
    intro i j
    simp only [phaseReceiver, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro e _
    simpa only [phasePurification_zero] using
      (phasePurification_hasDerivAt_zero a V k i e).mul
        (phasePurification_hasDerivAt_zero a V k j e).star

#print axioms operationalInfo_eq_four_listRisk
#print axioms phaseReceiver_eq_four_listRisk

end ListRisk
