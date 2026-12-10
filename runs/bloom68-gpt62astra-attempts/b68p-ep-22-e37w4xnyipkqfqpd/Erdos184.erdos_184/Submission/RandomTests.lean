import Submission.RandomBinomial
import Submission.RandomUnion

/-! # Simultaneous scalar witness tests for one cluster and label class -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
open ElementaryBucketSampling (Accurate)
variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]

/-- All deterministic targets indexed by a nonempty fingerprint, *and* the separate total
size bound. Neither the targets nor the cluster need cover the ambient vertex type. -/
def ScalarTests (S : Finset V) (T : Finset V → Finset (Finset V)) (Q : Finset V) (p ε K : ℝ) : Prop :=
  sz Q ≤ (1+ε)*(p*sz S) ∧ ∀ R ⊆ S, R.Nonempty → ∀ Z ∈ T R, Accurate Q p ε K R Z

/-- Failure bound directly in the deterministic witness theorem's `Accurate` language. -/
theorem prob_not_accurate {S Z : Finset V} (hZS : Z ⊆ S) (c : Finset (Fin m)) {ε : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (K : ℝ) (R : Finset V) :
    prob (fun ω => ¬ Accurate (sample S c ω) (density c) ε K R Z) ≤ 2*Real.exp (-ε*K*sz R) := by
  apply le_trans _ (prob_deviation Z c he₀ he₁ K (sz R)); apply prob_mono; intro ω hx
  by_contra! hg; apply hx
  rw [Accurate,inter_sample hZS c ω]; obtain ⟨h₁,h₂⟩ := abs_le.mp hg
  constructor <;> linarith only [h₁,h₂]

/-- Finite geometric union bound *before* choosing constants, useful also for a different
number of tests or a different polynomial target. At size `r` there are at most `d*n^r`
tests; no joint distribution between their indicators is needed. -/
theorem prob_not_scalarTests_sum (S : Finset V) (T : Finset V → Finset (Finset V))
    (c : Finset (Fin m)) {n d : ℕ} (hn : S.card ≤ n)
    (hd : ∀ R ⊆ S, R.Nonempty → (T R).card ≤ d)
    (hsub : ∀ R ⊆ S, R.Nonempty → ∀ Z ∈ T R, Z ⊆ S)
    {ε : ℝ} (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1) (K : ℝ) :
    prob (fun ω => ¬ ScalarTests S T (sample S c ω) (density c) ε K) ≤
      (2*(d:ℝ)) * ∑ j ∈ range S.card, ((n:ℝ)*Real.exp (-ε*K))^(j+1) + Real.exp (-(ε^2*mean S c)/4) := by
  let B (R : Finset V) (ω : V → Fin m) := ∃ Z ∈ T R, ¬ Accurate (sample S c ω) (density c) ε K R Z
  have hr (R : Finset V) (hRS : R ⊆ S) (hne : R.Nonempty) :
      prob (B R) ≤ 2*(d:ℝ)*(Real.exp (-ε*K))^R.card := by
    calc _ ≤ _ := prob_exists_le_sum (T R) _
         _ ≤ ∑ _Z ∈ T R, 2*Real.exp (-ε*K*sz R) := by
              apply sum_le_sum; intro Z hZ; exact prob_not_accurate (hsub R hRS hne Z hZ) c he₀ he₁ K R
         _ = ((T R).card : ℝ) * (2*Real.exp (-ε*K*sz R)) := by simp
         _ ≤ (d:ℝ) * (2*Real.exp (-ε*K*sz R)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd R hRS hne)) (by positivity)
         _ = _ := by rw [← Real.exp_nat_mul]; change _ = 2*(d:ℝ)*Real.exp (sz R*(-ε*K)); ring_nf
  have hall := prob_by_size S B hn (by positivity : 0 ≤ 2*(d:ℝ)) (Real.exp_pos (-ε*K)).le hr
  have htot := prob_upper S c he₀ (by linarith : ε ≤ 2)
  apply le_trans _ (add_le_add hall htot)
  apply le_trans _ (prob_or_le _ _); apply prob_mono; intro ω h
  by_contra hg; obtain ⟨hg₁,hg₂⟩ := not_or.mp hg; apply h
  constructor
  · exact (lt_of_not_ge hg₂).le
  · intro R hRS hne Z hZ; exact Classical.byContradiction fun hbad => hg₁ ⟨R,hRS,hne,Z,hZ,hbad⟩

/-- The `K` used for vertex fingerprints. -/
def testCost (n : ℕ) (ε : ℝ) : ℝ := 40*logOrder n / ε

/-- The three witness tests and the size test simultaneously have polynomially small
failure probability. Only the *total* mean is required large for the size test. -/
theorem prob_not_scalarTests_le (S : Finset V) (T : Finset V → Finset (Finset V))
    (c : Finset (Fin m)) {n : ℕ} (hn : 2 ≤ n) (hSn : S.card ≤ n)
    (hd : ∀ R ⊆ S, R.Nonempty → (T R).card ≤ 3)
    (hsub : ∀ R ⊆ S, R.Nonempty → ∀ Z ∈ T R, Z ⊆ S)
    {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hsize : 100*logOrder n ≤ ε^2*mean S c) :
    prob (fun ω => ¬ ScalarTests S T (sample S c ω) (density c) ε (testCost n ε)) ≤ failBound n := by
  have hb := prob_not_scalarTests_sum S T c hSn hd hsub he.le he₁ (testCost n ε)
  have hcost : -ε*testCost n ε = -40*logOrder n := by unfold testCost; field_simp
  rw [hcost] at hb
  obtain ⟨hq,hfit⟩ := log_budget hn
  have hsum := sum_geom_succ_le (by positivity) hq S.card
  have htot : Real.exp (-(ε^2*mean S c)/4) ≤ Real.exp (-25*logOrder n) :=
    Real.exp_le_exp.mpr (by linarith only [hsize])
  apply hb.trans; apply le_trans _ hfit
  norm_num only [Nat.cast_ofNat] at *; linarith only [hsum,htot]

/-- The actual neighborhood union, closure inside `S`, and their difference. `N` is the
neighborhood map of the graph on the cluster (so its relevant values lie in `S`). -/
def witnessTargets (S : Finset V) (N : V → Finset V) (t : ℝ) (R : Finset V) : Finset (Finset V) :=
  let U := R.biUnion N
  let A := S.filter fun x => sz (N x \ U) ≤ t
  {U,A,U \ A}

/-- Three witnesses for every nonempty `R ⊆ S` and the total-size test in a single event. -/
theorem prob_not_witnessTests_le (S : Finset V) (N : V → Finset V) (t : ℝ)
    (hN : ∀ x ∈ S, N x ⊆ S) (c : Finset (Fin m)) {n : ℕ} (hn : 2 ≤ n) (hSn : S.card ≤ n)
    {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hsize : 100*logOrder n ≤ ε^2*mean S c) :
    prob (fun ω => ¬ ScalarTests S (witnessTargets S N t) (sample S c ω) (density c) ε (testCost n ε)) ≤
      failBound n := by
  apply prob_not_scalarTests_le S _ c hn hSn _ _ he he₁ hsize
  · intro R _ _; exact card_le_three
  · intro R hR _ Z hZ
    have hU : R.biUnion N ⊆ S := biUnion_subset.mpr fun x hx => hN x (hR hx)
    simp only [witnessTargets, mem_insert, mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl
    · exact hU
    · exact filter_subset _ _
    · exact sdiff_subset.trans hU

end
end EG.Random
