import Submission.Erdos713.CoreData

/-! Incidence and defect estimates for restriction to a `K`-core. -/
namespace Erdos713.BoolNet.CoreInduce
open scoped Classical
open Finset
variable {X : Type*} [Fintype X] (Q : SimpleGraph X)

private noncomputable def a (x z : X) : ℝ := if Q.Adj x z then 1 else 0

private lemma card_sum {V : Type*} (W : Finset V) (p : V → Prop) [DecidablePred p] :
    ((W.filter p).card : ℝ) = ∑ x ∈ W, if p x then 1 else 0 := by
  rw [Finset.card_filter]
  push_cast
  simp

private lemma dg_sum (x : X) : (Dg Q x : ℝ) = ∑ z, a Q x z := by
  rw [Dg, N, card_sum]; rfl

private lemma cd_sum (x y : X) : (CoDg Q x y : ℝ) = ∑ z, a Q x z * a Q y z := by
  have : (N Q x ∩ N Q y) = univ.filter (fun z => Q.Adj x z ∧ Q.Adj y z) := by
    ext z; simp [N]
  rw [CoDg, this, card_sum]; apply Finset.sum_congr rfl; intro z _
  by_cases h : Q.Adj x z <;> by_cases h' : Q.Adj y z <;> simp [a,h,h']

lemma dg_induce (W : Finset X) (x : ↥W) :
    Dg (Q.induce (W : Set X)) x = setDg Q W x := by
  have : (N Q (x : X) ∩ W) = W.filter (Q.Adj x) := by
    ext z; simp [N,and_comm]
  apply Nat.cast_injective (R := ℝ)
  rw [dg_sum, setDg,this,card_sum]
  exact Finset.sum_finset_coe (fun z => a Q x z) W

lemma codg_induce (W : Finset X) (x y : ↥W) :
    CoDg (Q.induce (W : Set X)) x y = setCoDg Q W x y := by
  have : (N Q (x : X) ∩ N Q (y : X) ∩ W) = W.filter (fun z => Q.Adj x z ∧ Q.Adj y z) := by
    ext z; simp [N,and_comm,and_left_comm]
  apply Nat.cast_injective (R := ℝ)
  rw [cd_sum, setCoDg,this,card_sum]
  calc
    _ = ∑ z ∈ W, a Q x z * a Q y z := Finset.sum_finset_coe (fun z => a Q x z * a Q y z) W
    _ = _ := by
      apply Finset.sum_congr rfl; intro z _
      by_cases h : Q.Adj x z <;> by_cases h' : Q.Adj y z <;> simp [a,h,h']

lemma setDg_le_dg (W : Finset X) (x : X) : setDg Q W x ≤ Dg Q x :=
  Finset.card_le_card Finset.inter_subset_left

lemma setCoDg_le_codg (W : Finset X) (x y : X) : setCoDg Q W x y ≤ CoDg Q x y :=
  Finset.card_le_card Finset.inter_subset_left

omit [Fintype X] in
lemma card_induce (W : Finset X) : Fintype.card (W : Set X) = W.card := Fintype.card_coe _

lemma sum_dg_induce (W : Finset X) : (∑ x, Dg (Q.induce (W : Set X)) x) = interior Q W := by
  simp only [dg_induce, interior]
  exact Finset.sum_finset_coe (setDg Q W) W

lemma minDg_induce {W : Finset X} {K : ℕ} (h : CoreCert Q K W) (x : ↥W) :
    K ≤ Dg (Q.induce (W : Set X)) x := (dg_induce Q W x).symm ▸ h.keep x x.property

lemma maxDg_induce {W : Finset X} (x : ↥W) : Dg (Q.induce (W : Set X)) x ≤ Dg Q x := by
  rw [dg_induce]; exact setDg_le_dg Q W x

lemma degLoss_induce {W : Finset X} {K : ℕ} (h : CoreCert Q K W) :
    (∑ x : X, (Dg Q x : ℝ)) ≤
    (∑ x, (Dg (Q.induce (W : Set X)) x : ℝ)) + 2*(K:ℝ) * (Fintype.card X : ℝ) := by
  have h' := h.degLoss
  rw [← sum_dg_induce] at h'
  exact_mod_cast h'

private noncomputable def pairErr (x y : X) : ℝ :=
  if x = y then 0 else |(CoDg Q x y : ℝ) - 1|

private lemma delta_induce (W : Finset X) (x y : ↥W) :
    pairErr (Q.induce (W : Set X)) x y ≤ pairErr Q x.val y.val + (CoDg Q x.val y.val - setCoDg Q W x.val y.val : ℕ) := by
  by_cases h : x = y
  · subst y; simp [pairErr]
  · have h' : (x:X) ≠ (y:X) := fun hc => h (Subtype.ext hc)
    simp only [pairErr, if_neg h, if_neg h', codg_induce,
      Nat.cast_sub (setCoDg_le_codg Q W x y)]
    have hc : (setCoDg Q W x y : ℝ) ≤ CoDg Q x y := by exact_mod_cast setCoDg_le_codg Q W x y
    have tr := abs_sub_le (setCoDg Q W x y : ℝ) (CoDg Q x y) 1
    rw [abs_of_nonpos (sub_nonpos.mpr hc)] at tr
    linarith

lemma defect_induce_le {W : Finset X} {K : ℕ} (h : CoreCert Q K W) :
    defect (Q.induce (W : Set X)) ≤ defect Q + (K:ℝ)^2 * (Fintype.card X:ℝ) := by
  let loss (x y : X) : ℝ := ((CoDg Q x y - setCoDg Q W x y : ℕ) : ℝ)
  have hL : (∑ x ∈ W, ∑ y ∈ W, loss x y) ≤ (K:ℝ)^2 * (Fintype.card X:ℝ) := by
    dsimp only [loss]; exact_mod_cast h.cdLoss
  have hP : (∑ x ∈ W, ∑ y ∈ W, pairErr Q x y) ≤ defect Q := by
    have h0 (x y : X) : 0 ≤ pairErr Q x y := by simp only [pairErr]; split <;> positivity
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_univ_sum_of_nonneg (h0 x)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun x => Finset.sum_nonneg fun y _ => h0 x y)
  calc
    defect (Q.induce (W : Set X)) ≤
      ∑ x : (W : Set X), ∑ y : (W : Set X), (pairErr Q x y + loss x y) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => delta_induce Q W x y
    _ = ∑ x ∈ W, ∑ y ∈ W, (pairErr Q x y + loss x y) := by
      calc
        _ = ∑ x : (W:Set X), ∑ y ∈ W, (pairErr Q x y + loss x y) := by
          exact Finset.sum_congr rfl fun x _ => Finset.sum_finset_coe (fun y => pairErr Q x y + loss x y) W
        _ = _ := Finset.sum_finset_coe (fun x => ∑ y ∈ W, (pairErr Q x y + loss x y)) W
    _ = (∑ x ∈ W, ∑ y ∈ W, pairErr Q x y) + (∑ x ∈ W, ∑ y ∈ W, loss x y) := by
      simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hP hL

end Erdos713.BoolNet.CoreInduce
