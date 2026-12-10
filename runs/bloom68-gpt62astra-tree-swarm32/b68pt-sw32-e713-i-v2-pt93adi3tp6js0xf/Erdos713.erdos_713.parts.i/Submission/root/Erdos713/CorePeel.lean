import Submission.Erdos713.CoreData

/-! Peeling a vertex of internal degree less than `K` charges at most `2*K`
to the ordered edge count and at most `K²` to the codegrees on surviving pairs. -/
namespace Erdos713.BoolNet
open Finset
open scoped Classical
variable {X : Type*} [Fintype X] (Q : SimpleGraph X)

omit [Fintype X] in
private lemma card_inter_ins {B S : Finset X} {v : X} (h : v ∉ S) :
    (B ∩ insert v S).card = (B ∩ S).card + if v ∈ B then 1 else 0 := by
  rw [inter_comm B (insert v S), inter_insert, inter_comm S B]
  split_ifs <;> simp_all

private lemma one_dg {S : Finset X} {v : X} (h : v ∉ S) (x : X) :
    setDg Q (insert v S) x = setDg Q S x + if v ∈ N Q x then 1 else 0 :=
  card_inter_ins h

private lemma symN (v x : X) : v ∈ N Q x ↔ x ∈ N Q v := by
  simpa [N] using (Q.adj_comm x v : Q.Adj x v ↔ Q.Adj v x)

private lemma sum_indicator (S : Finset X) (v : X) :
    (∑ x ∈ S, if v ∈ N Q x then 1 else 0) = setDg Q S v := by
  rw [sum_boole, setDg]
  apply congrArg card
  ext x
  simp [symN Q v x, and_comm]

private lemma one_interior {S : Finset X} {v : X} (h : v ∉ S) :
    interior Q (insert v S) = interior Q S + 2 * setDg Q (insert v S) v := by
  unfold interior
  rw [sum_insert h]
  simp_rw [one_dg Q h]
  rw [sum_add_distrib, sum_indicator Q]
  have noLoop : v ∉ N Q v := by simp [N]
  simp [noLoop]
  omega

private lemma sdg_mono {W S : Finset X} (h : W ⊆ S) (x : X) :
    setDg Q W x ≤ setDg Q S x := card_le_card (inter_subset_inter_left h)

private lemma one_cd {S : Finset X} {v : X} (h : v ∉ S) (x y : X) :
    setCoDg Q (insert v S) x y = setCoDg Q S x y +
      (if v ∈ N Q x then 1 else 0) * (if v ∈ N Q y then 1 else 0) := by
  unfold setCoDg
  rw [card_inter_ins h]
  split_ifs <;> simp_all

private lemma one_cd_loss {W S : Finset X} {v : X} (h : v ∉ S) :
    (∑ x ∈ W, ∑ y ∈ W, (setCoDg Q (insert v S) x y - setCoDg Q W x y)) ≤
    (∑ x ∈ W, ∑ y ∈ W, (setCoDg Q S x y - setCoDg Q W x y)) + (setDg Q W v)^2 := by
  let b : X → ℕ := fun x => if v ∈ N Q x then 1 else 0
  have bsum : (∑ x ∈ W, b x) = setDg Q W v := sum_indicator Q W v
  calc
    _ ≤ ∑ x ∈ W, ∑ y ∈ W, ((setCoDg Q S x y - setCoDg Q W x y) + (b x)*(b y)) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      rw [one_cd Q h x y]
      unfold b
      omega
    _ = _ := by simp only [sum_add_distrib, ← mul_sum, ← sum_mul, bsum, sq]

private lemma peel_aux (K : ℕ) (S : Finset X) :
    ∃ W ⊆ S, (∀ x ∈ W, K ≤ setDg Q W x) ∧
      interior Q S ≤ interior Q W + 2*K*S.card ∧
      (∑ x ∈ W, ∑ y ∈ W, (setCoDg Q S x y - setCoDg Q W x y)) ≤ K^2*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hkeep : ∀ x ∈ S, K ≤ setDg Q S x
    · exact ⟨S, Subset.rfl, hkeep, Nat.le_add_right _ _, by simp⟩
    · push Not at hkeep
      obtain ⟨v, hv, hk⟩ := hkeep
      obtain ⟨W, hW, hkeep, hI, hC⟩ := ih (S.erase v) (erase_ssubset hv)
      have sub : W ⊆ S := hW.trans (erase_subset _ _)
      refine ⟨W, sub, hkeep, ?_, ?_⟩
      · have hstep := one_interior Q (S := S.erase v) (v := v) (by simp)
        rw [insert_erase hv] at hstep
        have hs : S.card = (S.erase v).card + 1 := (card_erase_add_one hv).symm
        rw [hstep, hs, Nat.mul_add, Nat.mul_one]
        linarith
      · have hstep := one_cd_loss Q (W := W) (S := S.erase v) (v := v) (by simp)
        rw [insert_erase hv] at hstep
        have hdeg : setDg Q W v ≤ K := (sdg_mono Q sub v).trans hk.le
        calc
          _ ≤ _ := hstep
          _ ≤ K^2*(S.erase v).card + K^2 := Nat.add_le_add hC (Nat.pow_le_pow_left hdeg 2)
          _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, card_erase_add_one hv]

/-- Simultaneously control loss of ordered degree mass and of all retained
ordered-pair codegrees when forming a finite `K`-core. -/
theorem exists_coreCert (K : ℕ) : ∃ W, CoreCert Q K W := by
  obtain ⟨W, _, keep, degLoss, cdLoss⟩ := peel_aux Q K univ
  exact ⟨W, keep, by simpa [interior, setDg, Dg] using degLoss, by
    simpa [setCoDg, CoDg] using cdLoss⟩

end Erdos713.BoolNet
