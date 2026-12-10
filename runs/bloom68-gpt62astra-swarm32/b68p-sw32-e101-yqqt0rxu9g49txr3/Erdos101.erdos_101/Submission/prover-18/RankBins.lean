import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist

/-! # Shifted bins for paths of rank pairs -/

namespace RankLoc

def bin (M u x : ℕ) : ℕ := (x + u) / M

def bins (M : ℕ) (u v : Fin M) (xy : ℕ × ℕ) : ℕ × ℕ :=
  (bin M u xy.1, bin M v xy.2)

def varN {k : ℕ} (r : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin k, Nat.dist (r i.castSucc) (r i.succ)

/-- Shifting the rank by one shifts the window of offsets by one. The new
last term exceeds the old first term by exactly one. -/
private lemma sum_bin {M : ℕ} (hM : 0 < M) (x : ℕ) :
    ∑ u : Fin M, bin M u x = x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  induction x with
  | zero => simp [bin, Nat.div_eq_of_lt (Fin.isLt _)]
  | succ x ih =>
    calc
      _ = (∑ u : Fin (m + 1), bin (m + 1) u x) + 1 := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun u : Fin (m + 1) => bin (m + 1) u x)]
        simp only [bin, Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, Nat.add_zero,
          Nat.succ_add, ← Nat.add_succ, Nat.add_div_right _ hM]
        ac_rfl
      _ = x + 1 := by rw [ih]

/-- Summing the distances in bins over all offsets gives the original distance. -/
lemma sum_dist_bin {M : ℕ} (hM : 0 < M) (x y : ℕ) :
    ∑ u : Fin M, Nat.dist (bin M u x) (bin M u y) = Nat.dist x y := by
  wlog h : x ≤ y generalizing x y
  · calc
      _ = ∑ u : Fin M, Nat.dist (bin M u y) (bin M u x) :=
        Finset.sum_congr rfl fun _ _ => Nat.dist_comm _ _
      _ = Nat.dist y x := this y x (le_of_not_ge h)
      _ = _ := Nat.dist_comm _ _
  have hm (u : Fin M) : bin M u x ≤ bin M u y :=
    Nat.div_le_div_right (Nat.add_le_add_right h _)
  simp_rw [Nat.dist_eq_sub_of_le (hm _)]
  rw [Finset.sum_tsub_distrib _ (fun u _ => hm u), sum_bin hM, sum_bin hM, Nat.dist_eq_sub_of_le h]

private lemma sum_varN_bin {M k : ℕ} (hM : 0 < M) (r : Fin (k + 1) → ℕ) :
    ∑ u : Fin M, varN (bin M u ∘ r) = varN r := by
  unfold varN
  rw [Finset.sum_comm]
  simp only [Function.comp_apply, sum_dist_bin hM]

/-- A path visits at most one new value per change, in addition to its first value. -/
lemma card_image_le_one_add_changes {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin (k + 1) → α) :
    (Finset.univ.image f).card ≤ 1 + ∑ i : Fin k, if f i.castSucc = f i.succ then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let g : Fin (k + 1) → α := fun i => f i.succ
    have himage : Finset.univ.image f = insert (f 0) (Finset.univ.image g) := by
      rw [Fin.univ_succ (k + 1), Finset.cons_eq_insert, Finset.image_insert,
        Finset.map_eq_image, Finset.image_image]
      rfl
    have hstep : (Finset.univ.image f).card ≤ (Finset.univ.image g).card +
        (if f 0 = g 0 then 0 else 1) := by
      rw [himage]
      by_cases h : f 0 = g 0
      · have hg : g 0 ∈ Finset.univ.image g := Finset.mem_image_of_mem g (Finset.mem_univ _)
        simp [h, hg]
      · simpa [h] using Finset.card_insert_le (f 0) (Finset.univ.image g)
    rw [Fin.sum_univ_succ]
    change (Finset.univ.image f).card ≤ 1 + ((if f 0 = g 0 then 0 else 1) +
      ∑ i : Fin k, if g i.castSucc = g i.succ then 0 else 1)
    have htail := ih g
    omega

private lemma change_le_dist (p q : ℕ × ℕ) :
    (if p = q then 0 else 1) ≤ Nat.dist p.1 q.1 + Nat.dist p.2 q.2 := by
  split_ifs with h
  · exact Nat.zero_le _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp hz
    exact h (Prod.ext (Nat.eq_of_dist_eq_zero h₁) (Nat.eq_of_dist_eq_zero h₂))

lemma signatures_sum_le {M k : ℕ} (hM : 0 < M) (r s : Fin (k + 1) → ℕ) :
    ∑ u : Fin M, ∑ v : Fin M, (Finset.univ.image
      (fun i : Fin (k + 1) => bins M u v (r i, s i))).card ≤ M ^ 2 + M * (varN r + varN s) := by
  calc
    _ ≤ ∑ u : Fin M, ∑ v : Fin M, (1 + (varN (bin M u ∘ r) + varN (bin M v ∘ s))) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      let f (i : Fin (k + 1)) := bins M u v (r i, s i)
      apply (card_image_le_one_add_changes f).trans
      apply Nat.add_le_add_left
      unfold varN
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => change_le_dist (f i.castSucc) (f i.succ)
    _ = M ^ 2 + M * (varN r + varN s) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_varN_bin hM, pow_two, Nat.mul_add]

/-- In one fixed cell the two shifted remainders determine the rank pair.
Thus an injective rank-pair map puts at most `M ^ 2` elements in the cell. -/
lemma bins_preimage_card {α : Type*} {M : ℕ} (hM : 0 < M) (A : Finset α)
    (p : α → ℕ × ℕ) (hp : Set.InjOn p A) (u v : Fin M) (cell : ℕ × ℕ) :
    (A.filter (fun a => bins M u v (p a) = cell)).card ≤ M ^ 2 := by
  let rem (a : α) : ℕ × ℕ := (((p a).1 + u) % M, ((p a).2 + v) % M)
  calc
    _ ≤ ((Finset.range M) ×ˢ (Finset.range M)).card := by
      apply Finset.card_le_card_of_injOn rem
      · intro a _
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),
          Finset.mem_range.mpr (Nat.mod_lt _ hM)⟩
      · intro a ha b hb hr
        obtain ⟨ha, hca⟩ := Finset.mem_filter.mp ha
        obtain ⟨hb, hcb⟩ := Finset.mem_filter.mp hb
        have hc := hca.trans hcb.symm
        apply hp ha hb
        exact Prod.ext
          (Nat.add_right_cancel (Nat.ext_div_mod (congrArg Prod.fst hc) (congrArg Prod.fst hr)))
          (Nat.add_right_cancel (Nat.ext_div_mod (congrArg Prod.snd hc) (congrArg Prod.snd hr)))
    _ = M ^ 2 := by simp [pow_two]

end RankLoc
