import Submission.TidyHeavy
import Submission.TidyWalk

/-! Imposing the next multiplicity cap on every piece preserves subpath closure.
Charge a discarded long path to the position and the path of a failing interval. -/

namespace E571.TidyProof
open Finset
variable {V : Type} {G : SimpleGraph V} (B : System G)

open scoped Classical in
noncomputable def prune (j H : ℕ) : System G where
  pool n := (B.pool n).filter fun p ↦ ∀ a (ha : a+j ≤ n), piece p a j ha ∉ failing B j H
  valid := fun hp ↦ B.valid (mem_filter.mp hp).1
  sub := by
    intro n p hp a t h
    obtain ⟨hm,hok⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨B.sub hm a t h,fun b hb ↦ piece_piece p a t b j h hb ▸ hok (a+b) (by omega)⟩

@[simp] theorem mem_prune {n j H : ℕ} {p : Word V n} : p ∈ (prune B j H).pool n ↔
    p ∈ B.pool n ∧ ∀ a (ha : a+j ≤ n), piece p a j ha ∉ failing B j H := by
  classical
  exact mem_filter

theorem prune_bounded {j H L : ℕ} (hb : B.Bounded (j-1) L) : (prune B j H).Bounded j (max L H) := by
  intro i hi x y
  have hs : (prune B j H).fiber i x y ⊆ B.fiber i x y := by
    intro p hp
    obtain ⟨hm,hxy⟩ := ((prune B j H).mem_fiber).mp hp
    exact (B.mem_fiber).mpr ⟨((mem_prune B).mp hm).1,hxy⟩
  by_cases h : i = j
  · subst i
    by_cases hc : (B.fiber j x y).card ≤ H
    · exact (card_le_card hs).trans (hc.trans (le_max_right ..))
    · suffices (prune B j H).fiber j x y = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,hx,hy⟩ := ((prune B j H).mem_fiber).mp hp
      obtain ⟨hpB,hok⟩ := (mem_prune B).mp hm
      have hn := hok 0 (by omega)
      rw [piece_all] at hn
      exact hn (mem_filter.mpr ⟨hpB, by simpa [hx,hy] using Nat.lt_of_not_ge hc⟩)
  · exact (card_le_card hs).trans ((hb i (by omega) x y).trans (le_max_left ..))

/-- Union bound for paths discarded at this stage, with the sharp degree power
for arbitrary completions of a fixed contiguous piece. -/
theorem prune_loss [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hd : ∀ v, G.degree v ≤ D)
    (j H n : ℕ) (hj : j ≤ n) : (B.pool n).card ≤ ((prune B j H).pool n).card +
      (n+1)*(D^(n-j)*(failing B j H).card) := by
  classical
  let dropAt (a : Fin (n-j+1)) := (B.pool n).filter fun p ↦ piece p a.val j (by have := a.isLt; omega) ∈ failing B j H
  have hcard (a : Fin (n-j+1)) : (dropAt a).card ≤ D^(n-j)*(failing B j H).card := by
    let f (p : Word V n) := piece p a.val j (by have := a.isLt; omega)
    apply card_le_mul_card_image_of_maps_to (f := f) (fun p hp ↦ (mem_filter.mp hp).2)
    intro q _
    apply extensions G hd a.val j (by have := a.isLt; omega) q
    intro p hp
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    exact ⟨(B.valid (mem_filter.mp hp').1).1,he⟩
  have hs : B.pool n ⊆ (prune B j H).pool n ∪ univ.biUnion dropAt := by
    intro p hp
    by_cases hok : ∀ a (ha : a+j ≤ n), piece p a j ha ∉ failing B j H
    · exact mem_union_left _ ((mem_prune B).mpr ⟨hp,hok⟩)
    · push Not at hok
      obtain ⟨a,ha,hm⟩ := hok
      let i : Fin (n-j+1) := ⟨a,by omega⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hp,hm⟩⟩)
  apply (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  apply (card_biUnion_le_card_mul univ dropAt _ (fun a _ ↦ hcard a)).trans
  apply Nat.mul_le_mul_right
  simp

end E571.TidyProof
