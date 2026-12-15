import Submission.Balanced

/-!
## Closing a family of paths

`Routes W R B D` is the property we need of the reserve `R`. We can close
up to `B` paths on `W`, no vertex used more than twice as an end, using
at most `D` edges of `R` for each path. We state the property for just one
pair of vertices, with previously used edges forbidden.
-/
namespace EG
open Finset

variable {V : Type*} [DecidableEq V] {R G E F : ES V} {U W H : Finset V} {B D k : ℕ}
  {t : V → ℕ}

def Routes (W : Finset V) (R : ES V) (B D : ℕ) : Prop :=
  ∀ (F : ES V), F.card ≤ B * D → ∀ x ∈ W, ∀ y ∈ W, x ≠ y →
    deg F x ≤ 2 → deg F y ≤ 2 →
    ∃ A P, Line x y A P ∧ P ⊆ R \ F ∧ (∀ z ∈ A, z ∈ W → z = x ∨ z = y) ∧
      3 ≤ A.card ∧ P.card ≤ D

lemma Strings.close (s : Strings E k t) (r : Routes W R B D) (on : On E W)
    (ed : Disjoint E R) (h : F.card + k*D ≤ B*D) (ht : ∀ z ∈ W, deg F z + t z ≤ 2) :
    ∃ L ⊆ R \ F, L.card ≤ k*D ∧ (∀ z ∈ W, deg L z ≤ t z) ∧ cost (E ∪ L) ≤ k := by
  induction s generalizing F with
  | empty => exact ⟨∅,empty_subset _,by simp⟩
  | @path a b A P p =>
    by_cases ne : a = b
    · subst b; exact ⟨∅,empty_subset _,by simp [p.trivial.2]⟩
    have sub : A ⊆ W := by
      have hc : 1 < A.card := by
        have sub : ({a,b} : Finset V) ⊆ A := insert_subset p.first (singleton_subset_iff.mpr p.last)
        have := card_le_card sub; rw [card_pair ne] at this; omega
      rw [← p.vertices hc]; exact on.vs_sub
    have ha := sub p.first
    have hb := sub p.last
    obtain ⟨C,Q,q,hs,hc,sz,hq⟩ := r F (by omega) a ha b hb ne
      (by have := ht a ha; omega) (by have := ht b hb; omega)
    refine ⟨Q,hs,by simpa,?_,(Circuit.of_pair p q sz (fun z hz h' => hc z h' (sub hz))).cost_le⟩
    intro z hz
    rw [Pi.add_apply]
    by_cases m : z ∈ C
    · rcases hc z m hz with rfl | rfl
      · simpa using q.first_nb.trans (Nat.le_add_right 1 (pt b z))
      · simpa using q.rev.first_nb.trans (Nat.le_add_left 1 (pt a z))
    · rw [q.on.deg_zero m]; omega
  | @add E P k l t j p q dp ih ik =>
    rw [disjoint_union_left] at ed
    rw [Nat.add_mul] at h
    simp only [Pi.add_apply] at ht
    obtain ⟨L,sL,hL,dL,cL⟩ := ih (on.sub subset_union_left) ed.1 (by omega : F.card + k*D ≤ _)
      (fun z hz => by have := ht z hz; omega)
    have hc : (F ∪ L).card + l*D ≤ B*D := by have := card_union_le F L; omega
    have ht' : ∀ z ∈ W, deg (F ∪ L) z + j z ≤ 2 := by
      intro z hz
      have := deg_union_le F L z
      have := ht z hz
      have := dL z hz
      omega
    obtain ⟨M,sM,hM,dM,cM⟩ := ik (on.sub subset_union_right) ed.2 hc ht'
    have s : M ⊆ R \ F := sM.trans (sdiff_subset_sdiff Subset.rfl subset_union_left)
    refine ⟨L ∪ M, union_subset sL s, ?_, ?_, ?_⟩
    · rw [Nat.add_mul]
      exact (card_union_le ..).trans (Nat.add_le_add hL hM)
    · intro z hz
      exact (deg_union_le L M z).trans (Nat.add_le_add (dL z hz) (dM z hz))
    · have d : Disjoint (E ∪ L) (P ∪ M) := by
        rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
        exact ⟨⟨dp,ed.1.mono_right (s.trans sdiff_subset)⟩,
          ⟨ed.2.symm.mono_left (sL.trans sdiff_subset),
          disjoint_sdiff_self_right.mono subset_union_right sM⟩⟩
      rw [show E ∪ P ∪ (L ∪ M) = E ∪ L ∪ (P ∪ M) by ac_rfl]
      exact (cost_union d).trans (Nat.add_le_add cL cM)

/-- It suffices to leave the edges of the reserve, and a forest. -/
lemma Routes.reduce (g : On G U)
    (r : Routes (U \ H) (touch G H) U.card D) :
    Reduce G U.card (U.card + H.card * U.card) := by
  let R := touch G H
  have hr : R ⊆ G := touch_sub ..
  have on : On (G \ R) (U \ H) := g.sdiff_touch H
  obtain ⟨E,s,t,p,ht,hc⟩ := balanced on
  have h : (∅ : ES V).card + (U \ H).card*D ≤ U.card*D := by
    simpa using Nat.mul_le_mul_right D (card_le_card (show U \ H ⊆ U from sdiff_subset))
  obtain ⟨L,hl,_,_,cl⟩ := p.close r (on.sub s) (disjoint_sdiff_self_left.mono_left s) h
    (fun z hz => by simp [ht z hz])
  have sl : L ⊆ G := hl.trans (sdiff_subset.trans hr)
  have eg := union_subset (s.trans sdiff_subset) sl
  have su : G \ (E ∪ L) ⊆ ((G \ R) \ E) ∪ R := by
    intro e he
    simp only [mem_sdiff, mem_union] at he ⊢
    tauto
  have cU : (U \ H).card ≤ U.card := card_le_card sdiff_subset
  refine ⟨G \ (E ∪ L), sdiff_subset, ?_, ?_⟩
  · exact (card_le_card su).trans ((card_union_le ..).trans
      (Nat.add_le_add (hc.trans cU) (g.card_touch H)))
  · rw [Finset.sdiff_sdiff_eq_self eg]; exact cl.trans cU
end EG
