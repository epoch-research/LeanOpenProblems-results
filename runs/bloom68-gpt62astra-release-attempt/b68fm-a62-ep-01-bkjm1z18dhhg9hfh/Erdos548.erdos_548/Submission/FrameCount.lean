import Submission.FrameMaps
import Submission.FrameTree
import Submission.FrameEdge

/-!
# The record bound

The count on a single oriented guest edge is `2m (n-1)!`. A leaf addition at `p`
retains every record with a front hit. To bound the other records, prune to a
guest edge incident to `p`, *using the back stream*. The front is unchanged in
this injection, so the two-vertex failure code charges at most `n!` records.
-/
namespace TreeFrames548
open SimpleGraph
noncomputable section

variable {V W : Type*} [DecidableEq V] [Fintype W] {T : SimpleGraph V} {G : SimpleGraph W}
    {o : W} {start s : Finset V}

private theorem Chain.subset (c : Chain T start s) : start ⊆ s := by
  induction c with
  | refl => exact fun _ h ↦ h
  | step _ _ ih => exact fun _ h ↦ Finset.mem_insert_of_mem (ih h)

/-- Shrink along an entire chain without using the front or moving seed images. -/
private theorem Chain.shrink (c : Chain T start s) :
    ∃ F : Frame T G o s ↪ Frame T G o start, ∀ f,
      (F f).front = f.front ∧ ∀ i ∈ start, (F f).img i = f.img i := by
  induction c with
  | refl => exact ⟨Function.Embedding.refl _, fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩⟩
  | step c a ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨(shrinkEmb a).trans F, fun f ↦ ⟨(hF (shrinkEmb a f)).1.trans (shrink_front a f), ?_⟩⟩
    intro i hi
    exact ((hF (shrinkEmb a f)).2 i hi).trans (shrink_image a f (c.subset hi))

private theorem failed_bound [Finite V] (ht : T.IsTree) {v p : V} (a : Attach T s v p) :
    Nat.card {f : Frame T G o s // ¬ Hit p f} ≤ (Fintype.card W).factorial := by
  obtain ⟨w, hw, hpw⟩ := a.old_neighbor
  have c := chain_from_edge ht a.connected a.parent_mem hw hpw
  obtain ⟨F,hF⟩ := c.shrink (G := G) (o := o)
  have : Finite (Frame T G o {p, w}) := edge_finite G o hpw
  let bad (f : {f : Frame T G o s // ¬ Hit p f}) : {f : Frame T G o {p,w} // ¬Hit p f} :=
    ⟨F f.val, by
      intro H
      apply f.property
      simpa only [Hit, (hF f.val).1, (hF f.val).2 p (Finset.mem_insert_self ..)] using H⟩
  have inj : Function.Injective bad := fun _ _ he ↦ Subtype.ext <| F.injective (congrArg Subtype.val he)
  exact (Nat.card_le_card_of_injective bad inj).trans (edge_bad_le G o hpw)

private theorem step_card [Finite V] (ht : T.IsTree) {v p : V} (a : Attach T s v p)
    [Finite (Frame T G o s)] [Finite (Frame T G o (insert v s))] :
    Nat.card (Frame T G o s) ≤ Nat.card (Frame T G o (insert v s)) + (Fintype.card W).factorial := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (Hit (T := T) (G := G) (o := o) (s := s) p)), Nat.card_sum]
  exact Nat.add_le_add (Nat.card_le_card_of_injective (growEmb a) (growEmb a).injective)
    (failed_bound ht a)

/-- The base count is at most the present count plus one full permutation budget for
    each vertex planted after the two endpoints of the initial edge. -/
theorem chain_card [Finite V] (ht : T.IsTree) {u w : V} (huw : T.Adj u w) (c : Chain T {u,w} s)
    (G : SimpleGraph W) (o : W) :
    Finite (Frame T G o s) ∧ (2 * G.edgeSet.ncard) * (Fintype.card W - 1).factorial ≤
      Nat.card (Frame T G o s) + (s.card - 2) * (Fintype.card W).factorial := by
  induction c with
  | refl => exact ⟨edge_finite G o huw, by rw [edge_card G o huw, Finset.card_pair huw.ne]; simp⟩
  | @step s v p c a ih =>
    have : Finite (Frame T G o s) := ih.1
    have hf : Finite (Frame T G o (insert v s)) := Finite.of_injective (shrinkEmb a) (shrinkEmb a).injective
    refine ⟨hf, ?_⟩
    have hc := Finset.card_le_card c.subset
    rw [Finset.card_pair huw.ne] at hc
    have hstep := step_card (G := G) (o := o) ht a
    rw [Finset.card_insert_of_notMem a.fresh, show s.card + 1 - 2 = s.card - 2 + 1 by omega, Nat.add_one_mul (s.card - 2)]
    omega

/-- The strict average-degree form for trees on at least two vertices. -/
theorem contained_of_surplus [Fintype V] (ht : T.IsTree) {k : ℕ}
    (horder : Fintype.card V = k + 1) (hk : 1 ≤ k) (o : W)
    (h : (k-1) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  have hbot : T ≠ ⊥ := by
    rintro rfl
    have := (connected_bot_iff.mp ht.connected).1
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton V›
    omega
  obtain ⟨u,w,huw⟩ := ne_bot_iff_exists_adj.mp hbot
  have hc : (T.induce ((Finset.univ : Finset V) : Set V)).Connected := by
    rw [Finset.coe_univ]
    exact (T.induceUnivIso.isTree_iff.mpr ht).connected
  have c := chain_from_edge ht hc (Finset.mem_univ u) (Finset.mem_univ w) huw
  obtain ⟨_, hbound⟩ := chain_card ht huw c G o
  rw [Finset.card_univ, horder] at hbound
  have hn : Fintype.card W = (Fintype.card W - 1) + 1 := by
    have : Nonempty W := ⟨o⟩
    have := Fintype.card_pos (α := W)
    omega
  have hfac : (Fintype.card W).factorial = Fintype.card W * (Fintype.card W - 1).factorial := by
    conv_lhs => rw [hn, Nat.factorial_succ]
    rw [← hn]
  have hcost := Nat.mul_lt_mul_of_pos_right h (Nat.factorial_pos (Fintype.card W-1))
  rw [Nat.mul_assoc (k-1), ← hfac] at hcost
  have hpos : 0 < Nat.card (Frame T G o Finset.univ) := by
    rw [show k+1-2=k-1 by omega] at hbound
    omega
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨⟨⟨f.img, fun {_ _} hadj ↦ f.map_adj _ (Finset.mem_univ _) _ (Finset.mem_univ _) hadj⟩,
    fun {x y} he ↦ f.injOn (Finset.mem_univ x) (Finset.mem_univ y) he⟩⟩

end
end TreeFrames548
