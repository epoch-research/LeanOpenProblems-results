import Submission.OddBush
import Submission.OddChildren
import Submission.OddKernel
import Submission.OddStep

/-!
# Inputs to the subcritical bush

Decode the *simultaneous* reservoir suffixes (including when there are no retained
layers), and label one continuing child star and the requested naked singletons.
The small side for child selection is `I.smallEnds v`, not the ambient two-sphere.
-/

namespace Erdos571.OddSubcritical
open Finset Function OddBush
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {rel : V → V → Prop} {h d t q θ η K : ℕ}
  {w v : V} {A W S Y : Finset V} {I : OddKernel.Rows G .two h rel}

open Classical in
/-- The whole path at the pivot is an actual suffix in the witness table, the
*same* one for every retained parent. The taboo here is the reservoir taboo. -/
structure CommonRow (I : OddKernel.Rows G .two h rel) (w : V) (W S : Finset V) (v : V)
    (p : SP.Path G h) : Prop where
  start : p.start = v
  occurs : (p.val : OddKernel.Tail V h) ∈ I.tailsAt v
  safe : Disjoint (OddKernel.foot w p.val) (W ∪ S)
  shared : ∀ a ∈ S, ((w,a),(p.val : OddKernel.Tail V h)) ∈ I.paths

/-- Pick a finite family of actual common rows on any thinned tip set. Picking
one per endpoint does not cost any density: their last coordinates distinguish them. -/
theorem common_rows (H : OddKernel.Reservoir I w A W S v Y d t θ η) {Z : Finset V} (sub : Z ⊆ Y) :
    ∃ P : Finset (SP.Path G h), #P = #Z ∧ ∀ p ∈ P, CommonRow I w W S v p ∧ p.finish ∈ Z := by
  classical
  have pick (y : Z) : ∃ p : SP.Path G h, CommonRow I w W S v p ∧ p.finish = y.val := by
    obtain ⟨f, hf, tip, safe, shared⟩ := H.common_tail y (sub y.property)
    obtain ⟨hf', root⟩ := mem_filter.mp hf
    obtain ⟨b, hb, e⟩ := mem_image.mp hf'
    have inj : Injective f := e ▸ I.tail_inj b hb
    have adj : ∀ i : Fin h, G.Adj (f i.castSucc) (f i.succ) := e ▸ I.tail_adj b hb
    exact ⟨⟨⟨f,inj⟩,adj⟩, ⟨root,hf,safe,shared⟩, tip⟩
  choose p cert tip using pick
  have inj : Injective p := fun a b eq ↦ Subtype.ext ((tip a).symm.trans ((congrArg SP.Path.finish eq).trans (tip b)))
  refine ⟨Z.attach.image p, by rw [card_image_of_injective _ inj, card_attach], ?_⟩
  intro z hz
  obtain ⟨a, _, rfl⟩ := mem_image.mp hz
  exact ⟨cert a, (tip a).symm ▸ a.property⟩

/-- Requests at L, in order: one true tooth with `t` private representatives,
then `q` naked terminals. -/
def requests (t q : ℕ) : List (Option ℕ) := some t :: List.replicate q none

/-- Reciprocal density of the common tips *after all children* are chosen. -/
def tipDen (K θ η t q : ℕ) := η * OddChildren.groupDen K θ (requests t q)

/-- Scale sufficient for the child choices with an old taboo of size `b`. The
selector itself additionally excludes the pivot. -/
def childThreshold (K θ t q b : ℕ) := 2 * OddChildren.loss K θ * (b + OddChildren.slots (requests t q) + 2) + 1

abbrev LeftPlace (t q : ℕ) := Fin (t+1) ⊕ Fin q

open Classical in
/-- Indexed whole left label set, including its true tooth; the auxiliary
first neighbors used to select singletons are not target labels. -/
structure LeftSelection (I : OddKernel.Rows G .two h rel) (v : V) (U Z : Finset V) (t q : ℕ) where
  lab : LeftPlace t q ↪ V
  fresh : ∀ i, lab i ∉ insert v U
  tooth : G.Adj v (lab (.inl 0))
  adjacent : ∀ i : Fin t, G.Adj (lab (.inl 0)) (lab (.inl i.succ))
  small_rep : ∀ i : Fin t, lab (.inl i.succ) ∈ I.smallEnds v
  small_leaf : ∀ a, lab (.inr a) ∈ I.smallEnds v
  red_rep : ∀ (i : Fin t) y, y ∈ Z → rel (lab (.inl i.succ)) y
  red_leaf : ∀ a y, y ∈ Z → rel (lab (.inr a)) y

open Classical in
private theorem label_box {U Z : Finset V} {gs : List (OddChildren.Child V)} {key : V → V}
    [Fintype V]
    (C : OddChildren.Box (I.smallEnds v) (G.neighborFinset v) Y (insert v U) key rel (requests t q) gs Z)
    (edges : OddChildren.Stems G v gs) : Nonempty (LeftSelection I v U Z t q) := by
  classical
  let n := requests t q
  let head : Fin n.length := ⟨0,Nat.zero_lt_succ _⟩
  let idx (a : Fin q) : Fin n.length := ⟨a.val+1, by simp [n,requests]⟩
  have first : OddChildren.Fits _ _ _ (some t) (C.child head) := C.child_fit head
  have last (a : Fin q) : OddChildren.Fits (I.smallEnds v) (G.neighborFinset v) key none (C.child (idx a)) := by
    simpa [idx, n, requests, List.get_eq_getElem] using C.child_fit (idx a)
  obtain ⟨b, _, hb, outside, count, _⟩ := first.grouped
  let rep := OddChildren.enumerate count
  have rep_mem (i) : rep i ∈ (C.child head).reps := OddChildren.enumerate_mem _ _
  let star := Fin.Embedding.cons rep (a := b) (by rintro ⟨i,rfl⟩; exact outside (rep_mem i))
  have inStar (i) : star i ∈ (C.child head).foot := by
    cases i using Fin.cases with
    | zero => exact OddChildren.Child.anchor_mem_foot hb
    | succ i => exact (C.child head).reps_sub_foot (rep_mem i)
  have one (a : Fin q) : ∃ x, x ∈ (C.child (idx a)).reps := by
    obtain ⟨_, x, _, he⟩ := (last a).naked
    exact ⟨x, he ▸ mem_singleton_self x⟩
  choose x hx using one
  have inLeaf (a) := (C.child (idx a)).reps_sub_foot (hx a)
  have injIdx : Injective idx := fun a b eq ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val eq))
  have leaf_inj : Injective x := by
    intro a b eq; by_contra ne
    exact disjoint_iff_ne.mp (C.child_disjoint (injIdx.ne ne)) _ (inLeaf a) _ (inLeaf b) eq
  have sep (i a) : star i ≠ x a := disjoint_iff_ne.mp
    (C.child_disjoint (show head ≠ idx a from fun eq ↦ Nat.zero_ne_add_one _ (congrArg Fin.val eq)))
    _ (inStar i) _ (inLeaf a)
  let lab : LeftPlace t q ↪ V := ⟨Sum.elim star x, star.injective.sumElim leaf_inj sep⟩
  have safe (j) := disjoint_union_right.mp (C.avoids _ (C.child_mem j)) |>.1
  have adj := edges _ (C.child_mem head) b hb
  refine ⟨{ lab := lab, fresh := ?_, tooth := adj.1, adjacent := fun i ↦ adj.2 _ (rep_mem i),
            small_rep := fun i ↦ first.subset (rep_mem i), small_leaf := fun a ↦ (last a).subset (hx a),
            red_rep := fun i ↦ C.red _ (C.child_mem head) _ (rep_mem i),
            red_leaf := fun a ↦ C.red _ (C.child_mem (idx a)) _ (hx a) }⟩
  rintro (i|a)
  · exact disjoint_left.mp (safe head) (inStar i)
  · exact disjoint_left.mp (safe (idx a)) (inLeaf a)

open Classical in
/-- Select children from the **oriented** actual small ends. No hypotheses on
an auxiliary relation, keyed degree bounds, or a second rich shore. -/
theorem select_left [Fintype V] (H : OddKernel.Reservoir I w A W S v Y d t θ η)
    (degree : ∀ x, G.degree x ≤ K*d) (U : Finset V) {b : ℕ} (bound : #U ≤ b)
    (large : childThreshold K θ t q b ≤ d) :
    ∃ Z ⊆ Y, d^h ≤ tipDen K θ η t q * #Z ∧ Nonempty (LeftSelection I v U Z t q) := by
  classical
  have hK : 0 < K := Nat.pos_of_mul_pos_right ((show 0 < #(G.neighborFinset w) from
    card_pos.mpr ⟨v, (G.mem_neighborFinset _ _).mpr H.location⟩).trans_le (degree w))
  have witness (x) (hx : x ∈ I.smallEnds v) : ∃ b, G.Adj v b ∧ G.Adj b x := by
    obtain ⟨_, b, e, adj, _⟩ := I.small_spec hx
    exact ⟨b,SimpleGraph.Adj.symm e,adj⟩
  obtain ⟨key, first⟩ := OddChildren.assign_keys v (I.smallEnds v) _ witness
  have room : 2 * OddChildren.loss K θ * (#U + OddChildren.slots (requests t q) + 2) < d := by
    apply lt_of_le_of_lt _ (Nat.lt_of_succ_le large); gcongr
  obtain ⟨gs, Z, box, edges, frac⟩ := OddChildren.select_children G v (I.smallEnds v) Y U key rel
    (requests t q) hK room H.size (degree v) (fun x hx ↦ ⟨(first x hx).1,(first x hx).2,degree _⟩)
    (fun _ hy ↦ H.red_degree hy)
  exact ⟨Z,box.tips,frac,label_box box edges⟩

end
end Erdos571.OddSubcritical
