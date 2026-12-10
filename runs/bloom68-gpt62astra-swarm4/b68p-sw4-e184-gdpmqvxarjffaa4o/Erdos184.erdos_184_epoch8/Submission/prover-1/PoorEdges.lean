import Submission.CutDefs
import Submission.Kernel

/-!
# Poor edges of a finite partition

`richGraph P E w` joins distinct parts whose ordered cut has at least `w` edges.
`poor P E w` removes edges **between components** of this graph, not every edge of
an individually small cut. The chosen orientation `e.out` is only a representative:
`mk_mem_poor` tests either ordering of the endpoints. For a set `U` of used edges
internal to the parts, `nearSetup` supplies the residual packet facts, and `ledger`
accounts for every original edge with multiplicity one.
-/

namespace EG.PoorEdges
open Finset SimpleGraph

variable {V : Type*}

/-- The simple graph of a finite edge set. -/
abbrev graph (E : Finset (Sym2 V)) : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))

variable [DecidableEq V] {S : Finset V} (P : Finpartition S) (E : Finset (Sym2 V)) (w : ℕ)

/-- The graph on all finsets, with nonparts isolated. -/
def richGraph : SimpleGraph (Finset V) where
  Adj C D := C ∈ P.parts ∧ D ∈ P.parts ∧ C ≠ D ∧ w ≤ cut (graph E) C D
  symm.symm C D h := by
    have := (graph E).symm
    exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.trans_eq (Rel.card_interedges_comm C D)⟩
  loopless.irrefl _ h := h.2.2.1 rfl

instance : DecidableRel (richGraph P E w).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The subset of `E` crossing different rich components. -/
noncomputable def poor : Finset (Sym2 V) := by
  classical
  exact E.filter fun e => ¬ (richGraph P E w).Reachable (P.part e.out.1) (P.part e.out.2)

variable {P E w} {C D : Finset V} {x y : V} {e : Sym2 V}

@[simp] theorem richGraph_adj : (richGraph P E w).Adj C D ↔
    C ∈ P.parts ∧ D ∈ P.parts ∧ C ≠ D ∧ w ≤ cut (graph E) C D := Iff.rfl

theorem mem_poor : e ∈ poor P E w ↔ e ∈ E ∧
    ¬ (richGraph P E w).Reachable (P.part e.out.1) (P.part e.out.2) := by
  classical exact mem_filter

/-- Orientation-free test for an unordered pair given by its endpoints. -/
@[simp] theorem mk_mem_poor : s(x, y) ∈ poor P E w ↔ s(x, y) ∈ E ∧
    ¬ (richGraph P E w).Reachable (P.part x) (P.part y) := by
  rw [mem_poor]
  refine and_congr_right' (not_congr ?_)
  have hout : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := s(x, y).out_eq
  rcases Sym2.eq_iff.mp hout with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2]; exact reachable_comm

private theorem ne_of_not_reachable {α : Type*} {R : SimpleGraph α} {a b : α}
    (h : ¬ R.Reachable a b) : a ≠ b := by
  rintro rfl
  exact h .rfl

variable (P E w) in
theorem poor_subset : poor P E w ⊆ E := fun _ he => (mem_poor.mp he).1

variable (P E w) in
theorem poor_on (hOn : On S E) : On S (poor P E w) :=
  fun e he => hOn e (poor_subset P E w he)

theorem part_ne_of_mem_poor (h : s(x, y) ∈ poor P E w) : P.part x ≠ P.part y :=
  ne_of_not_reachable (mk_mem_poor.mp h).2

/-- Both ends of a poor edge really lie in parts, and those parts are different. -/
theorem poor_crosses (hOn : On S E) (he : e ∈ poor P E w) :
    P.part e.out.1 ∈ P.parts ∧ P.part e.out.2 ∈ P.parts ∧ P.part e.out.1 ≠ P.part e.out.2 := by
  have hs := (poor_on P E w hOn e he).2
  exact ⟨P.part_mem.mpr (hs _ (Sym2.out_fst_mem _)), P.part_mem.mpr (hs _ (Sym2.out_snd_mem _)),
    ne_of_not_reachable (mem_poor.mp he).2⟩

theorem mem_regular : e ∈ E \ poor P E w ↔ e ∈ E ∧
    (richGraph P E w).Reachable (P.part e.out.1) (P.part e.out.2) := by
  classical
  rw [mem_sdiff, mem_poor]
  tauto

/-- The regular edges are exactly those of `E` with reachable endpoint parts. -/
@[simp] theorem mk_mem_regular : s(x, y) ∈ E \ poor P E w ↔ s(x, y) ∈ E ∧
    (richGraph P E w).Reachable (P.part x) (P.part y) := by
  classical
  simp only [mem_sdiff, mk_mem_poor]
  tauto

private theorem reach_of_rich (h : (richGraph P E w).Adj C D) (hx : x ∈ C) (hy : y ∈ D) :
    (richGraph P E w).Reachable (P.part x) (P.part y) := by
  rw [P.part_eq_of_mem h.1 hx, P.part_eq_of_mem h.2.1 hy]
  exact h.reachable

theorem mem_regular_of_rich (h : (richGraph P E w).Adj C D) (hx : x ∈ C) (hy : y ∈ D)
    (he : s(x, y) ∈ E) : s(x, y) ∈ E \ poor P E w :=
  mk_mem_regular.mpr ⟨he, reach_of_rich h hx hy⟩

theorem cut_lt_of_not_reachable (hC : C ∈ P.parts) (hD : D ∈ P.parts)
    (hn : ¬ (richGraph P E w).Reachable C D) : cut (graph E) C D < w := by
  exact lt_of_not_ge fun h => hn (richGraph_adj.mpr ⟨hC, hD, ne_of_not_reachable hn, h⟩).reachable

variable (P E w) in
/-- Label each poor edge by the **ordered** pair of parts of `e.out`. Each fiber injects
into one cut of size less than `w`, and there are at most `P.parts.card ^ 2` labels. -/
theorem card_poor_le (hOn : On S E) : (poor P E w).card ≤ P.parts.card ^ 2 * w := by
  classical
  let tag (e : Sym2 V) := (P.part e.out.1, P.part e.out.2)
  let T := (P.parts ×ˢ P.parts).filter fun p => ¬ (richGraph P E w).Reachable p.1 p.2
  have maps (e : Sym2 V) (he : e ∈ poor P E w) : tag e ∈ T := by
    obtain ⟨hC, hD, _⟩ := poor_crosses hOn he
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hC, hD⟩, (mem_poor.mp he).2⟩
  have fiber (p : Finset V × Finset V) (hp : p ∈ T) :
      ((poor P E w).filter fun e => tag e = p).card ≤ w := by
    obtain ⟨ht, hn⟩ := mem_filter.mp hp
    obtain ⟨hC, hD⟩ := mem_product.mp ht
    apply le_trans _ (cut_lt_of_not_reachable hC hD hn).le
    apply card_le_card_of_injOn (fun e : Sym2 V => e.out)
    · intro e hf
      obtain ⟨he, htag⟩ := mem_filter.mp hf
      have heE := (mem_poor.mp he).1
      have hxy : s(e.out.1, e.out.2) = e := e.out_eq
      exact Rel.mem_interedges_iff.mpr
        ⟨(P.part_eq_iff_mem hC).mp (congrArg Prod.fst htag),
         (P.part_eq_iff_mem hD).mp (congrArg Prod.snd htag),
         (fromEdgeSet_adj _).mpr ⟨hxy.symm ▸ heE,
           fun eq => (hOn e heE).1 (hxy ▸ Sym2.mk_isDiag_iff.mpr eq)⟩⟩
    · intro e _ f _ hef
      exact e.out_eq.symm.trans ((congrArg (Quot.mk _) hef).trans f.out_eq)
  calc
    _ ≤ w * T.card := card_le_mul_card_image_of_maps_to maps w fiber
    _ ≤ w * (P.parts ×ˢ P.parts).card := Nat.mul_le_mul_left _ (card_filter_le ..)
    _ = P.parts.card ^ 2 * w := by rw [card_product, pow_two, Nat.mul_comm w]

variable {U : Finset (Sym2 V)}

variable (P U) in
/-- Both endpoints of each used edge lie in a single part (which may depend on the edge). -/
def WithinParts : Prop := ∀ e ∈ U, ∃ C ∈ P.parts, e.toFinset ⊆ C

theorem part_eq_of_mem_used (hi : WithinParts P U) (he : s(x, y) ∈ U) : P.part x = P.part y := by
  obtain ⟨A, hA, hsub⟩ := hi _ he
  exact (P.part_eq_of_mem hA (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)))).trans
    (P.part_eq_of_mem hA (hsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..)))).symm

theorem poor_disjoint_used (hi : WithinParts P U) : Disjoint (poor P E w) U := by
  refine disjoint_left.mpr fun e => ?_
  exact e.ind fun _ _ he hu => part_ne_of_mem_poor he (part_eq_of_mem_used hi hu)

variable (P E w U) in
/-- The residual data after paying for all poor edges and the used internal edges. -/
noncomputable def residual : Finset (Sym2 V) := E \ (poor P E w ∪ U)

variable (P E w U) in
theorem residual_subset : residual P E w U ⊆ E := sdiff_subset

@[simp] theorem mk_mem_residual : s(x, y) ∈ residual P E w U ↔ s(x, y) ∈ E ∧
    (richGraph P E w).Reachable (P.part x) (P.part y) ∧ s(x, y) ∉ U := by
  classical
  simp only [residual, mem_sdiff, mem_union, mk_mem_poor]
  tauto

theorem adj_residual_iff : (graph (residual P E w U)).Adj x y ↔ (graph E).Adj x y ∧
    (richGraph P E w).Reachable (P.part x) (P.part y) ∧ s(x, y) ∉ U := by
  simp only [graph, fromEdgeSet_adj, mem_coe, mk_mem_residual]
  tauto

theorem reachable_of_adj_residual (h : (graph (residual P E w U)).Adj x y) :
    (richGraph P E w).Reachable (P.part x) (P.part y) := (adj_residual_iff.mp h).2.1

/-- Deleting internal used edges cannot change *any* adjacency across a rich pair. -/
theorem adj_iff_of_rich (hi : WithinParts P U) (h : (richGraph P E w).Adj C D)
    (hx : x ∈ C) (hy : y ∈ D) : (graph (residual P E w U)).Adj x y ↔ (graph E).Adj x y := by
  refine ⟨fun he => (adj_residual_iff.mp he).1,
    fun he => adj_residual_iff.mpr ⟨he, reach_of_rich h hx hy, fun hu => ?_⟩⟩
  have heq := part_eq_of_mem_used hi hu
  rw [P.part_eq_of_mem h.1 hx, P.part_eq_of_mem h.2.1 hy] at heq
  exact h.2.2.1 heq

/-- In particular the ordered cut is unchanged, not merely bounded below by `w`. -/
theorem cut_residual_eq (hi : WithinParts P U) (h : (richGraph P E w).Adj C D) :
    cut (graph (residual P E w U)) C D = cut (graph E) C D := by
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [Rel.mk_mem_interedges_iff]
  exact and_congr_right fun hx => and_congr_right fun hy => adj_iff_of_rich hi h hx hy

/-- Within a part, the only possible losses are the explicitly used edges. -/
theorem keep_inside (hC : C ∈ P.parts) (hx : x ∈ C) (hy : y ∈ C) (he : (graph E).Adj x y)
    (hu : s(x, y) ∉ U) : (graph (residual P E w U)).Adj x y := by
  refine adj_residual_iff.mpr ⟨he, ?_, hu⟩
  rw [P.part_eq_of_mem hC hx, P.part_eq_of_mem hC hy]

/-- The paid portion in exactly the form needed to rewrite a `Part` certificate. -/
theorem removed_val (hU : U ⊆ E) (hi : WithinParts P U) :
    (E \ residual P E w U).val = (poor P E w).val + U.val := by
  rw [residual, Finset.sdiff_sdiff_eq_self (union_subset (poor_subset P E w) hU)]
  exact congrArg Finset.val (disjUnion_eq_union _ _ (poor_disjoint_used hi)).symm

theorem ledger (hU : U ⊆ E) (hi : WithinParts P U) :
    E.val = ((poor P E w).val + U.val) + (residual P E w U).val := by
  rw [← removed_val hU hi, sdiff_val]
  exact (tsub_add_cancel_of_le (val_le_iff.mpr (residual_subset P E w U))).symm

variable (P E w U)

/-- Near-setup interface. `paid_eq` transports the payment for `poor` and `U`;
`keep` is the pointwise premise for transferring cut density. The other fields
are the subset, graph and reachability facts for the resulting data packet. -/
structure NearSetup : Prop where
  sub : residual P E w U ⊆ E
  paid_eq : (E \ residual P E w U).val = (poor P E w).val + U.val
  parts : ∀ {C D}, (richGraph P E w).Adj C D → C ∈ P.parts ∧ D ∈ P.parts
  rich : ∀ {C D}, (richGraph P E w).Adj C D → w ≤ cut (graph (residual P E w U)) C D
  connected : ∀ {x y}, s(x, y) ∈ residual P E w U →
    (richGraph P E w).Reachable (P.part x) (P.part y)
  keep : ∀ C ∈ P.parts, ∀ x ∈ C, ∀ y ∈ C,
    (graph E).Adj x y → s(x, y) ∉ U → (graph (residual P E w U)).Adj x y

theorem nearSetup (hU : U ⊆ E) (hi : WithinParts P U) : NearSetup P E w U where
  sub := residual_subset P E w U
  paid_eq := removed_val hU hi
  parts h := ⟨h.1, h.2.1⟩
  rich h := h.2.2.2.trans_eq (cut_residual_eq hi h).symm
  connected he := (mk_mem_residual.mp he).2.1
  keep _ hC _ hx _ hy := keep_inside hC hx hy

/-- Version taking the edge and region certificate returned by a router indexed by `↥P.parts`. -/
theorem nearSetup_of_routed
    (hused : ∀ e ∈ U, e ∈ (graph E).edgeSet ∧ ∃ c : ↥P.parts, e.toFinset ⊆ c.val) :
    NearSetup P E w U := by
  apply nearSetup
  · intro e he
    have h := (hused e he).1
    rw [graph, edgeSet_fromEdgeSet] at h
    exact h.1
  · intro e he
    obtain ⟨c, hc⟩ := (hused e he).2
    exact ⟨c.val, c.property, hc⟩

end EG.PoorEdges
