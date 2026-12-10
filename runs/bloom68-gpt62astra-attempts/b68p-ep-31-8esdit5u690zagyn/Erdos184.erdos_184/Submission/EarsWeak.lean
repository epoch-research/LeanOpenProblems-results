import Submission.EarsRows

/-! # Weak edges: pay high–high edges, keep low–low edges, pair high–low edges

This construction takes an *arbitrary* distinguished high set `H`. It does
not use the cut or degree guarantees of the partition. The two kinds of path
have different labels: `Sum.inl` for a `(high middle, cluster, pair number)`
ear, `Sum.inr` for an actual low–low edge of `F`.
-/

open Finset SimpleGraph

noncomputable section
namespace EG184.Ears.Weak

variable {V : Type*} [Fintype V] (F : SimpleGraph V) {W : Finset V} (P : SchedulePart W) (H : Finset V)

open Classical in
/-- Ambient edges with both ends in the specified set. -/
def insideEdges (S : Finset V) : Finset (Sym2 V) :=
  F.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

@[simp] theorem mk_mem_insideEdges {S : Finset V} {x y : V} :
    s(x, y) ∈ insideEdges F S ↔ F.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  classical
  constructor
  · intro he
    obtain ⟨ha, h⟩ := mem_filter.mp he
    exact ⟨mem_edgeFinset.mp ha, h x (Sym2.mem_mk_left ..), h y (Sym2.mem_mk_right ..)⟩
  · rintro ⟨ha, hx, hy⟩
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr ha, fun v hv =>
      (Sym2.mem_iff.mp hv).elim (fun e => e ▸ hx) (fun e => e ▸ hy)⟩

open Classical in
theorem insideEdges_le (S : Finset V) : (insideEdges F S).card ≤ S.card ^ 2 := calc
  _ ≤ (S ×ˢ S).card := by
    apply card_le_card_of_injOn (fun e : Sym2 V => e.out)
    · intro e he
      exact mem_product.mpr ⟨(mem_filter.mp he).2 _ e.out_fst_mem, (mem_filter.mp he).2 _ e.out_snd_mem⟩
    · intro e _ f _ hef
      calc
        e = s(e.out.1, e.out.2) := e.out_eq.symm
        _ = s(f.out.1, f.out.2) := congrArg (fun p : V × V => s(p.1, p.2)) hef
        _ = f := f.out_eq
  _ = _ := by rw [card_product, pow_two]

open Classical in
/-- Arbitrarily orient a single actual edge of `F`. -/
theorem out_adj {e : Sym2 V} (he : e ∈ F.edgeFinset) : F.Adj e.out.1 e.out.2 := by
  change s(e.out.1, e.out.2) ∈ F.edgeSet
  rw [show s(e.out.1, e.out.2) = e from e.out_eq]
  exact mem_edgeFinset.mp he

open Classical in
def edgePath (e : Sym2 V) (he : e ∈ F.edgeFinset) : PathPiece F :=
  ⟨_, _, (out_adj F he).toWalk, (out_adj F he).isPath_toWalk⟩

open Classical in
@[simp] theorem mem_edgePath {e f : Sym2 V} (he : e ∈ F.edgeFinset) :
    f ∈ (edgePath F e he).edgeFinset ↔ f = e := by
  change f ∈ [s(e.out.1, e.out.2)] ↔ f = e
  rw [show s(e.out.1, e.out.2) = e from e.out_eq, List.mem_singleton]

open Classical in
/-- One separate row per high vertex **and** endpoint cluster. -/
def rows : Rows F (↥H × ↥P.parts) where
  mid b := b.1.val
  nbr b := (F.neighborFinset b.1.val ∩ b.2.val) \ H
  adj _ _ hx := (F.mem_neighborFinset ..).mp (mem_inter.mp (mem_sdiff.mp hx).1).1
  uniqueRow := by
    intro b c x z hx hz he
    obtain ⟨hx', hxH⟩ := mem_sdiff.mp hx
    obtain ⟨hz', hzH⟩ := mem_sdiff.mp hz
    rcases Sym2.eq_iff.mp he with h | h
    · exact Prod.ext (Subtype.ext h.1) (Subtype.ext (P.eq_of_mem_parts b.2.property c.2.property
        (mem_inter.mp hx').2 (h.2 ▸ (mem_inter.mp hz').2)))
    · exact (hzH (h.1 ▸ b.1.property)).elim

open Classical in
abbrev LowEdge := ↥(insideEdges F Hᶜ)
open Classical in
abbrev Label := (rows F P H).Label ⊕ LowEdge F H

open Classical in
def lowPath (e : LowEdge F H) : PathPiece F := edgePath F e.val (mem_filter.mp e.property).1

open Classical in
@[simp] theorem mem_lowPath {e : LowEdge F H} {f : Sym2 V} :
    f ∈ (lowPath F H e).edgeFinset ↔ f = e.val := mem_edgePath ..

open Classical in
theorem lowPath_adj (e : LowEdge F H) : F.Adj (lowPath F H e).src (lowPath F H e).dst :=
  out_adj F (mem_filter.mp e.property).1

open Classical in
theorem lowPath_ends (e : LowEdge F H) : (lowPath F H e).src ∉ H ∧ (lowPath F H e).dst ∉ H :=
  ⟨mem_compl.mp ((mem_filter.mp e.property).2 _ e.val.out_fst_mem),
   mem_compl.mp ((mem_filter.mp e.property).2 _ e.val.out_snd_mem)⟩

open Classical in
/-- The one-edge subfamily can be used on its own, independently of `P`. -/
def lowFamily : Family F (LowEdge F H) where
  piece := lowPath F H
  nontriv e := (lowPath_adj F H e).ne
  short _ := (by decide : 1 ≤ 2)
  disjoint e f hne := Finset.disjoint_left.mpr fun {g} he hf => hne (Subtype.ext
    (((mem_lowPath F H).mp he).symm.trans ((mem_lowPath F H).mp hf)))

open Classical in
theorem low_visits_le {d : ℕ} (hd : ∀ v ∉ H, F.degree v ≤ d) (v : V) :
    visits (lowPath F H) v ≤ d := by
  by_cases hv : v ∈ H
  · have no_visit (e : LowEdge F H) : v ∉ (lowPath F H e).walk.support := by
      change v ∉ [(lowPath F H e).src, (lowPath F H e).dst]
      simp [show v ≠ (lowPath F H e).src from fun h => (lowPath_ends F H e).1 (h ▸ hv),
            show v ≠ (lowPath F H e).dst from fun h => (lowPath_ends F H e).2 (h ▸ hv)]
    simp [visits, no_visit]
  · exact ((lowFamily F H).visits_le v).trans (hd v hv)

open Classical in
theorem ear_tip (i : (rows F P H).Label) (k : Fin 2) :
    (rows F P H).tip i k ∈ i.1.2.val ∧ (rows F P H).tip i k ∉ H :=
  let h := mem_sdiff.mp ((rows F P H).tip_mem i k)
  ⟨(mem_inter.mp h.1).2, h.2⟩

private theorem ear_low_disjoint (i : (rows F P H).Label) (e : LowEdge F H) :
    Disjoint ((rows F P H).path i).edgeFinset (lowPath F H e).edgeFinset := by
  classical
  apply Finset.disjoint_left.mpr
  intro f hf hf'
  obtain ⟨k, rfl⟩ := (rows F P H).mem_path_edges.mp hf
  have h : s((rows F P H).mid i.1, (rows F P H).tip i k) = e.val := (mem_lowPath ..).mp hf'
  have hm : i.1.1.val ∈ e.val := h ▸ Sym2.mem_mk_left _ _
  exact mem_compl.mp ((mem_filter.mp e.property).2 _ hm) i.1.1.property

open Classical in
/-- All schedulable pieces, in the original graph (no lifting of walks required). -/
def family : Family F (Label F P H) where
  piece := Sum.elim (rows F P H).path (lowPath F H)
  nontriv := by
    rintro (i | e)
    · exact (rows F P H).tips_ne i
    · exact (lowPath_adj F H e).ne
  short := by
    rintro (i | e)
    · exact ((rows F P H).length_path i).le
    · exact (by decide : 1 ≤ 2)
  disjoint := by
    rintro (i | e) (j | f) hne
    · exact (rows F P H).disjoint (fun h => hne (congrArg Sum.inl h))
    · exact ear_low_disjoint F P H i f
    · exact (ear_low_disjoint F P H j e).symm
    · exact (lowFamily F H).disjoint (fun h => hne (congrArg Sum.inr h))

theorem ear_length (i : (rows F P H).Label) : ((family F P H).piece (.inl i)).walk.length = 2 := rfl

open Classical in
theorem low_length (e : LowEdge F H) : ((family F P H).piece (.inr e)).walk.length = 1 := rfl

theorem ends_low (i : Label F P H) : ((family F P H).piece i).src ∉ H ∧
    ((family F P H).piece i).dst ∉ H := by
  cases i with
  | inl i => exact ⟨(ear_tip F P H i 0).2, (ear_tip F P H i 1).2⟩
  | inr e => exact lowPath_ends F H e

theorem ends (hW : F.support ⊆ (W : Set V)) (i : Label F P H) :
    ((family F P H).piece i).src ∈ W ∧ ((family F P H).piece i).dst ∈ W := by
  classical
  cases i with
  | inl i => exact ⟨P.subset i.1.2.property (ear_tip F P H i 0).1,
      P.subset i.1.2.property (ear_tip F P H i 1).1⟩
  | inr e => exact ⟨hW (lowPath_adj F H e).mem_support_left, hW (lowPath_adj F H e).mem_support_right⟩

/-- All low–low edges appear as paths of length one, not paid leftovers. -/
theorem low_covered (e : LowEdge F H) : e.val ∈ ((family F P H).piece (.inr e)).edgeFinset :=
  (mem_lowPath ..).mpr rfl

/-- If a high–low edge was not paired, it belongs to the possible singleton of
its own `(middle, endpoint cluster)` row. -/
theorem highLow_spare {y x : V} (hy : y ∈ H) (hx : x ∉ H) (ha : F.Adj y x) (hxW : x ∈ W)
    (hm : s(y, x) ∈ missed (family F P H).piece) :
    s(y, x) ∈ (rows F P H).spare (⟨y, hy⟩, partOf P x hxW) := by
  classical
  let b : ↥H × ↥P.parts := (⟨y, hy⟩, partOf P x hxW)
  have hx' : x ∈ (rows F P H).nbr b := mem_sdiff.mpr ⟨mem_inter.mpr
    ⟨(F.mem_neighborFinset ..).mpr ha, P.mem_part hxW⟩, hx⟩
  exact ((rows F P H).covered_or_spare b hx').resolve_left fun ⟨i, hi⟩ => (mem_missed.mp hm).2 (.inl i) hi

open Classical in
theorem missed_subset (hW : F.support ⊆ (W : Set V)) :
    missed (family F P H).piece ⊆ insideEdges F H ∪ (rows F P H).spares := by
  intro e hm
  induction e using Sym2.ind with
  | h x y =>
    have ha : F.Adj x y := mem_edgeFinset.mp (mem_missed.mp hm).1
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H
    · exact mem_union_left _ ((mk_mem_insideEdges F).mpr ⟨ha, hx, hy⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_, mem_univ _,
        highLow_spare F P H hx hy ha (hW ha.mem_support_right) hm⟩)
    · rw [Sym2.eq_swap (a := x) (b := y)] at hm ⊢
      exact mem_union_right _ (mem_biUnion.mpr ⟨_, mem_univ _,
        highLow_spare F P H hy hx ha.symm (hW ha.mem_support_left) hm⟩)
    · let f : LowEdge F H := ⟨s(x, y), (mk_mem_insideEdges F).mpr
        ⟨ha, mem_compl.mpr hx, mem_compl.mpr hy⟩⟩
      exact ((mem_missed.mp hm).2 (.inr f) (low_covered F P H f)).elim

open Classical in
/-- High–high edges are paid as singletons, not used by an ear or a low–low path. -/
theorem highHigh_missed : insideEdges F H ⊆ missed (family F P H).piece := by
  intro e he
  obtain ⟨heF, hall⟩ := mem_filter.mp he
  refine mem_missed.mpr ⟨heF, ?_⟩
  rintro (i | f) hi
  · obtain ⟨k, rfl⟩ := (rows F P H).mem_path_edges.mp hi
    exact (ear_tip F P H i k).2 (hall _ (Sym2.mem_mk_right ..))
  · obtain rfl : e = f.val := (mem_lowPath ..).mp hi
    exact (lowPath_ends F H f).1 (hall _ f.val.out_fst_mem)

open Classical in
theorem spares_le : (rows F P H).spares.card ≤ H.card * P.parts.card := by
  simpa using (rows F P H).spares_le

open Classical in
theorem missed_highLow_le (hW : F.support ⊆ (W : Set V)) :
    (missed (family F P H).piece \ insideEdges F H).card ≤ H.card * P.parts.card := by
  apply (card_le_card ?_).trans (spares_le F P H)
  intro e he
  obtain ⟨hm, hn⟩ := mem_sdiff.mp he
  exact (mem_union.mp (missed_subset F P H hW hm)).resolve_left hn

open Classical in
theorem initialSingles_le (hW : F.support ⊆ (W : Set V)) :
    Schedule.initialSingles (family F P H).piece ≤ H.card ^ 2 + H.card * P.parts.card := calc
  (missed _).card ≤ _ := card_le_card (missed_subset F P H hW)
  _ ≤ _ := card_union_le ..
  _ ≤ _ := Nat.add_le_add (insideEdges_le F H) (spares_le F P H)

theorem card_le_edges [Fintype F.edgeSet] : Fintype.card (Label F P H) ≤ F.edgeFinset.card := (family F P H).card_le_edges

end EG184.Ears.Weak
