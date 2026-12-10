import Submission.EndRotation

/-! Finite path families and insertion along a trail. A balance equation tracks
the unique temporary endpoint deficit, so closing the trail restores all ends. -/
namespace EG184.EndRot

variable {V : Type*} [DecidableEq V]

private lemma list_path {l : List V} (hn : l.Nodup) (hl : 2 ≤ l.length) :
    ∃ p : Path V, p.edges = (edgeBag l).toFinset ∧ p.ends = (tips l).toFinset ∧ (tips l).card = 2 := by
  cases l with
  | nil => simp at hl
  | cons a r =>
    rcases r.eq_nil_or_concat' with rfl | ⟨mid, b, rfl⟩
    · simp at hl
    · refine ⟨⟨a, mid, b, hn⟩, rfl, ?_, ?_⟩ <;>
        simp [Path.ends, tips, slot, List.getLast?_cons]

/-- Convert a packing without repeated edges or endpoint incidences to the
model's finset of `Path`s. In particular its size is at most half the end count. -/
theorem Pack.toFamily {E : Multiset (Sym2 V)} {D : Multiset V} (p : Pack E D) (he : E.Nodup) (hd : D.Nodup) :
    ∃ F : Finset (Path V), F.biUnion Path.edges = E.toFinset ∧ F.biUnion Path.ends = D.toFinset ∧
      (F : Set (Path V)).PairwiseDisjoint Path.edges ∧ (F : Set (Path V)).PairwiseDisjoint Path.ends ∧
      2 * F.card ≤ D.card := by
  classical
  induction p with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp, by simp⟩
  | @cons l hl hn E D _ ih =>
    obtain ⟨-, he', hdis⟩ := Multiset.nodup_add.mp he
    obtain ⟨-, hd', htip⟩ := Multiset.nodup_add.mp hd
    obtain ⟨F, hEF, hDF, hPF, hTF, hcard⟩ := ih he' hd'
    obtain ⟨p, hpe, hpt, htwo⟩ := list_path hl hn
    refine ⟨insert p F, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hpe, hEF, Multiset.toFinset_add]
    · simp [hpt, hDF, Multiset.toFinset_add]
    · rw [Finset.coe_insert]; apply hPF.insert
      intro q hq _; rw [hpe]; apply (Multiset.disjoint_toFinset.mpr hdis).mono_right
      rw [← hEF]; exact fun _ h => Finset.mem_biUnion.mpr ⟨q, hq, h⟩
    · rw [Finset.coe_insert]; apply hTF.insert
      intro q hq _; rw [hpt]; apply (Multiset.disjoint_toFinset.mpr htip).mono_right
      rw [← hDF]; exact fun _ h => Finset.mem_biUnion.mpr ⟨q, hq, h⟩
    · have := Finset.card_insert_le p F
      rw [Multiset.card_add, htwo]; omega

@[simp] lemma verts_insert_pair (a b : V) (H : Edges V) :
    verts (insert s(a,b) H) = insert a (insert b (verts H)) := by simp [verts, Sym2.toFinset_mk_eq]

lemma left_mem_verts {a b : V} {H : Edges V} (h : s(a,b) ∈ H) : a ∈ verts H :=
  mem_verts.mpr ⟨_, h, Sym2.mem_mk_left ..⟩
lemma right_mem_verts {a b : V} {H : Edges V} (h : s(a,b) ∈ H) : b ∈ verts H :=
  mem_verts.mpr ⟨_, h, Sym2.mem_mk_right ..⟩

omit [DecidableEq V] in
lemma ne_of_simple {a b : V} {E : Edges V} (hs : Simple E) (h : s(a,b) ∈ E) : a ≠ b :=
  fun e => hs _ h (Sym2.mk_isDiag_iff.mpr e)

lemma val_insert_fresh {W : Type*} [DecidableEq W] {w : W} {S : Finset W} (h : w ∉ S) :
    (insert w S).val = {w} + S.val := by rw [Finset.insert_val_of_notMem h, Multiset.singleton_add]

/-- The graph of the edges in `R` having both ends in `B`. -/
def onBlock (R : Edges V) (B : Finset V) (hs : Simple R) : SimpleGraph B where
  Adj a b := s((a:V),(b:V)) ∈ R
  symm := ⟨fun _ _ h => Sym2.eq_swap ▸ h⟩
  loopless := ⟨fun _ h => ne_of_simple hs h rfl⟩

omit [DecidableEq V] in
private lemma end_available {B : Finset V} {D : Multiset V} {u v w : V}
    (hbal : D + {u} = B.val + {w}) (hv : v ∈ B) (hvu : v ≠ u) : v ∈ D := by
  have h : v ∈ D + {u} := hbal ▸ Multiset.mem_add.mpr (Or.inl hv)
  simpa [hvu] using h

/-- Process a trail from `u` to `w` through the current endpoint block, taking
its edges into the packing in order. At the start `w` has the extra incidence
and `u` the deficit (if equal, these cancel). -/
lemma absorbTrail {B : Finset V} {G : SimpleGraph B} {u w : B} (p : G.Walk u w) (ht : p.IsTrail)
    {E H : Edges V} (hs : Simple E) (hH : H ⊆ E) (hB : verts H ⊆ B)
    (hp : ∀ e ∈ p.edges, Sym2.map (Subtype.val : B → V) e ∈ E \ H)
    {D : Multiset V} (hP : Pack H.val D) (hbal : D + {(u:V)} = B.val + {(w:V)}) :
    ∃ J : Edges V, H ⊆ J ∧ J ⊆ E ∧ verts J ⊆ B ∧ Pack J.val B.val ∧
      ∀ e ∈ p.edges, Sym2.map (Subtype.val : B → V) e ∈ J := by
  induction p generalizing H D with
  | nil =>
    obtain rfl := add_right_cancel hbal
    exact ⟨H, le_rfl, hH, hB, hP, by simp⟩
  | @cons u v w huv p ih =>
    obtain ⟨ht', hfresh⟩ := (SimpleGraph.Walk.isTrail_cons ..).mp ht
    obtain ⟨he, hf⟩ := Finset.mem_sdiff.mp (hp s(u,v) (by simp))
    change s((u:V),(v:V)) ∈ E at he
    change s((u:V),(v:V)) ∉ H at hf
    have hvu := (ne_of_simple hs he).symm
    have hn : ∀ b, s((u:V),b) ∈ H.val → b ≠ (u:V) ∧ b ∈ D := by
      intro b hb
      have hbu := (ne_of_simple hs (hH hb)).symm
      exact ⟨hbu, end_available hbal (hB (right_mem_verts hb)) hbu⟩
    obtain ⟨D', hP', hbal'⟩ := hP.insertEdge H.nodup u v hvu (end_available hbal v.2 hvu) hf hn
    let H' := insert s((u:V),(v:V)) H
    have hH' : H' ⊆ E := Finset.insert_subset he hH
    have hB' : verts H' ⊆ B := by simpa only [H', verts_insert_pair, Finset.insert_subset_iff] using And.intro u.2 ⟨v.2, hB⟩
    have hp' : ∀ e ∈ p.edges, Sym2.map (Subtype.val : B → V) e ∈ E \ H' := by
      intro e hem
      obtain ⟨heE, heH⟩ := Finset.mem_sdiff.mp (hp e (by simp [hem]))
      refine Finset.mem_sdiff.mpr ⟨heE, ?_⟩
      simp only [H', Finset.mem_insert, not_or]
      refine ⟨?_, heH⟩
      intro eq
      have eq' := Sym2.map.injective (f := (Subtype.val : B → V)) Subtype.val_injective (show Sym2.map Subtype.val e = Sym2.map Subtype.val s(u,v) from eq)
      exact hfresh (eq' ▸ hem)
    obtain ⟨J, hHJ, hJE, hJB, hJP, hcover⟩ := ih ht' hH' hB' hp' (by simpa only [H', val_insert_fresh hf] using hP') (hbal'.trans hbal)
    refine ⟨J, (Finset.subset_insert ..).trans hHJ, hJE, hJB, hJP, ?_⟩
    intro e hem
    rcases List.mem_cons.mp (SimpleGraph.Walk.edges_cons huv p ▸ hem) with rfl | hh
    · exact hHJ (Finset.mem_insert_self ..)
    · exact hcover _ hh

/-- A finite forest has at most one edge per vertex. -/
lemma forest_bound {W : Type*} [Fintype W] (G : SimpleGraph W) [Fintype G.edgeSet]
    (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card W := by
  classical
  cases isEmpty_or_nonempty W with
  | inl h => simp [SimpleGraph.edgeFinset, Set.toFinset_card]
  | inr h =>
    obtain ⟨T, hGT, -, hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic (V := W) (H := G) le_top hG
    have hc := hT.card_edgeFinset
    have hle := Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
    omega

end EG184.EndRot
