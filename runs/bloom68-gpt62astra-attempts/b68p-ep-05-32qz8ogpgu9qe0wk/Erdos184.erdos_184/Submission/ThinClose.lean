import Submission.ThinBasic

/-! Turn an endpoint-disjoint path packing into paid cycles using a robust
outside connector. The forbidden set consists only of previously spent
connector edges, not the (potentially much larger) family of body paths. -/
namespace EG184.Thin
open Finset Kernel

/-- Internal vertices of every connector are in `U`, including at least one
such vertex even when the two ends are adjacent. -/
def Router (E : ES) (A U : Block) (L : ℕ) : Prop := ∀ (D : ES), D.card ≤ A.card*L →
  ∀ x ∈ A \ U, ∀ y ∈ A \ U, x ∉ verts D → y ∉ verts D →
    ∃ m : List ℕ, m.Nodup ∧ m ≠ [] ∧ (∀ z ∈ m, z ∈ U) ∧ m.length+1 ≤ L ∧
      walkE y (m ++ [x]) ⊆ E \ D

private lemma meets_route {U : Block} (x y : ℕ) (m : List ℕ) (hn : m ≠ []) (hU : ∀ z ∈ m, z ∈ U) :
    Covers U (walkE y (m ++ [x])) := by
  induction m generalizing y with
  | nil => exact (hn rfl).elim
  | cons a m ih =>
    intro e he; rw [List.cons_append,walk_cons] at he
    have ha := hU a (by simp)
    rcases mem_insert.mp he with rfl | he
    · exact ⟨a,ha,Sym2.mem_mk_right ..⟩
    · by_cases hm : m = []
      · subst m; obtain rfl : e = s(a,x) := by simpa using he
        exact ⟨a,ha,Sym2.mem_mk_left ..⟩
      · exact ih a hm (fun z hz => hU z (List.mem_cons_of_mem _ hz)) e he

private lemma close_path {p : Path ℕ} {m : List ℕ} (hn : m.Nodup) (hne : m ≠ [])
    (hd : ∀ u ∈ p.vs, ∀ v ∈ m, u ≠ v) : Circ (p.edges ∪ walkE p.last (m ++ [p.first])) := by
  refine ⟨p.first,p.mid ++ p.last::m,?_,?_,?_⟩
  · simpa [Path.vs] using List.nodup_append.mpr ⟨p.simple,hn,hd⟩
  · have hh : 0 < m.length := List.length_pos_iff.mpr hne
    simp only [List.length_append,List.length_cons]; omega
  · change _ = walkE p.first ((p.mid ++ p.last::m) ++ [p.first])
    simp only [List.append_assoc,List.cons_append]; rw [walk_cut p.first p.mid p.last]; rfl

private lemma walk_bound (y : ℕ) (m : List ℕ) : (walkE y m).card ≤ m.length := by
  induction m generalizing y with
  | nil => simp
  | cons z m ih => rw [walk_cons]; exact (card_insert_le ..).trans (Nat.add_le_add_right (ih z) 1)

private theorem close_family (E : ES) (A U : Block) (L : ℕ) (router : Router E A U L)
    (F : Finset (Path ℕ)) (hF : ∀ p ∈ F, p.edges ⊆ inside E (A \ U))
    (hpD : (F : Set (Path ℕ)).PairwiseDisjoint Path.edges)
    (heD : (F : Set (Path ℕ)).PairwiseDisjoint Path.ends) (hc : F.card ≤ A.card) :
    ∃ D : ES, D ⊆ E ∧ Disjoint D (inside E (A \ U)) ∧ verts D ⊆ U ∪ F.biUnion Path.ends ∧
      D.card ≤ F.card*L ∧ Pay (F.biUnion Path.edges ∪ D) F.card := by
  classical
  induction F using Finset.induction with
  | empty => exact ⟨∅,by simp,by simp,by simp [verts],by simp,by simp [Pay.zero]⟩
  | @insert p F hp ih =>
    let H := inside E (A \ U)
    have sub : F ⊆ insert p F := Finset.subset_insert ..
    have hs := Finset.coe_subset.mpr sub
    have hin := mem_insert_self p F
    have sz := card_le_card sub
    have hB : F.biUnion Path.edges ⊆ H := biUnion_subset.mpr (fun q hq => hF _ (sub hq))
    obtain ⟨D,hDE,hDH,hDv,hDc,hpay⟩ := ih (fun q hq => hF _ (sub hq)) (hpD.subset hs)
      (heD.subset hs) (sz.trans hc)
    have hVs {z : ℕ} (hz : z ∈ p.vs) : z ∈ A \ U := verts_inside _ _ (verts_mono (hF p hin) (verts_on_path p hz))
    have hx := hVs (z := p.first) (by simp [Path.vs])
    have hy := hVs (z := p.last) (by simp [Path.vs])
    have edis : Disjoint p.ends (F.biUnion Path.ends) := by
      apply Finset.disjoint_left.mpr; intro z hz hz'; obtain ⟨q,hq,hz'⟩ := mem_biUnion.mp hz'
      exact Finset.disjoint_left.mp (heD hin (sub hq) (fun h => hp (h ▸ hq))) hz hz'
    have free (z : ℕ) (hz : z ∉ U) (he : z ∈ p.ends) : z ∉ verts D := fun h =>
      (mem_union.mp (hDv h)).elim hz (fun h' => Finset.disjoint_left.mp edis he h')
    obtain ⟨m,hm,hmne,hmU,hmL,he⟩ := router D (hDc.trans (Nat.mul_le_mul_right _ (sz.trans hc)))
      _ hx _ hy (free _ (mem_sdiff.mp hx).2 (by simp [Path.ends])) (free _ (mem_sdiff.mp hy).2 (by simp [Path.ends]))
    let P := walkE p.last (m ++ [p.first])
    have hPH : Disjoint P H := by
      apply disjoint_left.mpr; intro e heP heH
      obtain ⟨z,hzU,hze⟩ := meets_route _ _ _ hmne hmU e heP
      exact (mem_sdiff.mp (verts_inside E (A \ U) (mem_verts.mpr ⟨e,heH,hze⟩))).2 hzU
    have hPc : P.card ≤ L := by
      exact (walk_bound p.last (m ++ [p.first])).trans (by simpa using hmL)
    have hcirc := close_path (p := p) hm hmne (fun u hu v hv eq => (mem_sdiff.mp (hVs hu)).2 (eq ▸ hmU v hv))
    have hed : Disjoint p.edges (F.biUnion Path.edges) := by
      apply disjoint_left.mpr; intro e hep heF; obtain ⟨q,hq,heq⟩ := mem_biUnion.mp heF
      exact disjoint_left.mp (hpD hin (sub hq) (fun h => hp (h ▸ hq))) hep heq
    have hPD : Disjoint P D := Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (he h)).2 h'
    have hd : Disjoint (p.edges ∪ P) (F.biUnion Path.edges ∪ D) := by
      rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
      exact ⟨⟨hed,hDH.symm.mono_left (hF _ hin)⟩,hPH.mono_right hB,hPD⟩
    refine ⟨P ∪ D,union_subset (he.trans sdiff_subset) hDE, disjoint_union_left.mpr ⟨hPH,hDH⟩,?_,?_,?_⟩
    · intro z hz; obtain ⟨e,he',hze⟩ := mem_verts.mp hz
      rw [biUnion_insert]; rcases mem_union.mp he' with hp' | hd'
      · have hz' := walk_vertices hp' hze
        rcases List.mem_cons.mp hz' with rfl | hz'
        · simp [Path.ends]
        · rcases List.mem_append.mp hz' with hm' | hf
          · exact mem_union_left _ (hmU _ hm')
          · obtain rfl : z = p.first := by simpa using hf
            simp [Path.ends]
      · rcases mem_union.mp (hDv (mem_verts.mpr ⟨e,hd',hze⟩)) with h | h
        exacts [mem_union_left _ h,mem_union_right _ (mem_union_right _ h)]
    · rw [card_insert_of_notMem hp,add_mul,one_mul]; have hh := card_union_le P D; omega
    · rw [biUnion_insert,card_insert_of_notMem hp]
      simpa only [union_assoc,union_comm,union_left_comm,Nat.add_comm] using (Pay.circ hcirc).add hpay hd

/-- Pay at most one cycle per path. Only the uncovered body edges and edges
incident to the reservoir can remain. -/
theorem close_endpaths (endp : EndPaths ℕ) (E : ES) (A U : Block) (L : ℕ)
    (hs : Simple E) (hA : verts E ⊆ A) (router : Router E A U L) :
    ∃ R, Strip E R A.card ∧ R.card ≤ 2*A.card + U.card*A.card := by
  classical
  let H := inside E (A \ U)
  have hHE : H ⊆ E := inside_sub ..
  obtain ⟨F,hF,hp,he,hc,hl⟩ := endp H A (hs.mono hHE) ((verts_mono hHE).trans hA)
  obtain ⟨D,hD,_,_,_,hpay⟩ := close_family E A U L router F hF hp he hc
  let C := F.biUnion Path.edges ∪ D
  have hCE : C ⊆ E := union_subset ((biUnion_subset.mpr hF).trans hHE) hD
  refine ⟨E \ C,⟨sdiff_subset,by rw [Finset.sdiff_sdiff_eq_self hCE]; exact hpay.mono hc⟩,?_⟩
  have hsub : E \ C ⊆ (H \ F.biUnion Path.edges) ∪ (E \ H) := by
    intro e h; obtain ⟨he,hn⟩ := mem_sdiff.mp h
    by_cases hh : e ∈ H
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,fun h => hn (mem_union_left _ h)⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨he,hh⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add hl
    ((card_le_card (omitted_edges (U := U) hA)).trans (cross_size' ..))))

end EG184.Thin
