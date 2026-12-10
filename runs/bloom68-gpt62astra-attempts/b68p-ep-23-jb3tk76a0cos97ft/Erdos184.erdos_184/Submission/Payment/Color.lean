import Submission.Claims
import Submission.PackOps
import Submission.PathOn

/-! Payment for one port class. The primary paths avoid its entire witness set;
only the closing walks use port-to-witness edges. -/

noncomputable section
open SimpleGraph ErdosGallaiPathPartition Finset
namespace EG.Payment
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Each forbidden edge at an end blocks at most one of its witnesses. -/
private lemma fresh_witness (W : Finset V) (hW : W.card = 513) (F : ES V) {x y : V}
    (hx : load F x < 256) (hy : load F y < 256) :
    ∃ z ∈ W, s(x,z) ∉ F ∧ s(y,z) ∉ F := by
  classical
  let bad (v : V) := W.filter fun z => s(v,z) ∈ F
  have bound (v : V) : (bad v).card ≤ load F v := by
    apply card_le_card_of_injOn (fun z => s(v,z))
    · intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).2, Sym2.mem_mk_left ..⟩
    · intro z _ w _ heq; exact Sym2.congr_right.mp heq
  have hlt : (bad x ∪ bad y).card < W.card := calc
    _ ≤ (bad x).card + (bad y).card := card_union_le ..
    _ ≤ load F x + load F y := Nat.add_le_add (bound x) (bound y)
    _ < _ := by omega
  obtain ⟨z, hz, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, hz, fun h => hf (mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)),
    fun h => hf (mem_union_right _ (mem_filter.mpr ⟨hz, h⟩))⟩

open Classical in
/-- Two distinct ports can always be joined through a single fresh witness.
Of the vertices of this path, only the ends can be in the primary vertex set `U`. -/
private lemma witness_path (D W U : Finset V) (hW : W.card = 513) (hWU : Disjoint W U)
    (adj : ∀ x ∈ D, ∀ z ∈ W, G.Adj x z) {x y : V} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (F : ES V) (lx : load F x < 256) (ly : load F y < 256) :
    ∃ q : G.Walk x y, q.IsPath ∧ q.length = 2 ∧ q.edges.toFinset ⊆ image₂ Sym2.mk D W \ F ∧
      ∀ t ∈ q.support, t ∈ U → t = x ∨ t = y := by
  obtain ⟨z, hz, hfx, hfy⟩ := fresh_witness W hW F lx ly
  have hxz := adj x hx z hz
  have hyz := adj y hy z hz
  let q : G.Walk x y := .cons hxz (.cons hyz.symm .nil)
  refine ⟨q, ?_, rfl, ?_, ?_⟩
  · simp [Walk.isPath_def, q, hxz.ne, hyz.ne.symm, hne]
  · have h₁ := mem_sdiff.mpr (And.intro (mem_image₂_of_mem (f := Sym2.mk) hx hz) hfx)
    have h₂ := mem_sdiff.mpr (And.intro (mem_image₂_of_mem (f := Sym2.mk) hy hz) hfy)
    intro e he
    rcases (show e = s(x,z) ∨ e = s(z,y) by simpa [q] using he) with rfl | rfl
    · exact h₁
    · rwa [Sym2.eq_swap (a := z) (b := y)]
  · intro t ht htU
    rcases (show t = x ∨ t = z ∨ t = y by simpa [q] using ht) with h | rfl | h
    · exact .inl h
    · exact (disjoint_left.mp hWU hz htU).elim
    · exact .inr h

open Classical in
/-- Pay the still-unused boundary of `D` in `S`. The returned pack spends no edge
of `P`, and need not cover a primary edge at a port declared saturated by `cap`. -/
lemma pay_color [Fintype V] (cap : CapClaim.{u}) (P : Pack G) (D S W : Finset V)
    (hDS : Disjoint D S) (hWS : W ⊆ S) (hW : W.card = 513)
    (adj : ∀ x ∈ D, ∀ z ∈ W, G.Adj x z) (free : ∀ x ∈ D, ∀ z ∈ W, s(x,z) ∉ P.used) :
    ∃ (Q : Pack G) (Y : Finset V), Y ⊆ D ∧ 256 * Y.card ≤ 4 * (D.card + S.card) ∧
      Q.parts.card ≤ 6 * (D.card + S.card) + 513 * D.card ∧
      Q.used ⊆ image₂ Sym2.mk D S \ P.used ∧
      ∀ x ∈ D \ Y, ∀ y ∈ S, G.Adj x y → s(x,y) ∈ P.used ∪ Q.used := by
  let U := D ∪ (S \ W)
  let E := (image₂ Sym2.mk D (S \ W) ∩ GEdges G) \ P.used
  let K := image₂ Sym2.mk D W
  have he (e) (he : e ∈ E) : e ∈ G.edgeSet :=
    mem_edgeFinset.mp (mem_inter.mp (mem_sdiff.mp he).1).2
  have verts (e) (he : e ∈ E) (v : V) (hv : v ∈ e) : v ∈ U := by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_image₂.mp (mem_inter.mp (mem_sdiff.mp he).1).1
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_union_left _ hx
    · exact mem_union_right _ hy
  have hWU : Disjoint W U := disjoint_union_right.mpr ⟨(hDS.mono_right hWS).symm, disjoint_sdiff⟩
  have hEK : Disjoint E K := by
    apply Finset.disjoint_left.mpr
    intro e he hk
    obtain ⟨x, _, z, hz, rfl⟩ := mem_image₂.mp hk
    exact disjoint_left.mp hWU hz (verts _ he z (Sym2.mem_mk_right ..))
  obtain ⟨C, _, hd, hCE, hCU, hc⟩ := paths_on G U E he verts
  obtain ⟨Q, F, Y, hF, _, _, hYD, hY, hQ, hused, hcov⟩ :=
    cap G C D K 256 2 (by decide) hd (hCE ▸ hEK) (by
      intro p hp x _ y _ hx hy hne F _ _ lx ly
      obtain ⟨q, hpath, hlen, hedge, hverts⟩ := witness_path D W U hW hWU adj hx hy hne F lx ly
      exact ⟨q, hpath, hlen.ge, hlen.le, hedge, fun t ht h =>
        hverts t ht (h.elim (hCU p hp t) (mem_union_left _))⟩)
  rw [hCE] at hused hcov
  -- `cap` bounds the spent edges by `F`, but need not use *all* of `F`.
  -- Take singletons for the complement of the actual used set, not of `F`.
  let N := K \ Q.used
  have hn (e) (he : e ∈ N) : e ∈ G.edgeSet := by
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_image₂.mp (mem_sdiff.mp he).1
    exact adj x hx z hz
  have sep : Disjoint Q.used (Pack.singles N hn).used := by rw [Pack.used_singles]; exact disjoint_sdiff
  have hU : U.card ≤ D.card + S.card := (card_union_le ..).trans
    (Nat.add_le_add_left (card_le_card sdiff_subset) _)
  have hpaths := hc.trans (Nat.mul_le_mul_left 2 hU)
  have hN := (Pack.card_singles N hn).trans ((card_le_card (show N ⊆ K from sdiff_subset)).trans
    (card_image₂_le Sym2.mk D W))
  rw [hW, Nat.mul_comm D.card] at hN
  refine ⟨Q.join (Pack.singles N hn) sep, Y, hYD, by omega, (Pack.card_join ..).trans (by omega), ?_, ?_⟩
  · have hEsub : E ⊆ image₂ Sym2.mk D S \ P.used := by
      intro e he
      obtain ⟨h, hf⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨image₂_subset_left sdiff_subset (mem_inter.mp h).1, hf⟩
    have hKsub : K ⊆ image₂ Sym2.mk D S \ P.used := by
      intro e he
      obtain ⟨x, hx, z, hz, rfl⟩ := mem_image₂.mp he
      exact mem_sdiff.mpr ⟨mem_image₂_of_mem hx (hWS hz), free x hx z hz⟩
    rw [Pack.used_join, Pack.used_singles]
    exact union_subset (hused.trans (union_subset hEsub (hF.trans hKsub))) (sdiff_subset.trans hKsub)
  · intro x hx y hy hxy
    rw [Pack.used_join, Pack.used_singles]
    by_cases hp : s(x,y) ∈ P.used
    · exact mem_union_left _ hp
    apply mem_union_right
    have hxD := (mem_sdiff.mp hx).1
    by_cases hw : y ∈ W
    · by_cases hq : s(x,y) ∈ Q.used
      · exact mem_union_left _ hq
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image₂_of_mem hxD hw, hq⟩)
    · have he : s(x,y) ∈ E := mem_sdiff.mpr ⟨mem_inter.mpr
          ⟨mem_image₂_of_mem hxD (mem_sdiff.mpr ⟨hy, hw⟩), mem_edgeFinset.mpr hxy⟩, hp⟩
      exact mem_union_left _ (hcov _ he ⟨x, hx, Sym2.mem_mk_left ..⟩)

end EG.Payment
