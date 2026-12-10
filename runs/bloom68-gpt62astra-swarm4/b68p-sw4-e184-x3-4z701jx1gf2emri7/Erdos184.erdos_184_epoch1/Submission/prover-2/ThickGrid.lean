import Submission.ThickGridAPI

/-! # Thick cells of the cluster partition

The key of an edge is the unordered pair of its endpoint owners. On graph edges,
the diagonal keys give exactly the interior. Each exterior edge not taken by a thick
cell is therefore in a fiber of size at most the threshold.
-/

namespace E184.Thick

private theorem interior_iff_diag {ι : Type*} [Fintype ι] {W : Nodes} {g : Edges}
    {v : ι → Nodes} {owner : ℕ → ι} (hg : IsGraph W g)
    (hown : ∀ x ∈ W, ∀ i, x ∈ v i ↔ owner x = i) {q : Edge} (hq : q ∈ g) :
    q ∈ Finset.univ.biUnion (fun i => cut g (v i) (v i)) ↔ (q.map owner).IsDiag := by
  classical
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨_, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp hi
    obtain ⟨hxW, hyW, _⟩ := hg hq
    exact ((hown x hxW i).mp hx).trans ((hown y hyW i).mp hy).symm
  · induction q using Sym2.inductionOn with
    | _ x y =>
      intro h
      have hxy : owner x = owner y := h
      obtain ⟨hxW, hyW, _⟩ := hg hq
      refine Finset.mem_biUnion.mpr ⟨owner x, Finset.mem_univ _, Finset.mem_filter.mpr ?_⟩
      exact ⟨hq, x, (hown x hxW _).mpr rfl, y, (hown y hyW _).mpr hxy.symm, rfl⟩

private theorem orient_cell_edge {ι : Type*} {W : Nodes} {g : Edges} {v : ι → Nodes}
    {owner : ℕ → ι} (hg : IsGraph W g) (hown : ∀ x ∈ W, ∀ i, x ∈ v i ↔ owner x = i)
    {i j : ι} {q : Edge} (hq : q ∈ g) (hm : q.map owner = s(i,j)) :
    ∃ u ∈ v i, ∃ z ∈ v j, q = s(u,z) := by
  induction q using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx, hy, _⟩ := hg hq
    rcases Sym2.eq_iff.mp hm with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact ⟨x, (hown x hx i).mpr hi, y, (hown y hy j).mpr hj, rfl⟩
    · exact ⟨y, (hown y hy i).mpr hi, x, (hown x hx j).mpr hj, Sym2.eq_swap⟩

private theorem keyset_card_le {ι : Type*} [Fintype ι] (s : Finset (Sym2 ι)) :
    s.card ≤ (Fintype.card ι)^2 := by
  classical
  apply s.card_le_univ.trans
  simpa only [Fintype.card_prod, pow_two] using
    Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := ι))

private theorem light_cover_bound {ι : Type*} [Fintype ι] (C : Sym2 ι → Edges)
    {r : Edges} {θ : ℕ} (cover : ∀ q ∈ r, ∃ t, q ∈ C t ∧ (C t).card ≤ θ) :
    r.card ≤ (Fintype.card ι)^2 * θ := by
  classical
  let L := Finset.univ.filter (fun t => (C t).card ≤ θ)
  have hsub : r ⊆ L.biUnion C := by
    intro q hq
    obtain ⟨t, ht, hle⟩ := cover q hq
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, ht⟩
  calc
    r.card ≤ (L.biUnion C).card := Finset.card_le_card hsub
    _ ≤ L.card * θ := Finset.card_biUnion_le_card_mul L C θ (fun _ h => (Finset.mem_filter.mp h).2)
    _ ≤ (Fintype.card ι)^2 * θ := Nat.mul_le_mul_right _ (keyset_card_le L)

/-- Index the large, nondiagonal owner-pair fibers by `Fin`. The reduced graph has
exactly these unordered pairs as its edges. -/
theorem exists_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Nodes) (g : Edges) (v : ι → Nodes) (owner : ℕ → ι) (θ : ℕ)
    (hg : IsGraph W g) (hown : ∀ x ∈ W, ∀ i, x ∈ v i ↔ owner x = i) :
    Nonempty (Grid v owner g (Finset.univ.biUnion (fun i => cut g (v i) (v i))) θ) := by
  classical
  let key : Edge → Sym2 ι := Sym2.map owner
  let C (t : Sym2 ι) := g.filter fun q => key q = t
  have hC {q : Edge} {t : Sym2 ι} : q ∈ C t ↔ q ∈ g ∧ key q = t := Finset.mem_filter
  let I := Finset.univ.biUnion (fun i => cut g (v i) (v i))
  have hdiag {q : Edge} (hq : q ∈ g) : q ∈ I ↔ (key q).IsDiag := interior_iff_diag hg hown hq
  let τ := Finset.univ.filter (fun t : Sym2 ι => ¬t.IsDiag ∧ θ < (C t).card)
  have hτ {t : Sym2 ι} : t ∈ τ ↔ ¬t.IsDiag ∧ θ < (C t).card := by simp [τ]
  let p : Fin τ.card ≃ τ := τ.equivFin.symm
  let cell (k : Fin τ.card) := C (p k).1
  have hU {q : Edge} : q ∈ Finset.univ.biUnion cell ↔ q ∈ g ∧ key q ∈ τ := by
    constructor
    · intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hgq, hkey⟩ := hC.mp hk
      exact ⟨hgq, hkey.symm ▸ (p k).2⟩
    · rintro ⟨hgq, ht⟩
      let t : τ := ⟨key q, ht⟩
      refine Finset.mem_biUnion.mpr ⟨p.symm t, Finset.mem_univ _, hC.mpr ⟨hgq, ?_⟩⟩
      rw [p.apply_symm_apply]
  let K : SimpleGraph ι := SimpleGraph.fromEdgeSet (τ : Set (Sym2 ι))
  have hK (i j : ι) : K.Adj i j ↔ s(i,j) ∈ τ := by
    change s(i,j) ∈ τ ∧ i ≠ j ↔ s(i,j) ∈ τ
    exact ⟨And.left, fun ht => ⟨ht, fun hij => (hτ.mp ht).1 (Sym2.mk_isDiag_iff.mpr hij)⟩⟩
  refine ⟨{ size := τ.card
            cell := cell
            K := K
            size_le := keyset_card_le τ
            sub := ?_
            separate := ?_
            many := fun k => (hτ.mp (p k).2).2
            adj := ?_
            block := ?_
            thin := ?_ }⟩
  · intro k q hq
    obtain ⟨hgq, hkey⟩ := hC.mp hq
    exact Finset.mem_sdiff.mpr ⟨hgq, fun hi => (hτ.mp (p k).2).1 (hkey ▸ (hdiag hgq).mp hi)⟩
  · intro k l hkl
    refine Finset.disjoint_left.mpr fun q hk hl => hkl (p.injective (Subtype.ext ?_))
    exact (hC.mp hk).2.symm.trans (hC.mp hl).2
  · intro a b hab
    exact Or.inr ((hK _ _).mpr (hU.mp hab).2)
  · intro i j hij
    let t : τ := ⟨s(i,j), (hK i j).mp hij⟩
    refine ⟨p.symm t, fun q hq => orient_cell_edge hg hown (hC.mp hq).1 ?_⟩
    have hm := (hC.mp hq).2
    change key q = (p (p.symm t)).1 at hm
    rwa [p.apply_symm_apply] at hm
  · apply light_cover_bound C
    intro q hq
    obtain ⟨hext, hout⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hgq, hnI⟩ := Finset.mem_sdiff.mp hext
    refine ⟨key q, hC.mpr ⟨hgq, rfl⟩, le_of_not_gt ?_⟩
    intro hgt
    exact hout (hU.mpr ⟨hgq, hτ.mpr ⟨fun hd => hnI ((hdiag hgq).mpr hd), hgt⟩⟩)

end E184.Thick
