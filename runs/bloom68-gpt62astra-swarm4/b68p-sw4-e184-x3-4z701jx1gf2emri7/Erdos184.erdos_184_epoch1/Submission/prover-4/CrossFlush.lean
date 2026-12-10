import Submission.ThickGrid
import Submission.ThickFlush
import Submission.ThickSelectFixed

/-! # Unconditional thick-cell flush, modulo the bounded-end path solver

`cross_flush` gives the estimate in terms of an actual list of clusters. There
is no a priori grid, color, choice of reserve, routing assumption or owner map.
-/
namespace E184.Thick

private theorem graph_inside {W : Nodes} {g : Edges} (hg : IsGraph W g) (u : Nodes) :
    IsGraph u (cut g u u) := by
  intro x y hxy
  obtain ⟨he,h | h⟩ := mem_cut_pair.mp hxy <;> exact ⟨by tauto,by tauto,(hg he).2.2⟩

private theorem expand_inside {u : Nodes} {g : Edges} {h : ℕ} (hx : Expand u g h) :
    Expand u (cut g u u) h := by
  intro s hs hside
  apply (hx s hs hside).trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_cut.mp hz
  exact mem_cut.mpr ⟨mem_cut_pair.mpr ⟨he,Or.inl ⟨hs hx,(Finset.mem_sdiff.mp hy).1⟩⟩,x,hx,y,hy,rfl⟩

theorem flush_indexed {ι : Type*} [Fintype ι] [DecidableEq ι] (solve : PathSolver)
    (W : Nodes) (g : Edges) (v : ι → Nodes) (owner : ℕ → ι) (b h : ℕ)
    (hg : IsGraph W g) (hv : ∀ i, v i ⊆ W)
    (hown : ∀ z ∈ W, ∀ i, z ∈ v i ↔ owner z = i)
    (hn : ∀ i, 2 ≤ (v i).card) (hx : ∀ i, Expand (v i) g h)
    (hb : 4096 ≤ b) (lo : b^1000 ≤ W.card) (hi : W.card ≤ b^1001)
    (hh : b^997 ≤ h) (hk : Fintype.card ι ≤ b^3) :
    Flush W g (Finset.univ.biUnion fun i => cut g (v i) (v i)) (6*W.card) (b^984) (b^1040) := by
  classical
  let en (i : ι) := cut g (v i) (v i)
  let I := Finset.univ.biUnion en
  have hen (i : ι) : en i ⊆ I := Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)
  have hI : I ⊆ g := Finset.biUnion_subset.mpr fun i _ => fun _ hq => (mem_cut.mp hq).1
  obtain ⟨grid⟩ := exists_grid W g v owner (W.card*b^30) hg hown
  have hj : Fintype.card (Fin grid.size) ≤ b^6 := by
    simpa using DenseCapacities.pairs_of_classes hk grid.size_le
  obtain ⟨χ,U,hU,routes⟩ := choose_dense_fixed W v en grid.cell b h hb lo hi hh hk hj hv
    (fun i => graph_inside hg (v i)) (fun i => expand_inside (hx i)) hn
    (fun j => fun _ _ he => hg (Finset.mem_sdiff.mp (grid.sub j he)).1) grid.many
  exact flush_of_grid grid hg hI hv (fun z hz => (hown z hz (owner z)).2 rfl) en hen solve χ U hU routes hb lo hi hk

private theorem mem_fold_union {z : ℕ} {cs : List Nodes} :
    z ∈ cs.foldr (· ∪ ·) ∅ ↔ ∃ c ∈ cs, z ∈ c := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Fixed-scale pass on a list of mutually disjoint expanding clusters covering `W`.
Use with `@E184.exists_bounded_paths` and the four fields of `CoreFamily`. -/
theorem cross_flush (solve : PathSolver) (W : Nodes) (g : Edges) (b h : ℕ) (cs : List Nodes)
    (hg : IsGraph W g) (hd : cs.Pairwise Disjoint) (hv : ∀ c ∈ cs, c ⊆ W)
    (hn : ∀ c ∈ cs, 2 ≤ c.card) (hx : ∀ c ∈ cs, Expand c g h) (hs : cs.foldr (· ∪ ·) ∅ = W)
    (hb : 4096 ≤ b) (lo : b^1000 ≤ W.card) (hi : W.card ≤ b^1001)
    (hh : b^997 ≤ h) (hk : cs.length ≤ b^3) :
    Flush W g (Union (cs.map fun c => cut g c c)) (6*W.card) (b^984) (b^1040) := by
  classical
  have hpos : 0 < W.card := (Nat.pow_pos (by omega : 0 < b)).trans_le lo
  have hse (z : ℕ) (hz : z ∈ W) : ∃ i : Fin cs.length, z ∈ cs.get i := by
    obtain ⟨c,hc,hz⟩ := mem_fold_union.mp (hs ▸ hz)
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    exact ⟨i,hz⟩
  obtain ⟨z,hz⟩ := Finset.card_pos.mp hpos
  let owner (x : ℕ) : Fin cs.length := if hx : x ∈ W then (hse x hx).choose else (hse z hz).choose
  have ho (x : ℕ) (hx : x ∈ W) : x ∈ cs.get (owner x) := by
    simp only [owner,dif_pos hx]; exact (hse x hx).choose_spec
  have hown (z : ℕ) (hz : z ∈ W) (i : Fin cs.length) : z ∈ cs.get i ↔ owner z = i := by
    refine ⟨fun hzi => ?_, fun eq => eq ▸ ho z hz⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hd (owner z) i h) (ho z hz) hzi
    · exact Finset.disjoint_left.mp (List.pairwise_iff_get.mp hd i (owner z) h) hzi (ho z hz)
  have hinner : Finset.univ.biUnion (fun i : Fin cs.length => cut g (cs.get i) (cs.get i)) =
      Union (cs.map fun c => cut g c c) := by
    ext q
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,mem_union_iff,List.mem_map]
    constructor
    · rintro ⟨i,hqi⟩; exact ⟨_,⟨_,cs.get_mem i,rfl⟩,hqi⟩
    · rintro ⟨c,⟨u,huc,rfl⟩,hq⟩
      obtain ⟨i,rfl⟩ := List.get_of_mem huc
      exact ⟨i,hq⟩
  rw [← hinner]
  exact flush_indexed solve W g cs.get owner b h hg (fun i => hv _ (cs.get_mem i)) hown
    (fun i => hn _ (cs.get_mem i)) (fun i => hx _ (cs.get_mem i)) hb lo hi hh (by simpa using hk)

end E184.Thick
