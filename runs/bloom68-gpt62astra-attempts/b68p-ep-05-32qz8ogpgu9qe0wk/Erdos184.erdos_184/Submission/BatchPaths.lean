import Submission.Stages
import Submission.ThinBasic

/-! Pack ordinary near edges as single-edge paths and pairs of far edges as
paths through their common mouth. The stopping condition bounds the unpaid
remainder by the number of mouths. -/
namespace EG184.Batching

open Finset Kernel

/-- Exactly the shapes allowed at a level: the middle list is empty or
consists of a single mouth, and both ends are on the old side. -/
def Segment (Z M : Block) (q : Path ℕ) : Prop :=
  q.first ∈ Z ∧ q.last ∈ Z ∧ (q.mid = [] ∨ ∃ y ∈ M, q.mid = [y])

lemma Segment.short {Z M : Block} {q : Path ℕ} (h : Segment Z M q) : q.mid.length ≤ 1 := by
  rcases h.2.2 with he | ⟨_, _, he⟩ <;> simp [he]

lemma Segment.ends {Z M : Block} {q : Path ℕ} (h : Segment Z M q) : q.ends ⊆ Z := by
  exact insert_subset h.1 (singleton_subset_iff.mpr h.2.1)

lemma edges_nonempty (q : Path ℕ) : q.edges.Nonempty := by
  obtain ⟨e, he, _⟩ := mem_verts.mp (verts_on_path q (v := q.first) (by simp [Path.vs]))
  exact ⟨e, he⟩

structure Packed (P : Finset (Path ℕ)) (H : ES) (Z M : Block) : Prop where
  sub : pathBody P ⊆ H
  dis : (P : Set (Path ℕ)).PairwiseDisjoint Path.edges
  shape : ∀ q ∈ P, Segment Z M q

lemma Packed.card_le {P : Finset (Path ℕ)} {H : ES} {Z M : Block} (h : Packed P H Z M) :
    P.card ≤ H.card := calc
  P.card = ∑ _ ∈ P, 1 := by simp
  _ ≤ ∑ q ∈ P, q.edges.card := sum_le_sum fun q _ => card_pos.mpr (edges_nonempty q)
  _ = (pathBody P).card := (card_biUnion h.dis).symm
  _ ≤ H.card := card_le_card h.sub

/-- Extract edge-disjoint segments until no further one fits. -/
private theorem pack_maximal (H : ES) (Z M : Block) : ∃ P, Packed P H Z M ∧
    ∀ q, Segment Z M q → ¬q.edges ⊆ H \ pathBody P := by
  classical
  by_cases hex : ∃ q, Segment Z M q ∧ q.edges ⊆ H
  · obtain ⟨q, hq, hqH⟩ := hex
    obtain ⟨P, hp, hmax⟩ := pack_maximal (H \ q.edges) Z M
    have hsplit : pathBody (insert q P) = q.edges ∪ pathBody P := by simp [pathBody]
    have hres : H \ pathBody (insert q P) = (H \ q.edges) \ pathBody P := by
      ext e; simp only [hsplit, mem_sdiff, mem_union]; tauto
    refine ⟨insert q P, ⟨hsplit ▸ union_subset hqH (hp.sub.trans sdiff_subset), ?_, ?_⟩, hres ▸ hmax⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hp.dis, fun r hr _ => ?_⟩
      exact disjoint_sdiff_self_right.mono_right ((subset_biUnion_of_mem Path.edges hr).trans hp.sub)
    · intro r hr; rcases mem_insert.mp hr with rfl | hr
      exacts [hq, hp.shape _ hr]
  · refine ⟨∅, ⟨by simp [pathBody], by simp, by simp⟩, ?_⟩
    intro q hq hs; exact hex ⟨q, hq, hs.trans sdiff_subset⟩
termination_by H.card
decreasing_by
  rw [card_sdiff_of_subset hqH]; have := card_pos.mpr (edges_nonempty q)
  have := card_le_card hqH; omega

/-- Each edge is either internal to `Z` or goes from `Z` to a mouth. -/
def JobEnds (H : ES) (Z M : Block) : Prop :=
  ∀ e ∈ H, ∃ x ∈ Z, ∃ y ∈ Z ∪ M, e = s(x,y)

/-- With no available segment, the near side is empty and each mouth
has at most one edge. This is one pairing over *all* its old neighbors. -/
private lemma odd_edges {R : ES} {Z M : Block} (hs : Simple R) (hd : Disjoint Z M)
    (he : JobEnds R Z M) (stop : ∀ q, Segment Z M q → ¬q.edges ⊆ R) : R.card ≤ M.card := by
  classical
  have hcross : R ⊆ cross R M Z := by
    intro e her
    obtain ⟨x, hx, y, hy, rfl⟩ := he e her
    rcases mem_union.mp hy with hy | hy
    · have hxy : x ≠ y := by rintro rfl; exact hs _ her (Sym2.mk_isDiag_iff.mpr rfl)
      let q : Path ℕ := ⟨x, [], y, by simp [hxy]⟩
      exfalso; apply stop q ⟨hx,hy,.inl rfl⟩
      simpa [q, Path.edges, Path.vs, pathEdges] using her
    · exact mem_cross.mpr ⟨y, hy, x, hx, swap_mem.mp her, Sym2.eq_swap⟩
  have hdeg (y : ℕ) (hy : y ∈ M) : (nb R y ∩ Z).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx z hz
    obtain ⟨hxe, hxZ⟩ := mem_inter.mp hx
    obtain ⟨hze, hzZ⟩ := mem_inter.mp hz
    by_contra hne
    have hxy : x ≠ y := fun h => disjoint_left.mp hd hxZ (h ▸ hy)
    have hyz : y ≠ z := fun h => disjoint_left.mp hd hzZ (h ▸ hy)
    let q : Path ℕ := ⟨x,[y],z,by simp [hxy, hyz, hne]⟩
    apply stop q ⟨hxZ, hzZ, .inr ⟨y, hy, rfl⟩⟩
    simpa [q, Path.edges, Path.vs, pathEdges, insert_subset_iff] using And.intro (swap_mem.mp (mem_nb.mp hxe)) (mem_nb.mp hze)
  calc
    _ ≤ (cross R M Z).card := card_le_card hcross
    _ ≤ ∑ y ∈ M, (nb R y ∩ Z).card := Thin.cross_size ..
    _ ≤ ∑ _ ∈ M, 1 := sum_le_sum hdeg
    _ = _ := by simp

/-- A short-path packing paying at most one singleton per mouth. -/
theorem pack_job (H : ES) (Z M : Block) (hs : Simple H) (hd : Disjoint Z M) (he : JobEnds H Z M) :
    ∃ P, Packed P H Z M ∧ (H \ pathBody P).card ≤ M.card := by
  obtain ⟨P, hp, stop⟩ := pack_maximal H Z M
  exact ⟨P, hp, odd_edges (hs.mono sdiff_subset) hd (fun e h => he e (mem_sdiff.mp h).1) stop⟩

end EG184.Batching
