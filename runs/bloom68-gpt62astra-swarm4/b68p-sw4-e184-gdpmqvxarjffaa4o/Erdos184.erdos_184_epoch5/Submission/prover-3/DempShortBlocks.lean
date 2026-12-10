import Submission.DemandBasic

/-!
# Distinct interior vertices for cutting paths

Use disjoint intervals of `L` interior indices on each original path.  Their
vertex sets satisfy Hall's condition: a vertex belongs to at most one interval
per path, and the paths containing it have distinct incident edges there.
-/

namespace Erdos184.Highmin
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {load L : ℕ}

/-- At most `degree v` members of an edge partition into nontrivial paths can
contain `v` (whether internally or at an endpoint). -/
theorem card_paths_containing_le_degree (q : PathFamily F load) (v : V) :
    (q.paths.filter (fun p => v ∈ p.vert)).card ≤ F.degree v := by
  classical
  rw [← F.card_incidenceFinset_eq_degree v]
  apply card_le_card_of_forall_subsingleton (fun (p : Stroke F) e => e ∈ p.edges)
  · intro p hp
    have hv : v ∈ p.walk.support := List.mem_toFinset.mp (mem_filter.mp hp).2
    obtain ⟨e, he, hve⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne p.ne)).mp hv
    exact ⟨e, (F.mem_incidenceFinset v e).mpr ⟨p.walk.edges_subset_edgeSet he, hve⟩,
      List.mem_toFinset.mpr he⟩
  · intro e _ p hp r hr
    by_contra hne
    exact disjoint_left.mp (q.disj p (mem_filter.mp hp.1).1 r (mem_filter.mp hr.1).1 hne)
      hp.2 hr.2

namespace Short

/-- Number of full interior blocks: endpoints are excluded, even if the
length of the path is a multiple of `L`. -/
def num (L : ℕ) (p : Stroke F) : ℕ := (p.walk.length - 1) / L

omit [Fintype V] in
lemma num_mul_lt (L : ℕ) (p : Stroke F) : num L p * L < p.walk.length := by
  have h₀ := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne p.ne (p := p.walk))
  have h : num L p * L ≤ p.walk.length - 1 := Nat.div_mul_le_self ..
  omega

omit [Fintype V] in
lemma length_le_succ_num_mul (hL : 0 < L) (p : Stroke F) :
    p.walk.length ≤ (num L p + 1) * L := by
  have h : p.walk.length - 1 < (num L p + 1) * L :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self _)
  omega

/-- A block remembers both the path and which full interior interval it is. -/
abbrev Block (q : PathFamily F load) (L : ℕ) := (p : q.paths) × Fin (num L p.val)

variable {q : PathFamily F load}

private def indices (b : Block q L) : Finset ℕ := Ioc (b.2.val * L) ((b.2.val + 1) * L)

private lemma index_le_length (b : Block q L) {i : ℕ} (hi : i ∈ indices b) :
    i ≤ b.1.val.walk.length :=
  (mem_Ioc.mp hi).2.trans ((Nat.mul_le_mul_right L b.2.isLt).trans (num_mul_lt L _).le)

private noncomputable def verts (b : Block q L) : Finset V :=
  (indices b).image b.1.val.walk.getVert

private lemma card_verts (b : Block q L) : (verts b).card = L := by
  unfold verts
  rw [card_image_of_injOn]
  · simp [indices, Nat.card_Ioc, Nat.add_one_mul]
  · intro i hi j hj h
    exact b.1.val.path.getVert_injOn (index_le_length b hi) (index_le_length b hj) h

private lemma verts_subset (b : Block q L) : verts b ⊆ b.1.val.vert := by
  rintro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact List.mem_toFinset.mpr (Walk.getVert_mem_support ..)

/-- With the path and vertex fixed there is at most one block. -/
private lemma block_eq {v : V} {a b : Block q L} (hp : a.1.val = b.1.val)
    (ha : v ∈ verts a) (hb : v ∈ verts b) : a = b := by
  obtain ⟨p, k⟩ := a
  obtain ⟨r, m⟩ := b
  obtain rfl : p = r := Subtype.ext hp
  obtain ⟨i, hi, hei⟩ := mem_image.mp ha
  obtain ⟨j, hj, hej⟩ := mem_image.mp hb
  have hij : i = j := p.val.path.getVert_injOn
    (index_le_length (q := q) ⟨p, k⟩ hi) (index_le_length (q := q) ⟨p, m⟩ hj) (hei.trans hej.symm)
  obtain rfl := hij
  change i ∈ Ioc (k.val * L) ((k.val+1)*L) at hi
  change i ∈ Ioc (m.val * L) ((m.val+1)*L) at hj
  rcases mem_Ioc.mp hi with ⟨h₁,h₂⟩
  rcases mem_Ioc.mp hj with ⟨h₃,h₄⟩
  congr 1
  apply Fin.ext
  rcases lt_trichotomy k.val m.val with h | h | h
  · exact (h₃.not_ge (h₂.trans (Nat.mul_le_mul_right L h))).elim
  · exact h
  · exact (h₁.not_ge (h₄.trans (Nat.mul_le_mul_right L h))).elim

/-- One cut index per full block; the associated vertices are distinct even
across different paths. -/
structure Cuts (q : PathFamily F load) (L : ℕ) where
  idx : Block q L → ℕ
  lo (b) : b.2.val * L < idx b
  hi (b) : idx b ≤ (b.2.val + 1) * L
  inj : Function.Injective fun b : Block q L => b.1.val.walk.getVert (idx b)

/-- Double-count the block-vertex incidences to apply Hall. -/
theorem exists_cuts (q : PathFamily F load) (hL : 0 < L) (hΔ : ∀ v, F.degree v ≤ L) :
    Nonempty (Cuts q L) := by
  classical
  have hall (s : Finset (Block q L)) : s.card ≤ (s.biUnion verts).card := by
    apply Nat.le_of_mul_le_mul_right (c := L) _ hL
    apply card_mul_le_card_mul (fun b v => v ∈ verts b)
    · intro b hb
      have he : (s.biUnion verts).bipartiteAbove (fun b v => v ∈ verts b) b = verts b := by
        ext v
        rw [mem_bipartiteAbove, and_iff_right_iff_imp]
        exact fun hv => mem_biUnion.mpr ⟨b, hb, hv⟩
      rw [he, card_verts]
    · intro v _
      refine le_trans ?_ ((card_paths_containing_le_degree q v).trans (hΔ v))
      apply card_le_card_of_injOn (fun b : Block q L => b.1.val)
      · intro b hb
        exact mem_filter.mpr ⟨b.1.property, verts_subset b (mem_filter.mp hb).2⟩
      · intro b hb c hc h
        exact block_eq h (mem_filter.mp hb).2 (mem_filter.mp hc).2
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' verts).mp hall
  choose i hi he using fun b => mem_image.mp (hmem b)
  refine ⟨⟨i, fun b => (mem_Ioc.mp (hi b)).1, fun b => (mem_Ioc.mp (hi b)).2, ?_⟩⟩
  intro a b h
  exact hf ((he a).symm.trans (h.trans (he b)))

end Short
end Erdos184.Highmin
