import Submission.Routing.Hops
import Submission.Routing.Estimates

/-! Degree and exclusion counts. We may forbid every edge incident to a
heavy vertex: its entire star costs at most the ambient order, and each
forbidden edge spoils at most one member of a stored family. -/

noncomputable section
open Finset
namespace EG.Routing
variable {V : Type*} [Fintype V]

def heavy (F : ES V) (d : ℕ) : Finset V := univ.filter fun x => d < load F x

lemma heavy_count (F : ES V) (d : ℕ) : (heavy F d).card*d ≤ 2*F.card := by
  classical
  rw [Nat.mul_comm 2]
  apply card_mul_le_card_mul (fun (v : V) (e : Sym2 V) => v ∈ e)
  · intro x hx; exact (mem_filter.mp hx).2.le
  · intro e _
    calc ((heavy F d).bipartiteBelow _ e).card ≤ e.toFinset.card := by
           apply card_le_card; intro x hx; exact Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
         _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

open Classical in
private def star (x : V) : ES V := univ.image fun z => s(x,z)

private lemma mem_star {x : V} {e : Sym2 V} (hx : x ∈ e) : e ∈ star x := by
  classical
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact mem_image_of_mem _ (mem_univ z)

open Classical in
private def spoiled (F : ES V) (d : ℕ) : ES V := F ∪ (heavy F d).biUnion star

private lemma spoiled_card (F : ES V) (d : ℕ) :
    (spoiled F d).card ≤ F.card + (heavy F d).card * Fintype.card V := by
  classical
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le_card_mul
  intro x _; exact card_image_le.trans card_univ.le

omit [Fintype V] in
/-- A set hitting every member of a separated family has at least its cardinality. -/
private lemma exists_disjoint (P : Finset (Hop V)) (hd : (P : Set (Hop V)).PairwiseDisjoint Hop.edges)
    (K : ES V) (hk : K.card < P.card) : ∃ t ∈ P, Disjoint t.edges K := by
  classical
  by_contra! h
  have hb : P.card * 1 ≤ K.card * 1 := by
    apply card_mul_le_card_mul (fun (t : Hop V) (e : Sym2 V) => e ∈ t.edges)
    · intro t ht
      obtain ⟨e,he,heK⟩ := not_disjoint_iff.mp (h t ht)
      exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heK,he⟩⟩
    · intro e _
      apply card_le_one_iff.mpr
      intro u v hu hv
      obtain ⟨hu,heu⟩ := mem_filter.mp hu
      obtain ⟨hv,hev⟩ := mem_filter.mp hv
      exact of_not_not fun hne => disjoint_left.mp (hd hu hv hne) heu hev
  simp only [Nat.mul_one] at hb
  exact hk.not_ge hb

lemma fresh_member {m : ℕ} (hm : 1024 ≤ m) (hn : Fintype.card V ≤ m^1000001)
    (P : Finset (Hop V)) (hd : (P : Set (Hop V)).PairwiseDisjoint Hop.edges)
    (hsize : m^1109000 ≤ P.card) (F : ES V) (hf : F.card ≤ m^1007200) :
    ∃ t ∈ P, Disjoint t.edges F ∧ ∀ x ∈ t.verts, load F x ≤ m^920000 := by
  classical
  have hh : (heavy F (m^920000)).card ≤ m^87201 := heavy_budget (f := 1007200) hm
    ((heavy_count ..).trans (Nat.mul_le_mul_left _ hf)) (by decide)
  have hcard : (spoiled F (m^920000)).card < P.card := calc
    _ ≤ F.card + (heavy F (m^920000)).card * Fintype.card V := spoiled_card ..
    _ ≤ m^1007200 + m^87201*m^1000001 := Nat.add_le_add hf (Nat.mul_le_mul hh hn)
    _ < m^1109000 := spoil_budget hm
    _ ≤ P.card := hsize
  obtain ⟨t,ht,hdis⟩ := exists_disjoint P hd _ hcard
  refine ⟨t,ht,hdis.mono_right subset_union_left,?_⟩
  intro x hx; by_contra! h
  obtain ⟨e,he,hxe⟩ := Hop.incident hx
  exact disjoint_left.mp hdis he (mem_union_right _ (mem_biUnion.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ x,h⟩,mem_star hxe⟩))

end EG.Routing
