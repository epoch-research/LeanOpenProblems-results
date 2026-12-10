import Submission.Peel713Books

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Packing-to-options API for the independent W lemma
The option index at a vertex is the *other physical spine end*. Either
orientation is allowed. Its candidate label set is the full twenty-vertex
sheet. For a fixed physical label the total load over all options of all
centres is at most twice its ordinary graph degree. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*}

def sheet (b : Book V) := univ.map b
@[simp] theorem card_sheet (b : Book V) : (sheet b).card = 20 := by rw [sheet,card_map,card_univ]; decide

def atSpine (P : Finset (Book V)) (x : V) := P.filter fun b => x ∈ ends b
def other (x : V) (b : Book V) : V := if b .l = x then b .r else b .l
def options (P : Finset (Book V)) (x : V) := (atSpine P x).image (other x)
def labels (P : Finset (Book V)) (x o : V) := ((atSpine P x).filter fun b => other x b = o).biUnion sheet

theorem eq_of_shared_edge {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P)
    {a b} (ha : a ∈ P) (hb : b ∈ P) {e : Sym2 V} (he : e ∈ bookEdges a) (he' : e ∈ bookEdges b) : a = b := by
  by_contra h; exact Finset.disjoint_left.mp (hp.2 ha hb h) he he'

theorem orient {b : Book V} {x : V} (hx : x ∈ ends b) :
    b .l = x ∧ b .r = other x b ∨ b .r = x ∧ b .l = other x b := by
  have hne := b.injective.ne (by decide : BRole.l ≠ .r)
  rcases (show x = b .l ∨ x = b .r by simpa [ends] using hx) with rfl|rfl <;> simp [other,hne]

theorem edge_other {b : Book V} {x : V} (hx : x ∈ ends b) : s(x,other x b) ∈ bookEdges b := by
  rcases orient hx with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [← h',← h]
  exact spine_mem _; rw [Sym2.eq_swap]; exact spine_mem _

private theorem other_inj {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (x : V) :
    Set.InjOn (other x) (atSpine P x : Set (Book V)) := by
  intro a ha b hb h; have ⟨ha,ha'⟩ := mem_filter.mp ha; have ⟨hb,hb'⟩ := mem_filter.mp hb
  exact eq_of_shared_edge hp ha hb (edge_other ha') (by rw [h]; exact edge_other hb')

theorem card_options {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (x : V) :
    (options P x).card = spineCount P x := card_image_of_injOn (other_inj hp x)

theorem option_book {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) {x o : V} (ho : o ∈ options P x) :
    ∃ b ∈ P, Valid G b ∧ ((b .l = x ∧ b .r = o) ∨ (b .r = x ∧ b .l = o)) ∧ labels P x o = sheet b := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ho
  have hbP := (mem_filter.mp hb).1
  refine ⟨b,hbP,hp.1 _ hbP,orient (mem_filter.mp hb).2,?_⟩
  ext v; constructor
  · intro hv; obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
    have e := other_inj hp x (mem_filter.mp hc).1 hb (mem_filter.mp hc).2
    exact e ▸ hvc
  · intro hv; exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨hb,rfl⟩,hv⟩

theorem labels_card_le {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (x o : V) :
    (labels P x o).card ≤ 20 := by
  by_cases ho : o ∈ options P x
  · obtain ⟨b,_,_,_,h⟩ := option_book hp ho; rw [h,card_sheet]
  · have hz : labels P x o = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hv => by
      obtain ⟨b,hb,_⟩ := mem_biUnion.mp hv; exact ho (mem_image.mpr ⟨b,(mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
    simp [hz]

private theorem hits_edge (b : Book V) {v : V} (h : v ∈ sheet b) : ∃ e ∈ bookEdges b, v ∈ e := by
  obtain ⟨i,_,rfl⟩ := mem_map.mp h
  have each : ∀ i : BRole, ∃ j k : BRole, arc j k ∧ (i=j ∨ i=k) := by decide
  obtain ⟨j,k,hjk,h⟩ := each i
  refine ⟨s(b j,b k),mem_image.mpr ⟨(j,k),mem_filter.mpr ⟨mem_univ _,hjk⟩,rfl⟩,?_⟩
  rcases h with rfl|rfl <;> simp

variable [Fintype V]

/-- Unlike the corresponding bound for spine ends alone, this counts *all*
packed books through `v`, even when `v` is internal to one of the pages. -/
theorem books_through_le {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (v : V) :
    (P.filter fun b => v ∈ sheet b).card ≤ G.degree v := by
  let edge (b : Book V) := if h : v ∈ sheet b then (hits_edge b h).choose else s(v,v)
  have good {b : Book V} (h : v ∈ sheet b) : edge b ∈ bookEdges b ∧ v ∈ edge b := by
    simpa [edge,h] using (hits_edge b h).choose_spec
  rw [← G.card_incidenceFinset_eq_degree]; apply card_le_card_of_injOn edge
  · intro b hb; obtain ⟨hb,hv⟩ := mem_filter.mp hb
    exact (G.mem_incidenceFinset v _).mpr ⟨(valid_edges_iff _ _).mp (hp.1 _ hb) (good hv).1,(good hv).2⟩
  · intro b hb c hc he; exact eq_of_shared_edge hp (mem_filter.mp hb).1 (mem_filter.mp hc).1 (good (mem_filter.mp hb).2).1 (he.symm ▸ (good (mem_filter.mp hc).2).1)

/-- Exact congestion convention used by the spine-option selection API: a
label in one packed book contributes at most once at each of its two ends. -/
theorem option_congestion {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (U : Finset V) (v : V) :
    (∑ x ∈ U, ((options P x).filter fun o => v ∈ labels P x o).card) ≤ 2*G.degree v := by
  let T := P.filter fun b => v ∈ sheet b
  have row (x : V) : ((options P x).filter fun o => v ∈ labels P x o).card ≤ spineCount T x := by
    have sub : (options P x).filter (fun o => v ∈ labels P x o) ⊆ options T x := by
      intro o ho; obtain ⟨b,hb,hv⟩ := mem_biUnion.mp (mem_filter.mp ho).2
      obtain ⟨hm,he⟩ := mem_filter.mp hb; obtain ⟨hP,hx⟩ := mem_filter.mp hm
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr ⟨hP,hv⟩,hx⟩,he⟩
    exact (card_le_card sub).trans card_image_le
  calc
    _ ≤ ∑ x ∈ U, spineCount T x := sum_le_sum fun x _ => row x
    _ ≤ ∑ x, spineCount T x := sum_le_sum_of_subset (subset_univ U)
    _ = 2*T.card := sum_spineCount univ T (fun _ _ => subset_univ _)
    _ ≤ _ := Nat.mul_le_mul_left _ (books_through_le hp v)

end
end Erdos713.Peel
