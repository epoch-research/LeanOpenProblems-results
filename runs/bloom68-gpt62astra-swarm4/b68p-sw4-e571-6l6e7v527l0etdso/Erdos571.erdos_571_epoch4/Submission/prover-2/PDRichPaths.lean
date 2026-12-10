import Submission.PDRichExtract

/-! # Constructing clean paths with an arbitrary prescribed excess length -/

namespace Erdos571.PDRich

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {j b t k B : ℕ} {A : Finset (PDW V j)}

/-- Interior position, with exactly `L-1` possible indices. -/
def inside {L : ℕ} (i : Fin (L-1)) : Fin (L+1) := ⟨i.val+1,by omega⟩

theorem inside_inj (L) : Injective (@inside L) := fun _ _ h ↦
  Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- Actual vertex labels used internally by a tuple. -/
noncomputable def interior {L : ℕ} (p : PDW V L) : Finset V := univ.image (p ∘ inside)

omit [Fintype V] in
@[simp] theorem mem_interior {L : ℕ} (p : PDW V L) (z : V) :
    z ∈ interior p ↔ ∃ i, p (inside i) = z := by simp [interior]

private theorem heavy_avoid {x y : V} (hj : 2 ≤ j) (hp : PDProperBound A B)
    (hx : b < (pdFib A x y).card) (hb : (j-1)*k*(B*B) ≤ b) (H : Finset V) (hH : H.card ≤ k) :
    ∃ p ∈ pdFib A x y, ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ H := by
  classical
  let bad (i : Fin (j-1)) (z : V) := (pdFib A x y).filter fun p ↦ p (inside i) = z
  let Q := univ.biUnion fun i ↦ H.biUnion (bad i)
  have small (i z) : (bad i z).card ≤ B*B :=
    pin hp (i := i.val+1) (by omega) (by omega) x y z
  have cut : Q.card ≤ b := calc
    _ ≤ (univ : Finset (Fin (j-1))).card * (k*(B*B)) :=
      card_biUnion_le_card_mul _ _ _ (fun i _ ↦
        (card_biUnion_le_card_mul _ _ _ (fun z _ ↦ small i z)).trans (Nat.mul_le_mul_right _ hH))
    _ ≤ _ := by simpa [mul_assoc] using hb
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card (cut.trans_lt hx)
  refine ⟨p,hp,fun i hi hi' hz ↦ hn ?_⟩
  let s : Fin (j-1) := ⟨i.val-1,by omega⟩
  have he : inside s = i := Fin.ext (by change i.val-1+1 = _; omega)
  exact mem_biUnion.mpr ⟨s,mem_univ _,mem_biUnion.mpr ⟨_,hz,mem_filter.mpr ⟨hp,by rw [he]⟩⟩⟩

namespace CoreData

/-- A receiver in shore `s` can reach the common-rich shore in `s` further
steps. Alternating uses actual adjacency in the host, not formal-copy equality. -/
noncomputable def shore (C : CoreData G A b t k) (s : ℕ) : Finset V :=
  if s % 2 = 0 then C.Y else C.Z

omit [DecidableEq V] in
theorem shore_ne (C : CoreData G A b t k) (s : ℕ) : (C.shore s).Nonempty := by
  unfold shore; split <;> first | exact C.ny | exact C.nz

open Classical in
omit [DecidableEq V] in
theorem extend (C : CoreData G A b t k) (s : ℕ) (v : V) (hv : v ∈ C.shore (s+1)) :
    k < ((C.shore s).filter (G.Adj v)).card := by
  by_cases h : s%2=0
  · simpa [shore,h] using C.degZ v (by simpa [shore,show (s+1)%2 ≠ 0 by omega] using hv)
  · have hh := C.degY v (by simpa [shore,show (s+1)%2 = 0 by omega] using hv)
    simpa only [shore, if_neg h, G.adj_comm v] using hh

omit [DecidableEq V] in
theorem shore_large (C : CoreData G A b t k) (s : ℕ) : k < (C.shore s).card := by
  classical
  obtain ⟨v,hv⟩ := C.shore_ne (s+1)
  exact (C.extend s v hv).trans_le (card_filter_le ..)

/-- From any packet left to any receiver in the `s`-shore, produce a simple
path of length `j+s` avoiding a given reservation internally. Induct backwards
from the receiver; no separate construction/concatenation of tails is needed. -/
theorem freshPath (C : CoreData G A b t k) (hj : 2 ≤ j) (hA : A ⊆ pdPaths G j)
    (hB : PDProperBound A B) (hb : (j-1)*k*(B*B) ≤ b) (u : V) (hu : u ∈ C.left)
    (s : ℕ) (v : V) (hv : v ∈ C.shore s) (H : Finset V) (hs : H.card+s ≤ k)
    (hvH : v ∈ H) (huH : u ∈ H) (hne : u ≠ v) :
    ∃ p ∈ pdPaths G (j+s), p 0 = u ∧ p (Fin.last (j+s)) = v ∧
      ∀ i : Fin (j+s+1), 0 < i.val → i.val < j+s → p i ∉ H := by
  classical
  induction s generalizing v H with
  | zero =>
    obtain ⟨p,hp,hi⟩ := heavy_avoid hj hB (C.rich u hu v (by simpa [shore] using hv)) hb H (by omega)
    obtain ⟨hp,h0,hL⟩ := mem_pdFib.mp hp
    exact ⟨p,hA hp,h0,hL,hi⟩
  | succ s ih =>
    obtain ⟨w,hw,hwH⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (by omega : H.card ≤ k) (C.extend s v hv))
    obtain ⟨hw,hadj⟩ := mem_filter.mp hw
    obtain ⟨p,hp,h0,hL,havoid⟩ := ih w hw (insert w H) (by have := card_insert_le w H; omega)
      (mem_insert_self ..) (mem_insert_of_mem huH) (fun h ↦ hwH (h ▸ huH))
    have hvr : v ∉ Set.range p := by
      rintro ⟨i,hi⟩
      by_cases h : i.val = 0
      · rw [show i = 0 from Fin.ext h, h0] at hi; exact hne hi
      by_cases h' : i.val = j+s
      · rw [show i = Fin.last (j+s) from Fin.ext h',hL] at hi; exact hadj.ne hi.symm
      exact havoid i (by omega) (by have := i.isLt; omega) (hi ▸ mem_insert_of_mem hvH)
    refine ⟨Fin.snoc (α := fun _ ↦ V) p v, pdSnoc_mem_paths hp (hL ▸ hadj.symm) hvr, ?_,
      Fin.snoc_last .., ?_⟩
    · simpa only [← Fin.castSucc_zero (n := j+s+1), Fin.snoc_castSucc] using h0
    · intro i hi hi'
      let i' : Fin (j+s+1) := ⟨i.val,by omega⟩
      have he : i = i'.castSucc := Fin.ext rfl
      rw [he, Fin.snoc_castSucc]
      by_cases hl : i.val = j+s
      · rw [show i' = Fin.last (j+s) from Fin.ext hl,hL]; exact hwH
      · exact fun hm ↦ havoid i' hi (by change i.val < _; omega) (mem_insert_of_mem hm)

end CoreData

omit [Fintype V] in
/-- Pack one object for every index, disjoint in its designated interior.
Only the bounded-size reservation has to be handled by the object constructor. -/
theorem pack {I P : Type*} [Fintype I] [Nonempty P] (used : P → Finset V)
    (ok : I → P → Prop) (cost : ℕ) (hcost : ∀ p, (used p).card ≤ cost)
    (base : Finset V) (avail : ∀ i (H : Finset V), base ⊆ H →
      H.card ≤ base.card + Fintype.card I*cost → ∃ p, ok i p ∧ Disjoint (used p) H) :
    ∃ q : I → P, (∀ i, ok i (q i)) ∧ (∀ i, Disjoint (used (q i)) base) ∧
      ∀ i j, i ≠ j → Disjoint (used (q i)) (used (q j)) := by
  classical
  suffices h : ∀ S : Finset I, ∃ q : I → P, (∀ i ∈ S, ok i (q i) ∧ Disjoint (used (q i)) base) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (used (q i)) (used (q j)) by
    obtain ⟨q,hq,hd⟩ := h univ
    exact ⟨q, fun i ↦ (hq i (mem_univ _)).1,fun i ↦ (hq i (mem_univ _)).2,
      fun i j ↦ hd i (mem_univ _) j (mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ Classical.arbitrary P, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨q,ho,hd⟩ := ih
    let D := S.biUnion (used ∘ q)
    have hD : D.card ≤ Fintype.card I*cost :=
      (card_biUnion_le_card_mul _ _ _ (fun j _ ↦ hcost (q j))).trans (Nat.mul_le_mul_right _ (card_le_univ S))
    obtain ⟨p,hp,ha⟩ := avail i (base ∪ D) subset_union_left
      ((card_union_le ..).trans (Nat.add_le_add_left hD _))
    obtain ⟨ha,hb⟩ := disjoint_union_right.mp ha
    have clean (j) (hj : j ∈ S) : Disjoint (used p) (used (q j)) :=
      disjoint_of_subset_right (subset_biUnion_of_mem (used ∘ q) hj) hb
    refine ⟨fun j ↦ if j=i then p else q j, ?_, ?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl | hm
      · simpa using And.intro hp ha
      · simpa [ne_of_mem_of_not_mem hm hi] using ho j hm
    · intro j hj l hl hne
      by_cases hji : j = i
      · subst j
        simpa [hne.symm] using clean l ((mem_insert.mp hl).resolve_left hne.symm)
      · have hjS := (mem_insert.mp hj).resolve_left hji
        by_cases hli : l = i
        · subst l; simpa [hji] using (clean j hjS).symm
        · simpa [hji,hli] using hd j hjS l ((mem_insert.mp hl).resolve_left hli) hne

end Erdos571.PDRich
