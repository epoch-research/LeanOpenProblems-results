import Submission.LightPath

/-! Multiplicity bounds for paths in a fixed cap fiber. -/
namespace Ex571.Light
open Finset

variable {V : Type} {G : SimpleGraph V} {A : Finset (List V)}

open Classical in
/-- Splitting at a fixed vertex in a fixed position injects the full paths into a
product of two segment fibers. Both segment lengths must be covered by `SegBound`. -/
theorem split_fiber_bound {j m B : ℕ} (paths : Paths G j A)
    (bound : SegBound A j m B) (s z t : V) (i : ℕ) (hi : 1 ≤ i) (hij : i < j)
    (hpre : i ≤ m) (hsuf : j-i ≤ m) :
    ((Fiber A s t).filter fun p => p[i]? = some z).card ≤ B^2 := by
  classical
  let P := Fiber (A.image (Seg 0 i)) s z
  let Q := Fiber (A.image (Seg i (j-i))) z t
  calc
    _ ≤ (P ×ˢ Q).card := by
      apply card_le_card_of_injOn fun (p : List V) => (p.take (i+1), p.drop i)
      · intro p hp
        obtain ⟨hf, hz⟩ := mem_filter.mp hp
        obtain ⟨ha, hs, ht⟩ := mem_filter.mp hf
        have plen := (paths p ha).1
        have hsuf' : Seg i (j-i) p = p.drop i := by
          apply List.take_of_length_le
          rw [List.length_drop, plen]; omega
        apply mem_product.mpr
        exact ⟨mem_filter.mpr ⟨mem_image.mpr ⟨p, ha, by simp [Seg]⟩,
            by simpa [List.head?_take] using hs, by simp [List.getLast?_take, hz]⟩,
          mem_filter.mpr ⟨mem_image.mpr ⟨p, ha, hsuf'⟩, by simpa using hz,
            by simpa [List.getLast?_drop, show ¬p.length ≤ i by omega] using ht⟩⟩
      · intro p _ r _ h
        have := congrArg (fun w : List V × List V => w.1 ++ w.2.tail) h
        simpa only [List.tail_drop, List.take_append_drop] using this
    _ = P.card * Q.card := card_product ..
    _ ≤ B^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (bound 0 i hi (by omega) hpre s z)
        (bound i (j-i) (by omega) (by omega) hsuf z t)

variable {k B : ℕ} {P : Finset (Link V)} {s t : V}

open Classical in
/-- Dropping the common caps injects the paths with prescribed branches into one
fiber of the length-`k` segment at position 1. -/
theorem edge_fiber_bound (hk : 1 ≤ k) (paths : Paths G (k+2) A)
    (bound : SegBound A (k+2) k B) (memA : ∀ q ∈ P, q.path s t ∈ A) (e : V × V) :
    (P.filter fun q => q.edge = e).card ≤ B := by
  classical
  apply le_trans _ (bound 1 k hk (by omega) le_rfl e.1 e.2)
  apply card_le_card_of_injOn Link.between
  · intro q h
    obtain ⟨hq, rfl⟩ := mem_filter.mp h
    have hp := memA q hq
    have plen := (paths _ hp).1
    have hl : q.between.length = k+1 := by simp [Link.path] at plen; omega
    have he : Seg 1 k (q.path s t) = q.between := List.take_left' hl
    exact mem_filter.mpr ⟨mem_image.mpr ⟨_, hp, he⟩, q.head_between, q.last_between⟩
  · exact Link.between_injective.injOn

open Classical in
/-- In link coordinates the `i`-th middle vertex has full-path position `i+2`. -/
theorem mid_fiber_bound (paths : Paths G (k+2) A) (bound : SegBound A (k+2) k B)
    (memA : ∀ q ∈ P, q.path s t ∈ A) (z : V) {i : ℕ} (hi : i < k-1) :
    (P.filter fun q => q.mid[i]? = some z).card ≤ B^2 := by
  classical
  apply le_trans _ (split_fiber_bound paths bound s z t (i+2) (by omega) (by omega)
    (by omega) (by omega))
  apply card_le_card_of_injOn fun q : Link V => q.path s t
  · intro q h
    obtain ⟨hq, hz⟩ := mem_filter.mp h
    have ha := memA q hq
    have hl := (valid_of_path paths ha).len
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨ha, rfl, q.last_path s t⟩, ?_⟩
    have hi' : i < q.mid.length := by omega
    simpa [Link.path, Link.between, List.append_assoc, List.getElem?_append_left hi'] using hz
  · exact (Link.path_injective s t).injOn

/-- The closed conflict neighborhood of `q` consists of links with the same shadow
edge and links hitting a middle vertex of `q`. Each hit is charged to its position. -/
def Conflict (q r : Link V) : Prop := q.edge = r.edge ∨ ¬ q.mid.Disjoint r.mid

open Classical in
theorem conflict_bound (hk : 1 ≤ k) (paths : Paths G (k+2) A) (bound : SegBound A (k+2) k B)
    (memA : ∀ q ∈ P, q.path s t ∈ A) (q : Link V) (hq : q ∈ P) :
    (P.filter (Conflict q)).card ≤ B+(k-1)^2*B^2 := by
  classical
  let I := q.mid.toFinset ×ˢ range (k-1)
  let hit (a : V × ℕ) := P.filter fun r => r.mid[a.2]? = some a.1
  let dup := P.filter fun r => r.edge = q.edge
  have covers : P.filter (Conflict q) ⊆ dup ∪ I.biUnion hit := by
    intro r hr
    obtain ⟨hrP, eq | meets⟩ := mem_filter.mp hr
    · exact mem_union_left _ (mem_filter.mpr ⟨hrP, eq.symm⟩)
    · apply mem_union_right _
      have hex : ∃ v ∈ q.mid, v ∈ r.mid := by
        by_contra! h
        exact meets (fun v hv hv' => h v hv hv')
      obtain ⟨v, hvq, hvr⟩ := hex
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hvr
      have rlen := (valid_of_path paths (memA r hrP)).len
      exact mem_biUnion.mpr ⟨(v,i), mem_product.mpr ⟨List.mem_toFinset.mpr hvq,
        mem_range.mpr (by omega)⟩, mem_filter.mpr ⟨hrP, by
          simpa [List.getElem?_eq_getElem hi] using he⟩⟩
  have v := valid_of_path paths (memA q hq)
  have hI : I.card = (k-1)^2 := by simp [I, List.toFinset_card_of_nodup v.mid_nodup, v.len, pow_two]
  calc
    _ ≤ (dup ∪ I.biUnion hit).card := card_le_card covers
    _ ≤ dup.card + (I.biUnion hit).card := card_union_le ..
    _ ≤ B + I.card * B^2 := Nat.add_le_add (edge_fiber_bound hk paths bound memA _)
      (card_biUnion_le_card_mul _ _ _ fun a ha => mid_fiber_bound paths bound memA a.1
        (mem_range.mp (mem_product.mp ha).2))
    _ = _ := by rw [hI]

end Ex571.Light
