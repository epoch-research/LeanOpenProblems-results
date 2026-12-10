import Submission.PathBase

/-! Taking a segment preserves all the bounds on its subsegments. A rich part is a
union of whole endpoint fibers, so its richness is measured *inside* that part. -/
namespace Ex571.Sieve
open Finset

variable {V : Type} {G : SimpleGraph V} {A S T : Finset (List V)} {s i j m B M : ℕ}

theorem paths_shrink (h : T ⊆ A) (paths : Paths G s A) : Paths G s T :=
  fun p hp => paths p (h hp)

private theorem fiber_subset (h : S ⊆ T) (x y : V) : Fiber S x y ⊆ Fiber T x y := by
  classical exact filter_subset_filter _ h

theorem bound_shrink (h : T ⊆ A) (bound : SegBound A s m B) : SegBound T s m B := by
  classical
  intro i l hl hil hm x y
  exact (card_le_card (fiber_subset (image_subset_image h) x y)).trans (bound i l hl hil hm x y)

open Classical in
theorem segment_paths (paths : Paths G s A) (hij : i+j ≤ s) : Paths G j (A.image (Seg i j)) := by
  classical
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  obtain ⟨hlen, hnd, hc⟩ := paths p hp
  exact ⟨List.length_take_of_le (by rw [List.length_drop, hlen]; omega),
    (List.take_sublist ..).nodup ((List.drop_sublist ..).nodup hnd), (hc.drop i).take (j+1)⟩

private theorem segment_segment (p : List V) {a l : ℕ} (h : a+l ≤ j) :
    Seg a l (Seg i j p) = Seg (i+a) l p := by
  simp only [Seg, List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (show l+1 ≤ j+1-a by omega)]

open Classical in
theorem segment_bound (bound : SegBound A s m B) (hij : i+j ≤ s) :
    SegBound (A.image (Seg i j)) j m B := by
  classical
  intro a l hl hal hm x y
  have sub : (A.image (Seg i j)).image (Seg a l) ⊆ A.image (Seg (i+a) l) := by
    intro q hq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    rw [segment_segment p hal]
    exact mem_image_of_mem _ hp
  exact (card_le_card (fiber_subset sub x y)).trans (bound (i+a) l hl (by omega) hm x y)

/-- An ordered pair of endpoints determines its entire length-one segment. -/
theorem one_bound (paths : Paths G s A) : SegBound A s 1 1 := by
  classical
  intro i l hlo hil hhi x y
  have he : l = 1 := by omega
  subst l
  calc
    _ ≤ ({[x,y]} : Finset (List V)).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hs, hx, hy⟩ := mem_filter.mp hp
      obtain ⟨v,w,rfl⟩ := List.length_eq_two.mp ((segment_paths paths hil) p hs).1
      have hv : v = x := by simpa using hx
      have hw : w = y := by simpa using hy
      simp [hv, hw]
    _ = 1 := card_singleton _

/-- Keep all paths whose ordered endpoint fiber has size at least `M`. -/
noncomputable def heavyPart (S : Finset (List V)) (M : ℕ) : Finset (List V) := by
  classical exact S.filter fun p => M ≤ (S.filter fun q => q.head? = p.head? ∧ q.getLast? = p.getLast?).card

theorem heavyPart_subset : heavyPart S M ⊆ S := by classical exact filter_subset ..

private theorem mem_heavyPart {p : List V} {x y : V} (hp : p ∈ S) (hx : p.head? = some x)
    (hy : p.getLast? = some y) : p ∈ heavyPart S M ↔ M ≤ (Fiber S x y).card := by
  classical simp [heavyPart, hp, hx, hy, Fiber]

theorem rich_heavyPart : Rich (heavyPart S M) M := by
  classical
  intro p hp x y hx hy
  have hlarge := (mem_heavyPart (heavyPart_subset hp) hx hy).mp hp
  apply hlarge.trans (card_le_card ?_)
  intro q hq
  obtain ⟨hs, hqx, hqy⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(mem_heavyPart hs hqx hqy).mpr hlarge, hqx, hqy⟩

/-- In a subfamily avoiding the heavy part, each nonempty fiber was already small in `S`. -/
theorem light_of_avoiding (sub : T ⊆ S) (avoid : ∀ p ∈ T, p ∉ heavyPart S M) (x y : V) :
    (Fiber T x y).card ≤ M := by
  classical
  by_cases hn : (Fiber T x y).Nonempty
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨ht, hx, hy⟩ := mem_filter.mp hp
    have hsmall := mt (mem_heavyPart (sub ht) hx hy).mpr (avoid p ht)
    exact (card_le_card (fiber_subset sub x y)).trans (le_of_lt (lt_of_not_ge hsmall))
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Ex571.Sieve
