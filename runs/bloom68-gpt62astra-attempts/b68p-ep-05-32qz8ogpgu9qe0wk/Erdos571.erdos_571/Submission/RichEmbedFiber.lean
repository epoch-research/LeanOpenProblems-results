import Submission.PathBase

/-! Avoiding a finite set in the interior of a path from a rich fiber. -/
namespace Ex571.RichEmbed
open Finset

variable {V : Type} {G : SimpleGraph V} {A : Finset (List V)} {j B : ℕ}

private noncomputable def hits (A : Finset (List V)) (x y v : V) (i : ℕ) : Finset (List V) := by
  classical exact (Fiber A x y).filter fun p => p[i]? = some v

/-- At a prescribed interior position, the two overlapping pieces of the path belong to
prescribed light fibers. The overlap costs nothing: deleting it reconstructs the path. -/
private theorem card_hits (paths : Paths G j A) (bound : SegBound A j (j-1) B)
    (x y v : V) {i : ℕ} (hi : 1 ≤ i) (hij : i < j) : (hits A x y v i).card ≤ B^2 := by
  classical
  let P := Fiber (A.image (Seg 0 i)) x v
  let Q := Fiber (A.image (Seg i (j-i))) v y
  calc
    (hits A x y v i).card ≤ (P ×ˢ Q).card := by
      apply card_le_card_of_injOn fun (p : List V) => (p.take (i+1), p.drop i)
      · intro p h
        obtain ⟨hf, hv⟩ := mem_filter.mp h
        obtain ⟨hA, hx, hy⟩ := mem_filter.mp hf
        have hlen := (paths p hA).1
        have hsuf : Seg i (j-i) p = p.drop i := by
          apply List.take_of_length_le
          rw [List.length_drop, hlen]; omega
        apply mem_product.mpr
        constructor
        · apply mem_filter.mpr
          exact ⟨mem_image.mpr ⟨p, hA, by simp [Seg]⟩,
            by simpa [List.head?_take] using hx, by simp [List.getLast?_take, hv]⟩
        · apply mem_filter.mpr
          exact ⟨mem_image.mpr ⟨p, hA, hsuf⟩, by simpa using hv,
            by simpa [List.getLast?_drop, show ¬p.length ≤ i by omega] using hy⟩
      · intro p _ q _ he
        have h := congrArg (fun z : List V × List V => z.1 ++ z.2.tail) he
        simpa only [List.tail_drop, List.take_append_drop] using h
    _ = P.card * Q.card := card_product ..
    _ ≤ B^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (bound 0 i hi (by omega) (by omega) x v)
        (bound i (j-i) (by omega) (by omega) (by omega) v y)

/-- A rich fiber supplies a backwards path with its two ends removed. Only the internal
positions count towards the cost of avoiding `U`; `x` and `y` may themselves be in `U`. -/
theorem fresh_link (paths : Paths G j A) (bound : SegBound A j (j-1) B) (hj : 2 ≤ j)
    (x y : V) (U : Finset V) (rich : U.card * (j-1) * B^2 < (Fiber A x y).card) :
    ∃ q : List V, q.length = j-1 ∧ q.Nodup ∧ (y :: q ++ [x]).IsChain G.Adj ∧
      ∀ v ∈ q, v ∉ U := by
  classical
  let I := U ×ˢ range (j-1)
  let blocked := I.biUnion fun a => hits A x y a.1 (a.2+1)
  have hblocked : blocked.card ≤ U.card * (j-1) * B^2 := by
    calc
      _ ≤ I.card * B^2 := card_biUnion_le_card_mul _ _ _ (by
        intro a ha
        obtain ⟨_, hi⟩ := mem_product.mp ha
        have hai := mem_range.mp hi
        exact card_hits paths bound _ _ _ (by omega) (by omega))
      _ = _ := by simp [I]
  obtain ⟨p, hp, hfree⟩ := exists_mem_notMem_of_card_lt_card (hblocked.trans_lt rich)
  obtain ⟨hA, hx, hy⟩ := mem_filter.mp hp
  obtain ⟨hlen, hnd, hc⟩ := paths p hA
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hx
  have ht : t ≠ [] := by rintro rfl; simp at hlen; omega
  rw [List.getLast?_cons_of_ne_nil ht] at hy
  obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  have hq : q.length = j-1 := by simp at hlen; omega
  refine ⟨q.reverse, by simpa using hq, List.nodup_reverse.mpr
    ((List.nodup_append'.mp (List.nodup_cons.mp hnd).2).1), ?_, ?_⟩
  · have hr : (x :: (q ++ [y])).reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (hc.imp (fun _ _ hab => hab.symm))
    simpa [List.reverse_cons] using hr
  · intro v hv hU
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mp hv)
    apply hfree
    apply mem_biUnion.mpr
    refine ⟨(v, i), mem_product.mpr ⟨hU, mem_range.mpr (hi.trans_le hq.le)⟩, ?_⟩
    apply mem_filter.mpr
    exact ⟨hp, by simpa [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] using he⟩

end Ex571.RichEmbed
