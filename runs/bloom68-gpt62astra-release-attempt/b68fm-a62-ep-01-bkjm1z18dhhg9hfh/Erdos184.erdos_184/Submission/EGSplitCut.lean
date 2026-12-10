import Submission.EGSplitCycle
import Submission.EGSplitCount

/-! Closing a shortest return segment by exchanging exits. -/

namespace EG.Split

open Finset

variable {E : Edges}

/-- A forward-closed finite subset of a permutation is backward-closed too. -/
private theorem closed_iff (f : Equiv.Perm E) (s : Finset E) (hs : ∀ e ∈ s, f e ∈ s)
    (e : E) : f e ∈ s ↔ e ∈ s := by
  classical
  have him : s.image f = s := eq_of_subset_of_card_le (image_subset_iff.mpr hs)
    (card_image_of_injective s f.injective).symm.le
  refine ⟨fun he => ?_, hs e⟩
  rw [← him] at he
  obtain ⟨x, hx, hxe⟩ := mem_image.mp he
  exact f.injective hxe ▸ hx

/-- Swap the arrival before position `0` with the last arrival of the segment.
The segment is now closed, and its complement still has a successor permutation.
Closing costs at most one descent, while the removed segment contains at least two. -/
theorem Segment.peel {o : Orient E} {f : Equiv.Perm E} {s : Finset E} (c : Segment o f s)
    (A : Set ℕ) (ac : Across A E) (hf : ∀ e, o.src (f e) = o.dst e)
    (hs : ∀ e ∈ s, f e ∈ s) :
    ∃ g : Equiv.Perm E, (∀ e, o.src (g e) = o.dst e) ∧
      (∀ e ∈ s \ c.edges, g e ∈ s \ c.edges) ∧ tally o g (s \ c.edges) + 1 ≤ tally o f s := by
  classical
  let a := f.symm (c.edge 0)
  let b := c.edge (c.len-1)
  have ha : f a = c.edge 0 := f.apply_symm_apply _
  have hb : f b = c.edge c.len := by
    have ht : c.len-1+1 = c.len := by have := c.pos; omega
    exact (c.step _).trans (congrArg c.edge ht)
  have has : a ∈ s := (closed_iff f s hs a).mp (ha.symm ▸ c.mem 0)
  have hbs : b ∈ s := c.mem _
  have same : o.dst a = o.dst b := by rw [← hf a, ← hf b, ha, hb, c.closes]
  let g := f * Equiv.swap a b
  have hg (e : E) : o.src (g e) = o.dst e := (hf _).trans (Equiv.apply_swap_eq_self same e)
  have gs (e : E) (he : e ∈ s) : g e ∈ s := by
    change f (Equiv.swap a b e) ∈ s
    apply hs
    by_cases ea : e = a
    · simpa only [ea, Equiv.swap_apply_left] using hbs
    by_cases eb : e = b
    · simpa only [eb, Equiv.swap_apply_right] using has
    rwa [Equiv.swap_apply_of_ne_of_ne ea eb]
  have gc (e : E) (he : e ∈ c.edges) : g e ∈ c.edges := by
    obtain ⟨i, hi, rfl⟩ := (c.mem_edges _).mp he
    change f (Equiv.swap a b (c.edge i)) ∈ c.edges
    by_cases last : i = c.len-1
    · have heq : c.edge i = b := congrArg c.edge last
      rw [heq, Equiv.swap_apply_right, ha]
      exact (c.mem_edges _).mpr ⟨0, c.pos, rfl⟩
    · have hnext : i+1 < c.len := by omega
      have na : c.edge i ≠ a := by
        intro heq
        have h : c.edge (i+1) = c.edge 0 := by rw [← c.step, heq, ha]
        have := c.simple hnext c.pos (congrArg o.src h)
        omega
      have nb : c.edge i ≠ b := fun heq => last (c.simple hi (by omega : c.len-1 < c.len)
        (congrArg o.src heq))
      rw [Equiv.swap_apply_of_ne_of_ne na nb, c.step]
      exact (c.mem_edges _).mpr ⟨i+1, hnext, rfl⟩
  refine ⟨g, hg, ?_, ?_⟩
  · intro e he
    obtain ⟨hes, hec⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨gs e hes, mt (closed_iff g c.edges gc e).mp hec⟩
  · have hsplit : tally o g (s \ c.edges) + tally o g c.edges = tally o g s :=
      sum_sdiff c.edges_subset
    have hswap : tally o g s ≤ tally o f s + 1 := tally_swap o f s has hbs
    have hcycle := two_descents A ac o g hg c.edges c.edges_nonempty gc
    omega

end EG.Split
