import Submission.BipWeight
import Submission.BipSegment

/-! Splitting off a closed segment and charging it to the descent budget. -/

namespace EG.Bip
open SimpleGraph Finset Function
variable {I V : Type*} [Fintype I] [LinearOrder V] {G : SimpleGraph V}

omit [Fintype I] in
private theorem perm_mem {f : Equiv.Perm I} {S : Finset I} (h : ∀ i ∈ S, f i ∈ S)
    (i : I) : f i ∈ S ↔ i ∈ S := by
  classical
  have hh : S.image f = S := eq_of_subset_of_card_le (image_subset_iff.mpr h)
    (by rw [card_image_of_injective _ f.injective])
  refine ⟨fun hi => ?_, h i⟩
  rw [← hh] at hi
  obtain ⟨j, hj, he⟩ := mem_image.mp hi
  exact f.injective he ▸ hj

/-- Close the chosen segment into its own orbit by interchanging the successor
of its last edge with that of the predecessor of its first edge. -/
private theorem peel (d : I → G.Dart) (hi : Injective (fun i => (d i).edge))
    (f : Equiv.Perm I) (S : Finset I) (hne : S.Nonempty) (hf : ∀ i ∈ S, f i ∈ S)
    (hc : ∀ i ∈ S, (d i).snd = (d (f i)).fst) :
    ∃ (C : Finset I) (g : Equiv.Perm I), C.Nonempty ∧ C ⊆ S ∧
      (∀ i ∈ S, g i ∈ S) ∧ (∀ i ∈ C, g i ∈ C) ∧ (∀ i ∈ S, (d i).snd = (d (g i)).fst) ∧
      Pack (C.image fun i => (d i).edge) 1 ∧ weight d g S ≤ weight d f S + 1 := by
  classical
  obtain ⟨n, x, hn, hm, hs, hcl, hv⟩ := shortest_segment f S (fun i => (d i).fst) hne hf
  have hx {i j : ℕ} (hin : i < n) (hjn : j < n) (hh : x i = x j) : i = j :=
    hv hin hjn (congrArg (fun i => (d i).fst) hh)
  let C := (range n).image x
  have xC {i} (hil : i < n) : x i ∈ C := mem_image_of_mem _ (mem_range.mpr hil)
  have hCS : C ⊆ S := by
    intro i h; obtain ⟨j, _, rfl⟩ := mem_image.mp h; exact hm j
  let l := x (n - 1)
  let b := f.symm (x 0)
  have hl : l ∈ S := hm _
  have hfb : f b = x 0 := f.apply_symm_apply _
  have hb : b ∈ S := (perm_mem hf b).mp (hfb ▸ hm 0)
  have hfl : f l = x n := by simpa [l, Nat.sub_add_cancel hn] using hs (n - 1)
  let g := (Equiv.swap l b).trans f
  have gl : g l = x 0 := by simpa only [g, Equiv.trans_apply, Equiv.swap_apply_left] using hfb
  have gb : g b = f l := by simp [g]
  have other {i} (hil : i ≠ l) (hib : i ≠ b) : g i = f i := by
    simp [g, Equiv.swap_apply_of_ne_of_ne hil hib]
  refine ⟨C, g, ⟨x 0, xC hn⟩, hCS, ?_, ?_, ?_, ?_, weight_swap d f S hl hb⟩
  · intro i his
    rcases eq_or_ne i l with rfl | hil
    · rw [gl]; exact hm 0
    rcases eq_or_ne i b with rfl | hib
    · rw [gb]; exact hf _ hl
    · rw [other hil hib]; exact hf _ his
  · intro i hic
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hic
    have hjn := mem_range.mp hj
    by_cases hend : j = n - 1
    · rw [hend, ← show l = x (n - 1) from rfl, gl]; exact xC hn
    · have hjs : j + 1 < n := by omega
      have hjl : x j ≠ l := fun e => hend (hx hjn (by omega : n - 1 < n) e)
      have hjb : x j ≠ b := by
        intro e
        have hh : x (j + 1) = x 0 := (hs j).symm.trans ((congrArg f e).trans hfb)
        have := hx hjs hn hh
        omega
      rw [other hjl hjb, hs]; exact xC hjs
  · intro i his
    rcases eq_or_ne i l with rfl | hil
    · rw [gl, ← hcl, ← hfl]; exact hc _ hl
    rcases eq_or_ne i b with rfl | hib
    · rw [gb, hfl, hcl, ← hfb]; exact hc _ hb
    · rw [other hil hib]; exact hc _ his
  · have hstep i : (d (x i)).snd = (d (x (i + 1))).fst := by rw [← hs]; exact hc _ (hm i)
    rw [show C = (range n).image x from rfl, image_image]
    convert! segment_atom (fun i => d (x i)) hstep hn hcl hv (fun _ hi' _ hj' hh => hx hi' hj' (hi hh))

/-- For bipartite graphs, an invariant family of oriented edges packs within
its initial descent count. Each split costs at most one descent and the cycle
removed contains at least two. -/
theorem pack_routing (A : Finset V) (hb : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (d : I → G.Dart) (hi : Injective (fun i => (d i).edge)) (S : Finset I)
    (f : Equiv.Perm I) (hf : ∀ i ∈ S, f i ∈ S) (hc : ∀ i ∈ S, (d i).snd = (d (f i)).fst) :
    Pack (S.image fun i => (d i).edge) (weight d f S) := by
  classical
  induction S using Finset.strongInductionOn generalizing f with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa [weight] using (Pack.empty (V := V))
    obtain ⟨C, g, hn, hsub, hgS, hgC, hgc, hcycle, hcost⟩ := peel d hi f S hs hf hc
    have hrest : ∀ i ∈ S \ C, g i ∈ S \ C := by
      intro i his
      obtain ⟨hS, hC⟩ := mem_sdiff.mp his
      exact mem_sdiff.mpr ⟨hgS i hS, (perm_mem hgC i).not.mpr hC⟩
    have hp := ih (S \ C) (sdiff_ssubset hsub hn) g hrest (fun i h => hgc i (mem_sdiff.mp h).1)
    have htwo := two_le_weight A hb d hi g C hn hgC (fun i h => hgc i (hsub h))
    have hsum := weight_sdiff d g hsub
    have hjoin := Pack.union hp hcycle ((disjoint_image hi).mpr disjoint_sdiff_self_left)
    convert! hjoin.mono (b := weight d f S) (by omega) using 1
    have he : S.image (fun i => (d i).edge) =
        (S \ C).image (fun i => (d i).edge) ∪ C.image (fun i => (d i).edge) := by
      rw [← image_union, sdiff_union_of_subset hsub]
    convert! he

end EG.Bip
