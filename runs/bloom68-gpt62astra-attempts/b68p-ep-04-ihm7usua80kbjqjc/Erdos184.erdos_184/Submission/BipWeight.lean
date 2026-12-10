import Submission.Base

/-! Descent accounting for a permutation of directed edges. -/

namespace EG.Bip
open SimpleGraph Finset Function
variable {V I : Type*} [LinearOrder V] {G : SimpleGraph V}

private def turn (u v : V) : ℕ := if v < u then 1 else 0

/-- Number of turns `i ↦ f i` for which the next neighbor is below the previous one. -/
def weight (d : I → G.Dart) (f : Equiv.Perm I) (S : Finset I) : ℕ :=
  ∑ i ∈ S, turn (d i).fst (d (f i)).snd

theorem weight_eq_card (d : I → G.Dart) (f : Equiv.Perm I) (S : Finset I) :
    weight d f S = (S.filter fun i => (d (f i)).snd < (d i).fst).card := by
  simp [weight, turn, sum_boole]

open scoped Classical in
theorem weight_sdiff (d : I → G.Dart) (f : Equiv.Perm I) {C S : Finset I} (h : C ⊆ S) :
    weight d f (S \ C) + weight d f C = weight d f S := sum_sdiff h

private theorem turn_exchange (u v x y : V) :
    turn u y + turn v x ≤ turn u x + turn v y + 1 := by
  unfold turn
  split_ifs <;> first | omega | (exfalso; order)

open scoped Classical in
/-- Exchanging the successors at two visits increases the number of descents by at most one. -/
theorem weight_swap (d : I → G.Dart) (f : Equiv.Perm I) (S : Finset I)
    {a b : I} (ha : a ∈ S) (hb : b ∈ S) :
    weight d ((Equiv.swap a b).trans f) S ≤ weight d f S + 1 := by
  classical
  rcases eq_or_ne a b with rfl | hn
  · simp
  let g := (Equiv.swap a b).trans f
  let rest := (S.erase a).erase b
  have hcount (p : Equiv.Perm I) : weight d p rest + turn (d b).fst (d (p b)).snd +
      turn (d a).fst (d (p a)).snd = weight d p S := by
    unfold weight rest
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨hn.symm, hb⟩), sum_erase_add _ _ ha]
  have hrest : weight d g rest = weight d f rest := by
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_erase.mp hi
    have hx := (mem_erase.mp hi'.2).1
    simp [g, Equiv.swap_apply_of_ne_of_ne hx hi'.1]
  change weight d g S ≤ _
  rw [← hcount g, hrest, ← hcount f]
  simp only [g, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have := turn_exchange (d b).fst (d a).fst (d (f b)).snd (d (f a)).snd
  omega

/-- In any nonempty invariant set of a bipartite routing there are two descents:
use the maximum source vertex in each side. The two-step moves cannot be stationary,
since that would use the same undirected edge twice. -/
theorem two_le_weight (A : Finset V)
    (hb : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A))
    (d : I → G.Dart) (hi : Injective (fun i => (d i).edge))
    (f : Equiv.Perm I) (S : Finset I) (hS : S.Nonempty)
    (hf : ∀ i ∈ S, f i ∈ S) (hc : ∀ i ∈ S, (d i).snd = (d (f i)).fst) :
    2 ≤ weight d f S := by
  classical
  have side {i} (his : i ∈ S) : (d i).fst ∈ A ↔ (d (f i)).fst ∉ A := by
    rw [← hc i his]; exact hb _ _ (d i).adj
  have diff {i} (his : i ∈ S) : (d (f i)).snd ≠ (d i).fst := by
    intro heq
    have hd : (d (f i)).edge = (d i).edge := by
      change s((d (f i)).fst, (d (f i)).snd) = s((d i).fst, (d i).snd)
      rw [← hc i his, heq, Sym2.eq_swap]
    have hfi : f i = i := hi hd
    exact (d i).snd_ne_fst (by simpa [hfi] using hc i his)
  have htwo {i} (his : i ∈ S) : (d (f (f i))).fst ∈ A ↔ (d i).fst ∈ A := by
    have h₁ := side his; have h₂ := side (hf i his); tauto
  let region (p : Prop) := S.filter fun i => (d i).fst ∈ A ↔ p
  obtain ⟨i, his⟩ := hS
  have hn (p : Prop) : (region p).Nonempty := by
    by_cases hh : (d i).fst ∈ A ↔ p
    · exact ⟨i, mem_filter.mpr ⟨his, hh⟩⟩
    · exact ⟨f i, mem_filter.mpr ⟨hf i his, by have := side his; tauto⟩⟩
  have descent (p : Prop) : ∃ j ∈ region p, (d (f j)).snd < (d j).fst := by
    obtain ⟨j, hj, hmax⟩ := (region p).exists_max_image (fun j => (d j).fst) (hn p)
    obtain ⟨hjs, hjp⟩ := mem_filter.mp hj
    have hh := hmax (f (f j)) (mem_filter.mpr ⟨hf _ (hf j hjs), (htwo hjs).trans hjp⟩)
    rw [← hc (f j) (hf j hjs)] at hh
    exact ⟨j, hj, lt_of_le_of_ne hh (diff hjs)⟩
  obtain ⟨a, ha, ha'⟩ := descent True
  obtain ⟨b, hb, hb'⟩ := descent False
  have spec (p : Prop) {i} (h : i ∈ region p) : i ∈ S ∧ ((d i).fst ∈ A ↔ p) := mem_filter.mp h
  obtain ⟨haS, haA⟩ := spec _ ha
  obtain ⟨hbS, hbA⟩ := spec _ hb
  rw [weight_eq_card]
  exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨haS, ha'⟩, b, mem_filter.mpr ⟨hbS, hb'⟩,
    fun he => hbA.mp (he ▸ haA.mpr trivial)⟩

end EG.Bip
