import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-! # Finite, labeled coordinate sunflowers
A large fiber freezes one more label. In the absence of a large fiber, one
frame conflicts with at most `m² * cap` others at the remaining labels.
The flowers are of frames (not of their unordered images): no assumption
that labels in a frame have different values is necessary. -/
namespace Audit104.FiberPacket
noncomputable section
open Finset
open scoped Classical
variable {I L X : Type*} {s : ℕ}

/-- On the nominated labels, everything outside the petals is constant;
petal values of **different frames**, even at different labels, are disjoint. -/
structure Flower (w : Fin s → L → X) (labels : Finset L) where
  petal : Finset L
  sub : petal ⊆ labels
  constant : ∀ l ∈ labels, l ∉ petal → ∀ i j, w i l = w j l
  apart : ∀ l ∈ petal, ∀ t ∈ petal, ∀ i j, w i l = w j t → i = j

/-- With `m` label slots this price works for arbitrary value sets and even
when the same value occurs at many labels in the same frame. -/
def flowerBase (s m : ℕ) := s * (1 + m*m) + 1
def flowerPrice (s m : ℕ) := (flowerBase s m)^(m+1)

private theorem greedy (S : Finset I) (bad : I → Finset I) (B : ℕ)
    (size : ∀ i ∈ S, (bad i).card ≤ B) (self : ∀ i ∈ S, i ∈ bad i)
    (sym : ∀ i ∈ S, ∀ j ∈ S, i ∈ bad j → j ∈ bad i)
    (k : ℕ) (large : k*B < S.card) : ∃ A ⊆ S, A.card = k ∧
      (A : Set I).Pairwise (fun i j ↦ j ∉ bad i) := by
  induction k with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ k ih =>
    have le : k*B ≤ (k+1)*B := Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨A,sub,ha,clean⟩ := ih (le.trans_lt large)
    have lt : (A.biUnion bad).card < S.card :=
      (card_biUnion_le_card_mul _ _ _ (fun i hi ↦ size i (sub hi))).trans_lt (ha ▸ le.trans_lt large)
    obtain ⟨z,hz,hfresh⟩ := not_subset.mp (fun h ↦ lt.not_ge (card_le_card h))
    have fresh (i) (hi : i ∈ A) : z ∉ bad i := fun h ↦ hfresh (mem_biUnion.mpr ⟨i,hi,h⟩)
    have za : z ∉ A := fun h ↦ fresh z h (self z hz)
    refine ⟨insert z A,insert_subset hz sub,by rw [card_insert_of_notMem za,ha],?_⟩
    rw [coe_insert]; exact clean.insert fun i hi _ ↦ ⟨fun h ↦ fresh i hi (sym i (sub hi) z hz h),fresh i hi⟩

private theorem thin (w : I → L → X) (s m : ℕ) (U : Finset L) (S : Finset I)
    (width : U.card ≤ m) (large : (flowerBase s m)^(U.card+1) < S.card) :
    ∃ f : Fin s ↪ I, (∀ j, f j ∈ S) ∧ Nonempty (Flower (w ∘ f) U) := by
  let base := flowerBase s m
  let cap := base^U.card
  by_cases heavy : ∃ l ∈ U, ∃ x, cap < (S.filter fun i ↦ w i l = x).card
  · obtain ⟨l,hl,x,hx⟩ := heavy
    have recSize : (U.erase l).card + 1 = U.card := card_erase_add_one hl
    obtain ⟨f,mem,⟨F⟩⟩ := thin w s m (U.erase l) (S.filter fun i ↦ w i l = x)
      ((card_le_card (erase_subset ..)).trans width) (recSize.symm ▸ hx)
    refine ⟨f,fun j ↦ (mem_filter.mp (mem j)).1,⟨⟨F.petal,F.sub.trans (erase_subset ..),?_,F.apart⟩⟩⟩
    intro t ht notPetal i j
    rcases eq_or_ne t l with rfl|ne
    · exact (mem_filter.mp (mem i)).2.trans (mem_filter.mp (mem j)).2.symm
    · exact F.constant t (mem_erase.mpr ⟨ne,ht⟩) notPetal i j
  · let bad (i : I) := insert i (U.biUnion fun l ↦ U.biUnion fun t ↦ S.filter fun j ↦ w j t = w i l)
    have capPos : 1 ≤ cap := Nat.one_le_pow _ _ (by dsimp [base,flowerBase]; omega)
    have bsize (i : I) (_ : i ∈ S) : (bad i).card ≤ 1 + m*(m*cap) := by
      apply (card_insert_le ..).trans; rw [Nat.add_comm 1]
      apply Nat.add_le_add_right
      refine (card_biUnion_le_card_mul U _ (m*cap) ?_).trans (Nat.mul_le_mul_right _ width)
      intro l _; apply (card_biUnion_le_card_mul U _ cap ?_).trans (Nat.mul_le_mul_right _ width)
      exact fun t ht ↦ le_of_not_gt (fun h ↦ heavy ⟨t,ht,w i l,h⟩)
    have symmBad (i) (_ : i ∈ S) (j) (_ : j ∈ S) (h : i ∈ bad j) : j ∈ bad i := by
      rcases mem_insert.mp h with rfl|h
      · exact mem_insert_self ..
      obtain ⟨l,hl,h⟩ := mem_biUnion.mp h
      obtain ⟨t,ht,h⟩ := mem_biUnion.mp h
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨‹j ∈ S›,(mem_filter.mp h).2.symm⟩⟩⟩)
    have paid : s*(1+m*(m*cap)) < S.card := calc
      _ ≤ s*(cap+m*(m*cap)) := Nat.mul_le_mul_left _ (Nat.add_le_add_right capPos _)
      _ ≤ base^U.card * base := by dsimp only [cap,base,flowerBase]; ring_nf; omega
      _ < S.card := by simpa only [pow_succ,base] using large
    obtain ⟨A,sub,ha,hA⟩ := greedy S bad _ bsize (fun i _ ↦ mem_insert_self ..) symmBad s paid
    let g : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simpa using ha)).symm
    let f := g.toEmbedding.trans (Function.Embedding.subtype (· ∈ A))
    have mem (i : Fin s) : f i ∈ A := (g i).property
    refine ⟨f,fun i ↦ sub (mem i),⟨⟨U,Subset.rfl,fun _ h nh ↦ (nh h).elim,?_⟩⟩⟩
    intro l hl t ht i j eq
    by_contra ne
    exact hA (mem i) (mem j) (f.injective.ne ne) (mem_insert_of_mem (mem_biUnion.mpr
      ⟨l,hl,mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨sub (mem j),eq.symm⟩⟩⟩))
termination_by U.card
decreasing_by exact card_erase_lt_of_mem hl

/-- Uniform labeled sunflower extraction, with an upper bound rather than
an exact count of label slots. `s` and all the slot sets may be empty. -/
theorem coordinate_flower [Fintype L] (w : I → L → X) (S : Finset I) {m : ℕ}
    (width : Fintype.card L ≤ m) (large : flowerPrice s m < S.card) :
    ∃ f : Fin s ↪ I, (∀ j, f j ∈ S) ∧ Nonempty (Flower (w ∘ f) univ) := by
  apply thin w s m univ S (by simpa using width)
  exact (Nat.pow_le_pow_right (by simp [flowerBase]) (by simpa using width : (univ : Finset L).card+1 ≤ m+1)).trans_lt large

end
end Audit104.FiberPacket
