import Submission.CfsHit

/-! # A two-hit owner pool for one packet band -/

namespace Erdos184

open Finset

open scoped Classical in
/-- Select a small reservoir pool. Outside a small exceptional set, each client has
at least two distinct neighbors in the pool. The exception bound is weighted by the
upper bound on packet size used in `BandStep`. -/
theorem bandHit {V : Type*} [Fintype V] (G : SimpleGraph V) (W Z : Finset V) (j D : ℕ)
    (hopt : ∀ x ∈ W, 4 * 2 ^ (100 * j) ≤ (G.neighborFinset x ∩ Z).card) :
    ∃ T' ⊆ Z, ∃ Bad ⊆ W,
      T'.card * 2 ^ (100 * j) ≤ 200 * Z.card * (j + 1) ∧
      D * (2 ^ (j + 1)) ^ 99 * Bad.card ≤ 2 * D * W.card ∧
      ∀ x ∈ W, x ∉ Bad → 2 ≤ (G.neighborFinset x ∩ T').card := by
  obtain rfl | ⟨w, hw⟩ := W.eq_empty_or_nonempty
  · exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp, by simp⟩
  let s := (2 : ℕ) ^ (100 * j)
  let b := 100 * (j + 1)
  let N (x : V) := G.neighborFinset x ∩ Z
  have hs : 0 < s := pow_pos (by decide) _
  have hN (x : V) (hx : x ∈ W) : 4 * s ≤ (N x).card := hopt x hx
  have hle (x : V) (hx : x ∈ W) : s ≤ (N x).card := by have := hN x hx; omega
  have hZ (x : V) : N x ⊆ Z := inter_subset_right
  have hsZ : s ≤ Z.card := (hle w hw).trans (card_le_card (hZ w))

  -- The two tags are a size-s subset of the neighborhood and its complement there.
  choose A hA hcard using fun x : V ↦
    exists_subset_card_eq (s := N x) (Nat.min_le_right s (N x).card)
  have hAc (x : V) (hx : x ∈ W) : (A x).card = s :=
    (hcard x).trans (Nat.min_eq_left (hle x hx))
  let L (x : V) (tag : Bool) := if tag then N x \ A x else A x
  have hl (x : V) (hx : x ∈ W) (tag : Bool) (_ : tag ∈ (univ : Finset Bool)) :
      L x tag ⊆ Z ∧ s ≤ (L x tag).card := by
    cases tag
    · exact ⟨(hA x).trans (hZ x), (hAc x hx).ge⟩
    · refine ⟨sdiff_subset.trans (hZ x), ?_⟩
      change s ≤ (N x \ A x).card
      rw [card_sdiff_of_subset (hA x), hAc x hx]
      have := hN x hx
      omega
  obtain ⟨T', hTZ, hpool, hbad⟩ :=
    EGApprox.greedy_owner_pool Z W (univ : Finset Bool) L hs hl b
  -- Use the local Boolean decider for the filter in the returned bound.
  rw [filter_congr_decidable W (fun x ↦ ∃ tag ∈ (univ : Finset Bool), Disjoint (L x tag) T') _] at hbad
  let Bad := W.filter fun x ↦ ∃ tag ∈ (univ : Finset Bool), Disjoint (L x tag) T'
  have hmiss : 2 ^ b * Bad.card ≤ 2 * W.card := by
    simpa only [Bad, card_univ, Fintype.card_bool, Nat.mul_comm W.card] using hbad
  refine ⟨T', hTZ, Bad, filter_subset .., ?_, ?_, ?_⟩
  · have hround : (Z.card / s + 1) * s ≤ 2 * Z.card := by
      rw [Nat.add_mul, Nat.one_mul, Nat.two_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self ..) hsZ
    calc
      T'.card * s ≤ ((Z.card / s + 1) * b) * s := Nat.mul_le_mul_right _ hpool
      _ = ((Z.card / s + 1) * s) * b := Nat.mul_right_comm ..
      _ ≤ (2 * Z.card) * b := Nat.mul_le_mul_right _ hround
      _ = 200 * Z.card * (j + 1) := by dsimp [b]; ring
  · have he : ((2 : ℕ) ^ (j + 1)) ^ 99 ≤ 2 ^ b := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      dsimp [b]; omega
    calc
      D * (2 ^ (j + 1)) ^ 99 * Bad.card = D * ((2 ^ (j + 1)) ^ 99 * Bad.card) := Nat.mul_assoc ..
      _ ≤ D * (2 ^ b * Bad.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)
      _ ≤ D * (2 * W.card) := Nat.mul_le_mul_left _ hmiss
      _ = 2 * D * W.card := by ac_rfl
  · intro x hx hxB
    have hit (tag : Bool) : ¬ Disjoint (L x tag) T' := fun h ↦
      hxB (mem_filter.mpr ⟨hx, tag, mem_univ _, h⟩)
    obtain ⟨u, hu, huT⟩ := Finset.not_disjoint_iff.mp (hit false)
    obtain ⟨v, hv, hvT⟩ := Finset.not_disjoint_iff.mp (hit true)
    change u ∈ A x at hu
    change v ∈ N x \ A x at hv
    obtain ⟨hvN, hvA⟩ := mem_sdiff.mp hv
    exact one_lt_card.mpr ⟨u, mem_inter.mpr ⟨(mem_inter.mp (hA x hu)).1, huT⟩,
      v, mem_inter.mpr ⟨(mem_inter.mp hvN).1, hvT⟩, fun e ↦ hvA (e ▸ hu)⟩

end Erdos184
