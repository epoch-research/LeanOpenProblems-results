import Submission.Book713.PhysicalPages

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Total group size at oriented edges -/
namespace Book713
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]

/-- Reversing every dart preserves an arbitrary sum over darts. -/
lemma sum_darts_swap {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    (∑ x, ∑ y ∈ G.neighborFinset x, f y x) = ∑ x, ∑ y ∈ G.neighborFinset x, f x y := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.adj_comm y x]

variable [DecidableEq V]

/-- Distinct high-codegree partners, whether or not adjacent to `x`. -/
def heavyMates (J : ℕ) (x : V) : Finset V := univ.filter fun z => z ≠ x ∧ J < (cn G x z).card

private lemma swap_card_filter {α β : Type*} (s : Finset α) (t : Finset β) (R : α → β → Prop)
    [∀ i, DecidablePred (R i)] [∀ j, DecidablePred (fun i => R i j)] :
    (∑ i ∈ s, (t.filter (R i)).card) = ∑ j ∈ t, (s.filter (fun i => R i j)).card := by
  simp_rw [card_filter]
  rw [sum_comm]

/-- Count the same triples by dart or by heavy partner. -/
lemma sum_friends_eq_sum_heavy (J : ℕ) (x : V) :
    (∑ p ∈ G.neighborFinset x, (friends G J x p).card) =
      ∑ z ∈ heavyMates G J x, (cn G x z).card := by
  have hf (p) : friends G J x p = (heavyMates G J x).filter fun z => G.Adj p z := by
    ext z
    simp only [mem_friends, mem_filter, heavyMates, mem_univ, true_and]
    tauto
  have hc (z) : cn G x z = (G.neighborFinset x).filter fun p => G.Adj p z := by
    ext p
    simp [G.adj_comm p z]
  simp_rw [hf, hc]
  exact swap_card_filter _ _ G.Adj

/-- Overlap vertices cost `O(k²/J)` per dart on average. An overlap at `xp`
charges an adjacent heavy partner `z` of `x`, with `p` a friend at `zx`. -/
lemma mul_sum_inter_friends_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J) (x : V) :
    J * (∑ p ∈ G.neighborFinset x, (friends G J x p ∩ friends G J p x).card) ≤ k*k*G.degree x := by
  let H := (heavyMates G J x).filter (G.Adj x)
  let N := G.neighborFinset x
  have hb (p) (hp : p ∈ N) : friends G J x p ∩ friends G J p x ⊆ H.filter (fun z => p ∈ friends G J z x) := by
    intro z hz
    obtain ⟨hl, hr⟩ := mem_inter.mp hz
    obtain ⟨hpz,hzx,hcx⟩ := mem_friends.mp hl
    obtain ⟨hxz,_,hcp⟩ := mem_friends.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨by simp [heavyMates, hzx, hcx], hxz⟩,
      mem_friends.mpr ⟨(G.mem_neighborFinset ..).mp hp, hpz.ne, by rwa [cn_comm G z p]⟩⟩
  have hsum : (∑ p ∈ N, (friends G J x p ∩ friends G J p x).card) ≤ H.card*k := calc
    _ ≤ ∑ p ∈ N, (H.filter (fun z => p ∈ friends G J z x)).card := sum_le_sum fun p hp => card_le_card (hb p hp)
    _ = ∑ z ∈ H, (N.filter (fun p => p ∈ friends G J z x)).card := swap_card_filter N H _
    _ ≤ H.card*k := sum_le_card_nsmul _ _ _ fun z hz =>
      (card_le_card (show N.filter (fun p => p ∈ friends G J z x) ⊆ friends G J z x from
        fun _ hp => (mem_filter.mp hp).2)).trans (card_friends_le hG hJ (mem_filter.mp hz).2.symm)
  have hm : J*H.card ≤ k*G.degree x := calc
    J*H.card ≤ J*(heavyMates G J x).card := Nat.mul_le_mul_left _ (card_le_card (filter_subset ..))
    _ = ∑ _z ∈ heavyMates G J x, J := by simp [Nat.mul_comm]
    _ ≤ ∑ z ∈ heavyMates G J x, (cn G x z).card := sum_le_sum fun _ hz => (mem_filter.mp hz).2.2.le
    _ = ∑ p ∈ N, (friends G J x p).card := (sum_friends_eq_sum_heavy G J x).symm
    _ ≤ N.card*k := sum_le_card_nsmul _ _ _ fun _ hp => card_friends_le hG hJ ((G.mem_neighborFinset ..).mp hp)
    _ = _ := by simp [N, Nat.mul_comm]
  calc
    _ ≤ J*(H.card*k) := Nat.mul_le_mul_left _ hsum
    _ = (J*H.card)*k := by ring
    _ ≤ (k*G.degree x)*k := Nat.mul_le_mul_right _ hm
    _ = _ := by ring

/-- Aggregate group bound in naturals, with no truncating division. -/
theorem two_mul_sum_group_le {k J : ℕ} (hG : BookFree G (k+1)) (hJ : 10*(k+1) ≤ J) :
    2*J*(∑ x, ∑ p ∈ G.neighborFinset x, (group G J x p).card) ≤ ((k+2)*J+k*k)*dartCount G := by
  let g := fun x p => (group G J x p).card
  have hd (x p) (hp : p ∈ G.neighborFinset x) :
      g x p + g p x ≤ (k+2) + (friends G J x p ∩ friends G J p x).card := by
    have hu := card_union_friends_le hG hJ ((G.mem_neighborFinset ..).mp hp)
    have hi := card_union_add_card_inter (friends G J x p) (friends G J p x)
    simp only [g, card_group]
    omega
  change 2*J*(∑ x, ∑ p ∈ G.neighborFinset x, g x p) ≤ _
  calc
    _ = ∑ x, J * (∑ p ∈ G.neighborFinset x, (g x p + g p x)) := by
      simp only [← mul_sum, sum_add_distrib]
      rw [sum_darts_swap G g]
      ring
    _ ≤ ∑ x, ((k+2)*J+k*k)*G.degree x := by
      apply sum_le_sum
      intro x _
      calc
        _ ≤ J * (∑ p ∈ G.neighborFinset x, ((k+2) + (friends G J x p ∩ friends G J p x).card)) :=
          Nat.mul_le_mul_left _ (sum_le_sum (hd x))
        _ = (k+2)*J*G.degree x + J*(∑ p ∈ G.neighborFinset x, (friends G J x p ∩ friends G J p x).card) := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, card_neighborFinset_eq_degree, mul_add]
          ring
        _ ≤ (k+2)*J*G.degree x + k*k*G.degree x := Nat.add_le_add_left (mul_sum_inter_friends_le G hG hJ x) _
        _ = _ := by ring
    _ = _ := by rw [← mul_sum, dartCount]

/-- The division-free form needed for graphs forbidding the nine-page book. -/
theorem sum_group_le_nine {J : ℕ} (hG : BookFree G 9) (hJ : 90 ≤ J) :
    J*(∑ x, ∑ p ∈ G.neighborFinset x, (group G J x p).card) ≤ (5*J+32)*dartCount G := by
  have h := two_mul_sum_group_le G (k := 8) hG hJ
  nlinarith only [h]

end Book713
