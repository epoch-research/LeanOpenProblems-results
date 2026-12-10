import Submission.PartialMatch
import Submission.Involutions

/-! # Counting the order of a rounded group

Matchings for distinct classes use disjoint sets of ordered pairs in `A × A`.
In the other direction, the separated elements of `B` give distinct square-one
classes. Together the two counts force the order of the group to be a power of two.
-/

namespace E713.Scale

section

variable {U : Type*} [Group U] {m : BiDist U} {A B : Finset U} {eps : ℝ} {N : NearGroup m}

/-- Count the edges of one matching per class inside the common set of ordered pairs. -/
private theorem matching_count {H : ℕ} (P : ∀ g : ↥N.E, PartialMatch m A g.val (eps + eps))
    (hD : N.D = 4 * eps) (hP : ∀ g : ↥N.E, A.card ≤ (P g).edges.card + 2 * H) :
    Fintype.card N.K * (A.card - 2 * H) ≤ A.card ^ 2 := by
  classical
  let rep (k : N.K) := (N.p_surjective k).choose
  have hrep (k : N.K) : N.p (rep k) = k := (N.p_surjective k).choose_spec
  let edges (k : N.K) := (P (rep k)).edges
  have hdisj : ((Finset.univ : Finset N.K) : Set N.K).PairwiseDisjoint edges := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro e hi hj
    have hd := m.triangle ((rep i).val * e.1.val) e.2.val ((rep j).val * e.1.val)
    rw [m.mul_right, m.symm e.2.val] at hd
    apply hij
    rw [← hrep i, ← hrep j, N.p_eq_iff, hD]
    linarith only [hd, (P (rep i)).bound e hi, (P (rep j)).bound e hj]
  calc
    _ = ∑ _k : N.K, (A.card - 2 * H) := by simp
    _ ≤ ∑ k : N.K, (edges k).card :=
      Finset.sum_le_sum fun k _ ↦ Nat.sub_le_of_le_add (hP (rep k))
    _ = (Finset.univ.biUnion edges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card (↥A × ↥A) := Finset.card_le_univ _
    _ = A.card ^ 2 := by simp [pow_two]

open Classical in
/-- Sending `z ∈ B` to the class of a nearby representative embeds `B` into the
square-one elements of the rounded group. -/
private theorem card_le_square_one (heps : 0 ≤ eps) (hD : N.D = 4 * eps) (hBA : B ⊆ A)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 45 * eps < m.d x y)
    (hsq : ∀ x ∈ A, m.d (x * x) 1 ≤ 4 * eps)
    (hnear : ∀ z ∈ B, ∃ g : ↥N.E, m.d z g.val ≤ eps) :
    B.card ≤ (Finset.univ.filter (fun g : N.K ↦ g * g = 1)).card := by
  classical
  let r (z : ↥B) := (hnear z.val z.property).choose
  have hr (z : ↥B) : m.d z.val (r z).val ≤ eps := (hnear z.val z.property).choose_spec
  let f (z : ↥B) := N.p (r z)
  have hf : Function.Injective f := by
    intro x y hxy
    have hd := (N.p_eq_iff (r x) (r y)).mp hxy
    apply Subtype.ext
    by_contra hne
    linarith only [m.path_le x.val (r x).val (r y).val y.val, hd, hr x, hr y,
      m.symm (r y).val y.val, hsep x.val (hBA x.property) y.val (hBA y.property) hne, hD, heps]
  have fsq (z : ↥B) : f z * f z = 1 := by
    apply N.p_mul_of_dist_le_four (r z) (r z) ⟨1, N.one_mem⟩
    change m.d ((r z).val * (r z).val) 1 ≤ 4 * N.D
    have hd := m.d_mul_le (r z).val (r z).val z.val z.val
    rw [m.symm (r z).val z.val] at hd
    linarith only [m.triangle ((r z).val * (r z).val) (z.val * z.val) 1,
      hd, hr z, hsq z.val (hBA z.property), hD, heps]
  calc
    B.card = (Finset.univ : Finset ↥B).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn f
      (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fsq z⟩) hf.injOn

end

/-- The matching bound gives `49 * n ≤ 50 * a`, while `b` misses at most `a / 100`. -/
private theorem three_mul_lt_four_mul {a b n H : ℕ} (ha : 0 < a) (hH : 100 * H ≤ a)
    (hb : a ≤ b + H) (hn : n * (a - 2 * H) ≤ a ^ 2) : 3 * n < 4 * b := by
  have hfactor : 49 * a ≤ 50 * (a - 2 * H) := by omega
  have hscale : 49 * n * a ≤ 50 * a * a := calc
    _ = n * (49 * a) := by ring
    _ ≤ n * (50 * (a - 2 * H)) := Nat.mul_le_mul_left n hfactor
    _ = 50 * (n * (a - 2 * H)) := by ring
    _ ≤ 50 * a ^ 2 := Nat.mul_le_mul_left 50 hn
    _ = _ := by ring
  have hratio := Nat.le_of_mul_le_mul_right hscale ha
  omega

/-- A dense family of separated near-involutions and large partial matchings bound
a power of two from both sides, namely the order of the rounded group `N.K`. -/
theorem rounded_card_pow {U : Type*} [Group U] (m : BiDist U) (A B : Finset U) (H : ℕ)
    (eps : ℝ) (N : NearGroup m) (P : ∀ g : ↥N.E, PartialMatch m A g.val (eps + eps))
    (heps : 0 ≤ eps) (hD : N.D = 4 * eps) (hA : 0 < A.card) (hH : 100 * H ≤ A.card)
    (hBA : B ⊆ A) (hB : A.card ≤ B.card + H)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 45 * eps < m.d x y)
    (hsq : ∀ x ∈ A, m.d (x * x) 1 ≤ 4 * eps)
    (hP : ∀ g : ↥N.E, A.card ≤ (P g).edges.card + 2 * H)
    (hnear : ∀ z ∈ B, ∃ g : ↥N.E, m.d z g.val ≤ eps) :
    ∃ k : ℕ, B.card ≤ 2 ^ k ∧ (2 ^ k) * (A.card - 2 * H) ≤ A.card ^ 2 := by
  classical
  let I := Finset.univ.filter (fun g : N.K ↦ g * g = 1)
  have hupper := matching_count P hD hP
  have hlower : B.card ≤ I.card := card_le_square_one heps hD hBA hsep hsq hnear
  have hdensity : 3 * Fintype.card N.K < 4 * I.card :=
    (three_mul_lt_four_mul hA hH hB hupper).trans_le (Nat.mul_le_mul_left 4 hlower)
  obtain ⟨k, hk⟩ := card_eq_two_pow_of_many_involutions N.K hdensity
  exact ⟨k, hk ▸ hlower.trans I.card_le_univ, hk ▸ hupper⟩

end E713.Scale
