import Submission.Chart5
import Submission.PermClosure5

/-!
# Normalizing an almost table at a base row

`AlmostTable.exists_normalizing_base` chooses a single row whose inverse relabels all outputs.
For this relabeling the total square error is at most `#T.badTriples / d`, and the number of
commutation errors is at most `3 * #T.badTriples`. The occupied cells are not relabeled.
All distances and counts in this file are natural numbers.
-/

namespace Plane713
open Finset
open scoped BigOperators

namespace PermHamming
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unnormalized Hamming distance between permutations, counting inputs where they differ. -/
abbrev biDist (p q : Equiv.Perm α) : ℕ := hammingDist ⇑p ⇑q

/-- Number of inputs not fixed by the square of `p`. -/
abbrev squareError (p : Equiv.Perm α) : ℕ := biDist (p * p) 1

theorem biDist_mul_left (r p q : Equiv.Perm α) : biDist (r * p) (r * q) = biDist p q :=
  hammingDist_comp (fun _ : α ↦ (r : α → α)) (fun _ ↦ r.injective)

theorem biDist_mul_right (r p q : Equiv.Perm α) : biDist (p * r) (q * r) = biDist p q := by
  unfold biDist hammingDist
  apply Finset.card_equiv r
  intro x
  rw [mem_filter_univ, mem_filter_univ]
  rfl

theorem biDist_self_inv (p : Equiv.Perm α) : biDist p p⁻¹ = squareError p := by
  simpa only [mul_inv_cancel] using (biDist_mul_left p p p⁻¹).symm

theorem biDist_inv_self (p : Equiv.Perm α) : biDist p⁻¹ p = squareError p :=
  (hammingDist_comm _ _).trans (biDist_self_inv p)

/-- Compare `p*q` to `q*p` through `p⁻¹*q` and `q⁻¹*p`, which are inverses. -/
theorem biDist_mul_swap_le (p q : Equiv.Perm α) :
    biDist (p * q) (q * p) ≤ squareError (q⁻¹ * p) + squareError p + squareError q := by
  have hmid : biDist (p⁻¹ * q) (q⁻¹ * p) = squareError (q⁻¹ * p) := by
    simpa only [mul_inv_rev, inv_inv] using biDist_inv_self (q⁻¹ * p)
  calc
    _ ≤ biDist (p * q) (p⁻¹ * q) + biDist (p⁻¹ * q) (q * p) := hammingDist_triangle _ _ _
    _ ≤ biDist (p * q) (p⁻¹ * q) + (biDist (p⁻¹ * q) (q⁻¹ * p) + biDist (q⁻¹ * p) (q * p)) :=
      Nat.add_le_add_left (hammingDist_triangle _ _ _) _
    _ = _ := by
      rw [biDist_mul_right, hmid, biDist_mul_right, biDist_self_inv, biDist_inv_self]
      ac_rfl

end PermHamming

open PermHamming

private theorem card_filter_triples {ι : Type*} [Fintype ι]
    (P : ι × ι × ι → Prop) [DecidablePred P] :
    #(univ.filter P) = ∑ a, ∑ b, #(univ.filter fun x ↦ P (a, b, x)) := by
  calc
    _ = ∑ t, if P t then (1 : ℕ) else 0 := by simp only [sum_boole, Nat.cast_id]
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      simp only [sum_boole, Nat.cast_id]

/-- The Hamming sum counts exactly the bad ordered commutation triples. -/
theorem PermClosure.card_commErrors_eq_sum {d : ℕ} (F : Fin d → Equiv.Perm (Fin d)) :
    #(PermClosure.commErrors F) = ∑ a, ∑ b, biDist (F a * F b) (F b * F a) :=
  card_filter_triples fun t : Fin d × Fin d × Fin d ↦
    F t.1 (F t.2.1 t.2.2) ≠ F t.2.1 (F t.1 t.2.2)

namespace AlmostTable
variable {d : ℕ} (T : AlmostTable d)

/-- Apply the same output permutation `(T.f a0)⁻¹` to every row. -/
def normalized (a0 a : Fin d) : Equiv.Perm (Fin d) := (T.f a0)⁻¹ * T.f a

@[simp] theorem normalized_self (a0 : Fin d) : T.normalized a0 a0 = 1 := inv_mul_cancel _

/-- Changing the base does not change the relative shift between two rows. -/
theorem normalized_inv_mul (a0 a b : Fin d) :
    (T.normalized a0 b)⁻¹ * T.normalized a0 a = T.shift a b := by
  change ((T.f a0)⁻¹ * T.f b)⁻¹ * ((T.f a0)⁻¹ * T.f a) = (T.f b)⁻¹ * T.f a
  simp [mul_assoc]

/-- Exactly the original set of occupied cells works for the normalized Latin property. -/
theorem normalized_latin (a0 : Fin d) ⦃a b x : Fin d⦄
    (ha : (a, x) ∈ T.used) (hb : (b, x) ∈ T.used)
    (he : T.normalized a0 a x = T.normalized a0 b x) : a = b :=
  T.latin ha hb ((T.f a0).symm.injective he)

/-- Count the bad triples by fixing their two row labels. -/
theorem card_badTriples_eq_sum : #T.badTriples = ∑ a, ∑ b, squareError (T.shift a b) :=
  card_filter_triples fun t : Fin d × Fin d × Fin d ↦
    T.shift t.1 t.2.1 (T.shift t.1 t.2.1 t.2.2) ≠ t.2.2

/-- For any base, the relative-shift cost sums to `#T.badTriples`; each of the two
single-row costs is repeated `d` times. -/
theorem card_commErrors_normalized_le (a0 : Fin d) :
    #(PermClosure.commErrors (T.normalized a0)) ≤
      #T.badTriples + 2 * (d * ∑ a, squareError (T.normalized a0 a)) := by
  let F := T.normalized a0
  calc
    _ = ∑ a, ∑ b, biDist (F a * F b) (F b * F a) := PermClosure.card_commErrors_eq_sum F
    _ ≤ ∑ a, ∑ b, (squareError (T.shift a b) + squareError (F a) + squareError (F b)) := by
      exact sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ by
        simpa only [F, normalized_inv_mul] using biDist_mul_swap_le (F a) (F b)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_id, ← Finset.mul_sum, ← T.card_badTriples_eq_sum, F, two_mul, add_assoc]

/-- One base gives both the average square-defect bound and the factor-three commutation
bound. The family `F` is Latin on `T.used` by `normalized_latin`. -/
theorem exists_normalizing_base (hd : 0 < d) :
    ∃ a0 : Fin d, let F := T.normalized a0
      (∑ a, hammingDist ⇑(F a * F a) ⇑(1 : Equiv.Perm (Fin d))) ≤ #T.badTriples / d ∧
      #(PermClosure.commErrors F) ≤ 3 * #T.badTriples := by
  let err (b : Fin d) := ∑ a, squareError (T.normalized b a)
  have htotal : (∑ b, err b) = #T.badTriples := by
    calc
      _ = ∑ a, ∑ b, squareError (T.shift a b) := Finset.sum_comm
      _ = _ := T.card_badTriples_eq_sum.symm
  have havg : (∑ b, d * err b) ≤ ∑ _ : Fin d, #T.badTriples := by
    simp only [← Finset.mul_sum, htotal, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id, le_refl]
  have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  obtain ⟨a0, -, h0⟩ := Finset.exists_le_of_sum_le hne havg
  refine ⟨a0, ?_, ?_⟩
  · change err a0 ≤ #T.badTriples / d
    exact (Nat.le_div_iff_mul_le hd).2 ((mul_comm (err a0) d).le.trans h0)
  · calc
      _ ≤ #T.badTriples + 2 * (d * err a0) := T.card_commErrors_normalized_le a0
      _ ≤ _ := by omega

end AlmostTable
end Plane713
