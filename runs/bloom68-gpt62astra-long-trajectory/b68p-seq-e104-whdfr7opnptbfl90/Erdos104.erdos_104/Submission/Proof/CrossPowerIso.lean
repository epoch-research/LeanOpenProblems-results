import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Equal-length pairs of raw arms

At a fixed hub, an ordered pair of endpoints lifts to at most four ordered
pairs of arms. We count the underlying isosceles triples by their ordered
bases, allowing repeated points.
-/

namespace Audit104.CrossPower

open Finset
open scoped Classical

noncomputable section

/-- Ordered pairs of arms at a common hub with equal displacement norms. -/
def isos (P : Finset ℂ) (A : ℂ → Finset (ℂ × ℂ)) : ℕ :=
  ∑ p ∈ P, (((A p) ×ˢ (A p)).filter fun t ↦ ‖t.1.1 + t.1.2‖ = ‖t.2.1 + t.2.2‖).card

/-- At most two points have prescribed distances to two distinct centers. -/
theorem two_circle_card_le_two {S : Finset ℂ} {p q : ℂ} {r s : ℝ} (hpq : p ≠ q)
    (h : ∀ z ∈ S, dist z p = r ∧ dist z q = s) : S.card ≤ 2 := by
  by_contra! hlarge
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlarge
  exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex
    hpq hxy (h x hx).1 (h y hy).1 (h z hz).1 (h x hx).2 (h y hy).2 (h z hz).2).elim hxz.symm hyz.symm

/-- Once the endpoint is fixed, the intermediate point determines the entire ordered arm. -/
theorem arm_fiber_le_two (S : Finset (ℂ × ℂ)) (p q : ℂ)
    (hS : ∀ a ∈ S, ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ a.1 + a.2 ≠ 0) :
    (S.filter fun a ↦ p + (a.1 + a.2) = q).card ≤ 2 := by
  let F := S.filter fun a ↦ p + (a.1 + a.2) = q
  let mid (a : ℂ × ℂ) := p + a.1
  have key {a : ℂ × ℂ} (ha : a ∈ F) : p + (a.1 + a.2) = q := (mem_filter.mp ha).2
  change F.card ≤ 2
  rcases F.eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · simp [hempty]
  have hpq : p ≠ q := by
    intro he
    apply (hS a (mem_filter.mp ha).1).2.2
    simpa only [← he, add_eq_left] using key ha
  have inj : Set.InjOn mid (F : Set (ℂ × ℂ)) := by
    intro b hb c hc he
    have hx : b.1 = c.1 := add_left_cancel he
    have hsum := add_left_cancel ((key hb).trans (key hc).symm)
    rw [hx] at hsum
    exact Prod.ext hx (add_left_cancel hsum)
  rw [← card_image_of_injOn inj]
  apply two_circle_card_le_two (r := 1) (s := 1) hpq
  intro z hz
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hu, _⟩ := hS b (mem_filter.mp hb).1
  constructor
  · simpa only [mid, dist_eq_norm, add_sub_cancel_left] using hx
  · change dist (p + b.1) q = 1
    rw [dist_comm, dist_eq_norm, ← key hb, ← add_assoc, add_sub_cancel_left, hu]

/-- The corresponding bound on the total number of arms at any one hub. -/
theorem arm_card_le {P : Finset ℂ} {p : ℂ} {S : Finset (ℂ × ℂ)}
    (hS : ∀ a ∈ S, ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ a.1 + a.2 ≠ 0 ∧ p + (a.1 + a.2) ∈ P) :
    S.card ≤ 2 * P.card :=
  card_le_mul_card_image_of_maps_to (f := fun a : ℂ × ℂ ↦ p + (a.1 + a.2))
    (fun a ha ↦ (hS a ha).2.2.2) 2 fun q _ ↦
      arm_fiber_le_two S p q fun a ha ↦ ⟨(hS a ha).1, (hS a ha).2.1, (hS a ha).2.2.1⟩

private def isBase (p : ℂ) (e : ℂ × ℂ) : Prop := dist e.2 p = dist e.1 p

/-- At a fixed apex, the fibers on the two components of a base multiply. -/
private lemma arm_pairs_le (P : Finset ℂ) (p : ℂ) (S : Finset (ℂ × ℂ))
    (hS : ∀ a ∈ S, ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ a.1 + a.2 ≠ 0 ∧ p + (a.1 + a.2) ∈ P) :
    ((S ×ˢ S).filter fun t ↦ ‖t.1.1 + t.1.2‖ = ‖t.2.1 + t.2.2‖).card ≤
      4 * ((P ×ˢ P).bipartiteAbove isBase p).card := by
  let endpt (a : ℂ × ℂ) := p + (a.1 + a.2)
  let baseOf (t : (ℂ × ℂ) × (ℂ × ℂ)) := (endpt t.1, endpt t.2)
  refine card_le_mul_card_image_of_maps_to (f := baseOf) ?_ 4 ?_
  · intro t ht
    obtain ⟨hpair, heq⟩ := mem_filter.mp ht
    obtain ⟨ha, hb⟩ := mem_product.mp hpair
    exact (mem_bipartiteAbove _).mpr ⟨mem_product.mpr ⟨(hS _ ha).2.2.2, (hS _ hb).2.2.2⟩,
      by simpa only [isBase, baseOf, endpt, dist_eq_norm, add_sub_cancel_left] using heq.symm⟩
  · intro e _
    let F (q : ℂ) := S.filter fun a ↦ endpt a = q
    have bound (q : ℂ) : (F q).card ≤ 2 := arm_fiber_le_two S p q fun a ha ↦
      ⟨(hS a ha).1, (hS a ha).2.1, (hS a ha).2.2.1⟩
    refine (card_le_card (t := F e.1 ×ˢ F e.2) ?_).trans ?_
    · intro t ht
      obtain ⟨hpairs, he⟩ := mem_filter.mp ht
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hpairs).1
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha, congrArg Prod.fst he⟩,
        mem_filter.mpr ⟨hb, congrArg Prod.snd he⟩⟩
    · rw [card_product]
      exact Nat.mul_le_mul (bound e.1) (bound e.2)

/-- Fix the first endpoint `q`. For distinct apexes the other endpoint belongs
  to two prescribed circles. This count already includes the solution `r = q`;
  only coincident apexes require a separate estimate. -/
private lemma apex_moment (P : Finset ℂ) (q : ℂ) :
    (∑ r ∈ P, (P.bipartiteBelow isBase (q, r)).card ^ 2) ≤ 3 * P.card ^ 2 := by
  let ap (r : ℂ) := P.bipartiteBelow isBase (q, r)
  let both (r : ℂ) (e : ℂ × ℂ) := isBase e.1 (q, r) ∧ isBase e.2 (q, r)
  have diag : (∑ r ∈ P, (ap r).card) ≤ P.card ^ 2 := by
    rw [sq]
    exact P.sum_le_card_nsmul _ _ fun _ _ ↦ card_filter_le ..
  have pairs (r : ℂ) : P.offDiag.bipartiteAbove both r = (ap r).offDiag := by
    ext e
    simp only [mem_bipartiteAbove, mem_offDiag, ap, mem_bipartiteBelow, both]
    tauto
  have off : (∑ r ∈ P, (ap r).offDiag.card) ≤ 2 * P.card ^ 2 := calc
    _ = ∑ e ∈ P.offDiag, (P.bipartiteBelow both e).card := by
      simpa only [pairs] using
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow both (s := P) (t := P.offDiag))
    _ ≤ P.offDiag.card * 2 := by
      refine P.offDiag.sum_le_card_nsmul _ _ fun e he ↦ ?_
      exact two_circle_card_le_two (r := dist q e.1) (s := dist q e.2) (mem_offDiag.mp he).2.2
        fun r hr ↦ ((mem_bipartiteBelow both).mp hr).2
    _ ≤ _ := by
      rw [mul_comm 2, offDiag_card, sq]
      exact Nat.mul_le_mul_right 2 (Nat.sub_le ..)
  have split (r : ℂ) : (ap r).card ^ 2 = (ap r).card + (ap r).offDiag.card := by
    rw [sq, offDiag_card, Nat.add_sub_of_le (Nat.le_mul_self _)]
  change (∑ r ∈ P, (ap r).card ^ 2) ≤ _
  simp_rw [split, sum_add_distrib]
  omega

/-- Cauchy–Schwarz over all ordered bases, after forgetting the arm lifts. -/
private lemma base_count_sq (P : Finset ℂ) :
    (∑ p ∈ P, ((P ×ˢ P).bipartiteAbove isBase p).card) ^ 2 ≤ 3 * P.card ^ 5 := by
  let B := P ×ˢ P
  let d (e : ℂ × ℂ) := (P.bipartiteBelow isBase e).card
  have moment : (∑ e ∈ B, d e ^ 2) ≤ P.card * (3 * P.card ^ 2) := by
    rw [sum_product]
    exact P.sum_le_card_nsmul _ _ fun q _ ↦ apex_moment P q
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow isBase]
  calc
    _ ≤ B.card * ∑ e ∈ B, d e ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B.card * (P.card * (3 * P.card ^ 2)) := Nat.mul_le_mul_left _ moment
    _ = _ := by dsimp only [B]; rw [card_product]; ring

/-- A uniform fifth-power bound for the square of the raw equal-length pair count. -/
theorem isos_power : ∃ C : ℕ, ∀ (P : Finset ℂ) (A : ℂ → Finset (ℂ × ℂ)),
    (∀ p ∈ P, ∀ a ∈ A p, ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ a.1 + a.2 ≠ 0 ∧ p + (a.1 + a.2) ∈ P) →
    (isos P A)^2 ≤ C * P.card^5 := by
  refine ⟨48, ?_⟩
  intro P A hA
  let T := ∑ p ∈ P, ((P ×ˢ P).bipartiteAbove isBase p).card
  have count : isos P A ≤ 4 * T := by
    dsimp only [T]
    rw [isos, mul_sum]
    exact sum_le_sum fun p hp ↦ arm_pairs_le P p (A p) (hA p hp)
  calc
    (isos P A) ^ 2 ≤ (4 * T) ^ 2 := Nat.pow_le_pow_left count 2
    _ = 4 ^ 2 * T ^ 2 := mul_pow ..
    _ ≤ 4 ^ 2 * (3 * P.card ^ 5) := Nat.mul_le_mul_left _ (base_count_sq P)
    _ = _ := by ring

end
end Audit104.CrossPower
