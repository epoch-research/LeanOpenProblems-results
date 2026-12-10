import FormalConjecturesUtil

/-! # Removing a finite set of distances from a dense family of unit circles -/

namespace Erdos104.FiniteInput

open Finset EuclideanGeometry
open scoped EuclideanGeometry

/-- Cauchy–Schwarz and a count of length-two walks, separating the diagonal. -/
private theorem card_rel_sq_le_of_codegree {α β : Type*} (A : Finset α) (B : Finset β)
    (R : α → β → Prop) [DecidableRel R] (k : ℕ)
    (hdeg : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (A.filter fun x => R x p ∧ R x q).card ≤ k) :
    ((A ×ˢ B).filter fun xy => R xy.1 xy.2).card ^ 2 ≤
      A.card * (A.card * B.card + k * B.card ^ 2) := by
  classical
  let T (x : α) := B.filter (R x)
  let S (x : α) (pq : β × β) : Prop := R x pq.1 ∧ R x pq.2
  have nT : ((A ×ˢ B).filter fun xy => R xy.1 xy.2).card = ∑ x ∈ A, (T x).card := by
    simp only [T, card_filter, sum_product]
  have kT (x : α) : (T x).card ^ 2 = ((B ×ˢ B).bipartiteAbove S x).card := by
    change _ = ((B ×ˢ B).filter fun pq => R x pq.1 ∧ R x pq.2).card
    simp only [T, filter_product, card_product, pow_two]
  rw [nT]
  apply (sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => (T x).card)).trans
  apply Nat.mul_le_mul_left
  simp only [kT]
  rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow S (s := A) (t := B ×ˢ B), sum_product]
  calc
    _ ≤ ∑ p ∈ B, ∑ q ∈ B, ((if q = p then A.card else 0) + k) := by
      refine sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
      by_cases hpq : p = q
      · subst q
        exact (card_filter_le ..).trans (by simp)
      · simpa [Ne.symm hpq, bipartiteBelow, S] using hdeg p hp q hq hpq
    _ = _ := by simp [sum_add_distrib]; ring

/-- Two distinct fixed points and two specified radii have at most two common neighbors. -/
private theorem card_filter_dist_dist_le_two (P : Finset ℝ²) {p q : ℝ²} (hpq : p ≠ q) (r s : ℝ) :
    (P.filter fun x => dist x p = r ∧ dist x q = s).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp h
  let S : Sphere ℝ² := ⟨p,r⟩
  let T : Sphere ℝ² := ⟨q,s⟩
  have hST : S ≠ T := fun hh => hpq (congrArg Sphere.center hh)
  have hmem (x : ℝ²) (hx : x ∈ P.filter fun x => dist x p = r ∧ dist x q = s) : x ∈ S ∧ x ∈ T :=
    ⟨mem_sphere.mpr (mem_filter.mp hx).2.1, mem_sphere.mpr (mem_filter.mp hx).2.2⟩
  have H := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two (by simp) hST hab
    (hmem _ ha).1 (hmem _ hb).1 (hmem _ hc).1 (hmem _ ha).2 (hmem _ hb).2 (hmem _ hc).2
  exact H.elim (fun hc => hac hc.symm) (fun hc => hbc hc.symm)

/-- For a finite distance set `D`, the square of the ordered pair count is `O_D(n³)`. -/
private theorem card_distance_pairs_sq_le (P : Finset ℝ²) (D : Finset ℝ) :
    ((P ×ˢ P).filter fun xy => dist xy.1 xy.2 ∈ D).card ^ 2 ≤
      (1 + 2 * D.card ^ 2) * P.card ^ 3 := by
  classical
  have hh : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (P.filter fun x => dist x p ∈ D ∧ dist x q ∈ D).card ≤ 2 * D.card ^ 2 := by
    intro p _ q _ hne
    calc
      _ ≤ ((D ×ˢ D).biUnion fun rs => P.filter fun x => dist x p = rs.1 ∧ dist x q = rs.2).card := by
        apply card_le_card
        intro x hx
        have hx' := mem_filter.mp hx
        exact mem_biUnion.mpr ⟨(dist x p,dist x q),mem_product.mpr hx'.2,mem_filter.mpr ⟨hx'.1,rfl,rfl⟩⟩
      _ ≤ _ := card_biUnion_le
      _ ≤ (D ×ˢ D).card • 2 := (D ×ˢ D).sum_le_card_nsmul _ _ fun rs _ => card_filter_dist_dist_le_two P hne rs.1 rs.2
      _ = _ := by simp [pow_two]; ring
  apply (card_rel_sq_le_of_codegree P P (fun p q => dist p q ∈ D) _ hh).trans
  exact le_of_eq (by ring)

private theorem nat_mul_card_distance_pairs_le_sq (k : ℕ) (P : Finset ℝ²) (D : Finset ℝ)
    (h : k ^ 2 * (1 + 2 * D.card ^ 2) ≤ P.card) :
    k * ((P ×ˢ P).filter fun xy => dist xy.1 xy.2 ∈ D).card ≤ P.card ^ 2 := by
  apply (Nat.pow_le_pow_iff_left (n := 2) (by norm_num)).mp
  calc
    _ = k ^ 2 * (((P ×ˢ P).filter fun xy => dist xy.1 xy.2 ∈ D).card ^ 2) := by ring
    _ ≤ k ^ 2 * ((1 + 2 * D.card ^ 2) * P.card ^ 3) := Nat.mul_le_mul_left _ (card_distance_pairs_sq_le P D)
    _ = (k ^ 2 * (1 + 2 * D.card ^ 2)) * P.card ^ 3 := by ring
    _ ≤ P.card * P.card ^ 3 := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- Discard every center seeing distinct points of `P` at a distance in `D`.
Each such pair costs at most two centers, so at the stated threshold a factor of two
in the density denominator suffices. -/
theorem exists_avoiding_centers (P C : Finset ℝ²) (D : Finset ℝ) (d : ℕ)
    (hden : P.card ^ 2 ≤ d * C.card) (hn : (4 * d) ^ 2 * (1 + 2 * D.card ^ 2) ≤ P.card) :
    ∃ G : Finset ℝ², G ⊆ C ∧ P.card ^ 2 ≤ (2 * d) * G.card ∧
      ∀ c ∈ G, ∀ p ∈ P, dist p c = 1 → ∀ q ∈ P, dist q c = 1 → p ≠ q → dist p q ∉ D := by
  classical
  let E := (P ×ˢ P).filter fun xy => dist xy.1 xy.2 ∈ D
  let A := E.filter fun xy => xy.1 ≠ xy.2
  let hit (xy : ℝ² × ℝ²) := C.filter fun c => dist c xy.1 = 1 ∧ dist c xy.2 = 1
  let B := A.biUnion hit
  have hB : B.card ≤ 2 * E.card := calc
    B.card ≤ ∑ xy ∈ A, (hit xy).card := card_biUnion_le
    _ ≤ A.card • 2 := A.sum_le_card_nsmul _ _ fun xy hxy =>
      card_filter_dist_dist_le_two C (mem_filter.mp hxy).2 1 1
    _ ≤ 2 * E.card := by
      have hA : A.card ≤ E.card := card_filter_le ..
      simpa [nsmul_eq_mul, mul_comm] using Nat.mul_le_mul_right 2 hA
  have hsmall : (2 * d) * B.card ≤ P.card ^ 2 := calc
    _ ≤ (2 * d) * (2 * E.card) := Nat.mul_le_mul_left _ hB
    _ = (4 * d) * E.card := by ring
    _ ≤ _ := nat_mul_card_distance_pairs_le_sq _ P D hn
  refine ⟨C \ B, sdiff_subset, ?_, ?_⟩
  · have hdouble : 2 * P.card ^ 2 ≤ (2 * d) * ((C \ B).card + B.card) := calc
      _ ≤ 2 * (d * C.card) := Nat.mul_le_mul_left _ hden
      _ = (2 * d) * C.card := (mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ card_le_card_sdiff_add_card
    rw [mul_add] at hdouble
    omega
  · intro c hc p hp hpc q hq hqc hpq hD
    apply (mem_sdiff.mp hc).2
    refine mem_biUnion.mpr ⟨(p,q), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩, hD⟩, hpq⟩, ?_⟩
    exact mem_filter.mpr ⟨(mem_sdiff.mp hc).1, (dist_comm c p).trans hpc, (dist_comm c q).trans hqc⟩

end Erdos104.FiniteInput
