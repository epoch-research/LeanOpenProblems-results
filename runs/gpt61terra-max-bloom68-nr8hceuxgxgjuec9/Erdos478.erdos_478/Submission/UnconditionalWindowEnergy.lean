import Submission.CollisionBounds
import Submission.MomentReduction

/-!
# An unconditional global factorial collision bound

We use all length-`H` sliding windows, intersected with the index interval.
The boundary windows are included: each index belongs to exactly `H` windows.
A finite Cauchy--Schwarz inequality, followed by the fixed-gap root bound,
controls the *global*, ordered collision energy with the exact cubic coefficient.
Optimising at the integer square root gives `p ≤ 4 |A_p|²` for every prime.
These are finite results and do not prove the conjectured image-density limit.
-/

open Finset
open scoped BigOperators

namespace Erdos478

/-- Ordered equal-value pairs, including the diagonal. -/
def collisionEnergy {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) : ℕ :=
  ((s ×ˢ s).filter fun ij => f ij.1 = f ij.2).card

/-- Increasing equal-value pairs.  These count each off-diagonal collision once. -/
def increasingCollisionPairs {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (f : ℕ → β) : Finset (ℕ × ℕ) :=
  (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ f ij.1 = f ij.2

/-- Energy is the sum of squared fibre sizes over any set containing the image. -/
theorem collisionEnergy_eq_sum_fibres {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (t : Finset β) (ht : s.image f ⊆ t) :
    collisionEnergy s f = ∑ a ∈ t, ((s.filter fun i => f i = a).card) ^ 2 := by
  classical
  let E : Finset (α × α) := (s ×ˢ s).filter fun ij => f ij.1 = f ij.2
  have hmaps : Set.MapsTo (fun ij : α × α => f ij.1) (↑E : Set (α × α)) (↑t : Set β) := by
    intro ij hij
    have hs : ij.1 ∈ s := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
    exact ht (Finset.mem_image_of_mem f hs)
  have hcount := Finset.card_eq_sum_card_fiberwise hmaps
  change E.card = ∑ a ∈ t, (E.filter fun ij => f ij.1 = a).card at hcount
  change E.card = _
  rw [hcount]
  apply Finset.sum_congr rfl
  intro a ha
  have hfibre : (E.filter fun ij => f ij.1 = a) =
      ((s.filter fun i => f i = a) ×ˢ (s.filter fun i => f i = a)) := by
    ext ij
    rcases ij with ⟨i, j⟩
    simp only [E, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, hij⟩, hia⟩
      exact ⟨⟨hi, hia⟩, hj, hij.symm.trans hia⟩
    · rintro ⟨⟨hi, hia⟩, hj, hja⟩
      exact ⟨⟨⟨hi, hj⟩, hia.trans hja.symm⟩, hia⟩
  rw [hfibre, Finset.card_product, pow_two]

/-- The usual energy--image Cauchy--Schwarz inequality for an arbitrary finite map. -/
theorem card_sq_le_image_card_mul_collisionEnergy {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) :
    s.card ^ 2 ≤ (s.image f).card * collisionEnergy s f := by
  classical
  have hfib : (∑ a ∈ s.image f, (s.filter fun i => f i = a).card) = s.card :=
    (Finset.card_eq_sum_card_image f s).symm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (s.image f)
    (fun _ => 1) (fun a => (s.filter fun i => f i = a).card)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [hfib, ← collisionEnergy_eq_sum_fibres s f (s.image f) (Subset.rfl)] at hcs
  exact hcs

/-- The ordered energy is the diagonal plus twice the increasing-pair count. -/
theorem collisionEnergy_eq_card_add_twice {β : Type*} [DecidableEq β]
    (s : Finset ℕ) (f : ℕ → β) :
    collisionEnergy s f = s.card + 2 * (increasingCollisionPairs s f).card := by
  classical
  let E : Finset (ℕ × ℕ) := (s ×ˢ s).filter fun ij => f ij.1 = f ij.2
  let D : Finset (ℕ × ℕ) := E.filter fun ij => ij.1 = ij.2
  let N : Finset (ℕ × ℕ) := E.filter fun ij => ij.1 ≠ ij.2
  let L : Finset (ℕ × ℕ) := N.filter fun ij => ij.1 < ij.2
  let R : Finset (ℕ × ℕ) := N.filter fun ij => ¬ ij.1 < ij.2
  have hpartition₁ : D.card + N.card = E.card := by
    simpa only [D, N] using (Finset.card_filter_add_card_filter_not (s := E)
      (fun ij => ij.1 = ij.2))
  have hpartition₂ : L.card + R.card = N.card := by
    simpa only [L, R] using (Finset.card_filter_add_card_filter_not (s := N)
      (fun ij => ij.1 < ij.2))
  have hdiag : D.card = s.card := by
    apply Finset.card_bij' (s := D) (t := s) (fun ij _ => ij.1) (fun i _ => (i, i))
    · intro ij hij
      exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).1).1
    · intro i hi
      simp [D, E, hi]
    · intro ij hij
      have heq := (Finset.mem_filter.mp hij).2
      rcases ij with ⟨i, j⟩
      change i = j at heq
      subst j
      rfl
    · intro i hi
      rfl
  have hleft : L = increasingCollisionPairs s f := by
    ext ij
    rcases ij with ⟨i, j⟩
    simp only [L, N, E, increasingCollisionPairs, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨⟨hi, hj⟩, heq⟩, hne⟩, hlt⟩
      exact ⟨⟨hi, hj⟩, hlt, heq⟩
    · rintro ⟨⟨hi, hj⟩, hlt, heq⟩
      exact ⟨⟨⟨⟨hi, hj⟩, heq⟩, hlt.ne⟩, hlt⟩
  have hright : R.card = L.card := by
    apply Finset.card_equiv (Equiv.prodComm ℕ ℕ)
    intro ij
    rcases ij with ⟨i, j⟩
    simp only [R, L, N, E, Finset.mem_filter, Finset.mem_product,
      Equiv.prodComm_apply, Prod.swap]
    constructor
    · rintro ⟨⟨⟨⟨hi, hj⟩, heq⟩, hne⟩, hnotlt⟩
      exact ⟨⟨⟨⟨hj, hi⟩, heq.symm⟩, hne.symm⟩, by omega⟩
    · rintro ⟨⟨⟨⟨hj, hi⟩, heq⟩, hne⟩, hlt⟩
      exact ⟨⟨⟨⟨hi, hj⟩, heq.symm⟩, hne.symm⟩, by omega⟩
  change E.card = _
  rw [hdiag] at hpartition₁
  rw [hright, hleft] at hpartition₂
  omega


/- ## Window incidence and Cauchy--Schwarz -/

/-- Right endpoints of every intersected length-`H` window on `1, ..., p-1`. -/
def slidingWindowEnds (p H : ℕ) : Finset ℕ := Finset.Ico 1 (p - 1 + H)

/-- The indices in the length-`H` window ending at `t`, intersected with `1, ..., p-1`. -/
def slidingWindowIndices (p H t : ℕ) : Finset ℕ :=
  (Finset.Ico 1 p).filter fun n => n ≤ t ∧ t < n + H

/-- Transposing the two finite sums counts a finite incidence relation in either order. -/
theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (r : α → β → Prop) [DecidableRel r] :
    (∑ a ∈ s, (t.filter fun b => r a b).card) =
      ∑ b ∈ t, (s.filter fun a => r a b).card := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- All `H` eligible endpoints of an index are present, including near the boundaries. -/
theorem slidingWindowEnds_filter_eq (p H n : ℕ) (hn : n ∈ Finset.Ico 1 p) :
    (slidingWindowEnds p H).filter (fun t => n ≤ t ∧ t < n + H) =
      Finset.Ico n (n + H) := by
  ext t
  simp only [slidingWindowEnds, Finset.mem_filter, Finset.mem_Ico]
  have hn' := Finset.mem_Ico.mp hn
  omega

/-- A finite subset of the index interval contributes exactly `H` incidences per index. -/
theorem sum_slidingWindow_incidence (p H : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.Ico 1 p) :
    (∑ t ∈ slidingWindowEnds p H, (s.filter fun n => n ≤ t ∧ t < n + H).card) =
      s.card * H := by
  rw [sum_card_filter_comm]
  apply Finset.sum_const_nat
  intro n hn
  rw [slidingWindowEnds_filter_eq p H n (hs hn), Nat.card_Ico, Nat.add_sub_cancel_left]

/-- The boundary-inclusive windows contain exactly `(p-1)H` indices in total. -/
theorem sum_slidingWindowIndices_card (p H : ℕ) :
    (∑ t ∈ slidingWindowEnds p H, (slidingWindowIndices p H t).card) = (p - 1) * H := by
  simpa only [slidingWindowIndices, Nat.card_Ico] using
    sum_slidingWindow_incidence p H (Finset.Ico 1 p) (Subset.rfl)

/-- Each fibre of an arbitrary word is also counted exactly `H` times. -/
theorem sum_slidingWindow_fibre {β : Type*} [DecidableEq β]
    (p H : ℕ) (f : ℕ → β) (a : β) :
    (∑ t ∈ slidingWindowEnds p H,
      ((slidingWindowIndices p H t).filter fun n => f n = a).card) =
      H * (((Finset.Ico 1 p).filter fun n => f n = a).card) := by
  classical
  let s := (Finset.Ico 1 p).filter fun n => f n = a
  have heq (t : ℕ) : (slidingWindowIndices p H t).filter (fun n => f n = a) =
      s.filter (fun n => n ≤ t ∧ t < n + H) := by
    ext n
    simp only [slidingWindowIndices, s, Finset.mem_filter]
    tauto
  simp_rw [heq]
  rw [sum_slidingWindow_incidence p H s (Finset.filter_subset _ _), Nat.mul_comm]

/-- Window averaging controls global energy by the total window energy. -/
theorem slidingWindow_cauchy_energy {β : Type*} [DecidableEq β]
    (p H : ℕ) (f : ℕ → β) :
    H ^ 2 * collisionEnergy (Finset.Ico 1 p) f ≤
      (p - 1 + H - 1) *
        ∑ t ∈ slidingWindowEnds p H, collisionEnergy (slidingWindowIndices p H t) f := by
  classical
  let s : Finset ℕ := Finset.Ico 1 p
  let A : Finset β := s.image f
  let W : Finset ℕ := slidingWindowEnds p H
  have hWcard : W.card = p - 1 + H - 1 := by
    simp only [W, slidingWindowEnds, Nat.card_Ico]
  have hbound (a : β) :
      H ^ 2 * ((s.filter fun n => f n = a).card) ^ 2 ≤
        W.card * ∑ t ∈ W, ((slidingWindowIndices p H t).filter fun n => f n = a).card ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) W (fun _ => 1)
      (fun t => ((slidingWindowIndices p H t).filter fun n => f n = a).card)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    rw [sum_slidingWindow_fibre p H f a, mul_pow] at hcs
    exact hcs
  have hglobal := collisionEnergy_eq_sum_fibres s f A (Subset.rfl)
  have hwindow (t : ℕ) :
      collisionEnergy (slidingWindowIndices p H t) f =
        ∑ a ∈ A, ((slidingWindowIndices p H t).filter fun n => f n = a).card ^ 2 := by
    apply collisionEnergy_eq_sum_fibres
    apply Finset.image_subset_image
    exact Finset.filter_subset _ _
  rw [← hWcard]
  change H ^ 2 * collisionEnergy s f ≤ W.card *
    ∑ t ∈ W, collisionEnergy (slidingWindowIndices p H t) f
  calc
    H ^ 2 * collisionEnergy s f =
        ∑ a ∈ A, H ^ 2 * ((s.filter fun n => f n = a).card) ^ 2 := by
      rw [hglobal, Finset.mul_sum]
    _ ≤ ∑ a ∈ A, W.card *
        ∑ t ∈ W, ((slidingWindowIndices p H t).filter fun n => f n = a).card ^ 2 := by
      exact Finset.sum_le_sum fun a _ => hbound a
    _ = W.card * ∑ t ∈ W, collisionEnergy (slidingWindowIndices p H t) f := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      exact (hwindow t).symm


/- ## Factorial-specific short-gap estimate -/

/-- The factorial residue word on natural indices. -/
def factorialResidueWord (p n : ℕ) : ℕ := n.factorial % p

/-- The global ordered factorial collision energy on `1, ..., p-1`. -/
def factorialCollisionEnergy (p : ℕ) : ℕ :=
  collisionEnergy (Finset.Ico 1 p) (factorialResidueWord p)

/-- The energy is the advertised cardinality of the ordered collision-pair set. -/
theorem factorialCollisionEnergy_eq_card (p : ℕ) :
    factorialCollisionEnergy p =
      (((Finset.Ico 1 p).product (Finset.Ico 1 p)).filter
        fun ij => ij.1.factorial % p = ij.2.factorial % p).card := by
  rfl

/-- An increasing collision inside a window has gap at most `H-1`. -/
theorem windowIncreasingCollisions_subset (p H t : ℕ) (hH : 1 ≤ H) :
    increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p) ⊆
      (factorialShortGapCollisions p (H - 1)).filter
        (fun ij => ij.1 ≤ t ∧ t < ij.1 + H) := by
  intro ij hij
  obtain ⟨hprod, hlt, heq⟩ := Finset.mem_filter.mp hij
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hprod
  obtain ⟨hiindex, hiwin⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjindex, hjwin⟩ := Finset.mem_filter.mp hj
  have hi' := Finset.mem_Ico.mp hiindex
  have hj' := Finset.mem_Ico.mp hjindex
  apply Finset.mem_filter.mpr
  constructor
  · unfold factorialShortGapCollisions
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hi'.2⟩,
         Finset.mem_Ico.mpr ⟨Nat.zero_le _, hj'.2⟩⟩
    · refine ⟨hlt, ?_, ?_⟩
      · omega
      · exact heq
  · exact hiwin

/-- Even without a lower-bound condition on the first index, at most `H` windows contain it. -/
theorem sum_window_pair_incidence_le (p H : ℕ) (C : Finset (ℕ × ℕ)) :
    (∑ t ∈ slidingWindowEnds p H,
      (C.filter fun ij => ij.1 ≤ t ∧ t < ij.1 + H).card) ≤ C.card * H := by
  rw [sum_card_filter_comm]
  calc
    (∑ ij ∈ C, ((slidingWindowEnds p H).filter
        fun t => ij.1 ≤ t ∧ t < ij.1 + H).card) ≤ ∑ _ij ∈ C, H := by
      apply Finset.sum_le_sum
      intro ij hij
      have hsub : (slidingWindowEnds p H).filter
          (fun t => ij.1 ≤ t ∧ t < ij.1 + H) ⊆ Finset.Ico ij.1 (ij.1 + H) := by
        intro t ht
        exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
      simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using Finset.card_le_card hsub
    _ = C.card * H := by simp

/-- Summed increasing collisions in windows are bounded by `H` times all short collisions. -/
theorem sum_windowIncreasingCollisions_le (p H : ℕ) (hH : 1 ≤ H) :
    (∑ t ∈ slidingWindowEnds p H,
      (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card) ≤
        (factorialShortGapCollisions p (H - 1)).card * H := by
  calc
    (∑ t ∈ slidingWindowEnds p H,
      (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card) ≤
        ∑ t ∈ slidingWindowEnds p H,
          ((factorialShortGapCollisions p (H - 1)).filter
            fun ij => ij.1 ≤ t ∧ t < ij.1 + H).card := by
      apply Finset.sum_le_sum
      intro t ht
      exact Finset.card_le_card (windowIncreasingCollisions_subset p H t hH)
    _ ≤ (factorialShortGapCollisions p (H - 1)).card * H :=
      sum_window_pair_incidence_le p H (factorialShortGapCollisions p (H - 1))

/-- The fixed-gap root bound implies this division-free triangular estimate. -/
theorem twice_shortGapCollisions_card_le (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    2 * (factorialShortGapCollisions p (H - 1)).card ≤ (H - 1) * H := by
  have hshort := factorialShortGapCollisions_card_le p (H - 1) hp
  have hmul := Nat.mul_le_mul_left 2 hshort
  have hdiv := Nat.mul_div_le ((H - 1) * ((H - 1) + 1)) 2
  have heq : H - 1 + 1 = H := Nat.sub_add_cancel hH
  simpa only [heq] using hmul.trans hdiv

/-- Total energy in all intersected windows, before the last polynomial simplification. -/
theorem sum_factorial_window_energy_le (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    (∑ t ∈ slidingWindowEnds p H,
      collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p)) ≤
        (p - 1) * H + H ^ 2 * (H - 1) := by
  let C := factorialShortGapCollisions p (H - 1)
  have hinc := sum_windowIncreasingCollisions_le p H hH
  change (∑ t ∈ slidingWindowEnds p H,
      (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card) ≤
      C.card * H at hinc
  have hshort : 2 * C.card ≤ (H - 1) * H := twice_shortGapCollisions_card_le p H hp hH
  have hexact : (∑ t ∈ slidingWindowEnds p H,
      collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p)) =
      (p - 1) * H + 2 * ∑ t ∈ slidingWindowEnds p H,
        (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card := by
    simp_rw [collisionEnergy_eq_card_add_twice]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slidingWindowIndices_card]
  calc
    (∑ t ∈ slidingWindowEnds p H,
      collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p)) =
        (p - 1) * H + 2 * ∑ t ∈ slidingWindowEnds p H,
          (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card :=
      hexact
    _ ≤ (p - 1) * H + 2 * (C.card * H) := by
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hinc) _
    _ ≤ (p - 1) * H + H ^ 2 * (H - 1) := by
      apply Nat.add_le_add_left _
      calc
        2 * (C.card * H) = (2 * C.card) * H := by ring
        _ ≤ ((H - 1) * H) * H := Nat.mul_le_mul_right H hshort
        _ = H ^ 2 * (H - 1) := by ring

/-- Unconditional global ordered collision energy: a division-free polynomial bound. -/
theorem factorialCollisionEnergy_window_bound (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    H ^ 2 * factorialCollisionEnergy p ≤
      (p - 1 + H - 1) * ((p - 1) * H + H ^ 2 * (H - 1)) := by
  calc
    H ^ 2 * factorialCollisionEnergy p ≤
        (p - 1 + H - 1) * ∑ t ∈ slidingWindowEnds p H,
          collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p) :=
      slidingWindow_cauchy_energy p H (factorialResidueWord p)
    _ ≤ (p - 1 + H - 1) * ((p - 1) * H + H ^ 2 * (H - 1)) :=
      Nat.mul_le_mul_left _ (sum_factorial_window_energy_le p H hp hH)

/-- A simpler polynomial consequence, with no natural subtraction inside the cubic term. -/
theorem factorialCollisionEnergy_window_bound_cubic (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    H ^ 2 * factorialCollisionEnergy p ≤
      (p - 1 + H - 1) * ((p - 1) * H + H ^ 3) := by
  have hpoly : H ^ 2 * (H - 1) ≤ H ^ 3 := by
    calc
      H ^ 2 * (H - 1) ≤ H ^ 2 * H := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = H ^ 3 := by ring
  exact (factorialCollisionEnergy_window_bound p H hp hH).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hpoly _))


/- ## Pointwise image lower bounds -/

/-- Cauchy--Schwarz relates the specified image cardinality to the ordered energy. -/
theorem factorialResidues_card_mul_energy (p : ℕ) :
    (p - 1) ^ 2 ≤ (factorialResidues p).card * factorialCollisionEnergy p := by
  have h := card_sq_le_image_card_mul_collisionEnergy (Finset.Ico 1 p) (factorialResidueWord p)
  rw [Nat.card_Ico] at h
  change (p - 1) ^ 2 ≤ ((Finset.Ico 1 p).image (factorialResidueWord p)).card *
    collisionEnergy (Finset.Ico 1 p) (factorialResidueWord p)
  exact h

/-- Optimising at the integer square root gives a fully explicit finite bound. -/
theorem sqrt_pred_le_four_factorialResidues_card (p : ℕ) (hp : p.Prime) :
    Nat.sqrt (p - 1) ≤ 4 * (factorialResidues p).card := by
  let q := p - 1
  let H := Nat.sqrt q
  let A := (factorialResidues p).card
  let E := factorialCollisionEnergy p
  have hq : 0 < q := by dsimp [q]; have := hp.two_le; omega
  have hH : 0 < H := (Nat.sqrt_pos).mpr hq
  have hHleq : H ≤ q := Nat.sqrt_le_self q
  have hHsq : H ^ 2 ≤ q := Nat.sqrt_le' q
  have hwindow : H ^ 2 * E ≤ (q + H - 1) * (q * H + H ^ 3) :=
    factorialCollisionEnergy_window_bound_cubic p H hp hH
  have hfirst : q + H - 1 ≤ 2 * q := by omega
  have hcubic : H ^ 3 ≤ q * H := by
    calc
      H ^ 3 = H ^ 2 * H := by ring
      _ ≤ q * H := Nat.mul_le_mul_right H hHsq
  have hsecond : q * H + H ^ 3 ≤ 2 * q * H := by
    calc
      q * H + H ^ 3 ≤ q * H + q * H := Nat.add_le_add_left hcubic _
      _ = 2 * q * H := by ring
  have hprod : (q + H - 1) * (q * H + H ^ 3) ≤ 4 * q ^ 2 * H := by
    calc
      (q + H - 1) * (q * H + H ^ 3) ≤ (2 * q) * (2 * q * H) :=
        Nat.mul_le_mul hfirst hsecond
      _ = 4 * q ^ 2 * H := by ring
  have hHE : H * E ≤ 4 * q ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ hH
    calc
      (H * E) * H = H ^ 2 * E := by ring
      _ ≤ (q + H - 1) * (q * H + H ^ 3) := hwindow
      _ ≤ (4 * q ^ 2) * H := hprod
  have hcs : q ^ 2 ≤ A * E := factorialResidues_card_mul_energy p
  have hcombine : q ^ 2 * H ≤ q ^ 2 * (4 * A) := by
    calc
      q ^ 2 * H ≤ (A * E) * H := Nat.mul_le_mul_right H hcs
      _ = A * (H * E) := by ring
      _ ≤ A * (4 * q ^ 2) := Nat.mul_le_mul_left A hHE
      _ = q ^ 2 * (4 * A) := by ring
  exact Nat.le_of_mul_le_mul_left hcombine (pow_pos hq 2)

/-- A square-free formulation of the lower bound, with the integer square root eliminated. -/
theorem prime_le_four_image_add_one_sq (p : ℕ) (hp : p.Prime) :
    p ≤ (4 * (factorialResidues p).card + 1) ^ 2 := by
  have hfloor := Nat.succ_le_succ_sqrt' (p - 1)
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp'] at hfloor
  exact hfloor.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (sqrt_pred_le_four_factorialResidues_card p hp) 1) 2)

/-- The factorial-residue set is nonempty for each prime. -/
theorem factorialResidues_card_pos (p : ℕ) (hp : p.Prime) :
    0 < (factorialResidues p).card := by
  apply Finset.card_pos.mpr
  refine ⟨(1 : ℕ).factorial % p, ?_⟩
  exact Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨le_rfl, hp.one_lt⟩)

/-- A particularly simple finite image inequality, valid for every prime. -/
theorem prime_le_twentyfive_image_sq (p : ℕ) (hp : p.Prime) :
    p ≤ 25 * (factorialResidues p).card ^ 2 := by
  have hpos := factorialResidues_card_pos p hp
  have hle : 4 * (factorialResidues p).card + 1 ≤
      5 * (factorialResidues p).card := by omega
  calc
    p ≤ (4 * (factorialResidues p).card + 1) ^ 2 := prime_le_four_image_add_one_sq p hp
    _ ≤ (5 * (factorialResidues p).card) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 25 * (factorialResidues p).card ^ 2 := by ring

/-- In real notation, `|A_p| ≥ √p / 5` for every prime `p`. -/
theorem sqrt_prime_div_five_le_factorialResidues_card (p : ℕ) (hp : p.Prime) :
    Real.sqrt (p : ℝ) / 5 ≤ ((factorialResidues p).card : ℝ) := by
  have hnat := prime_le_twentyfive_image_sq p hp
  have hreal : (p : ℝ) ≤ 25 * ((factorialResidues p).card : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hsqrt : Real.sqrt (p : ℝ) ≤ 5 * ((factorialResidues p).card : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [hreal]
  linarith


/- ## Retaining the exact number of windows for each gap -/

/-- Each window collision is short and both endpoints are in the window. -/
theorem windowIncreasingCollisions_subset_both (p H t : ℕ) (hH : 1 ≤ H) :
    increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p) ⊆
      (factorialShortGapCollisions p (H - 1)).filter
        (fun ij => (ij.1 ≤ t ∧ t < ij.1 + H) ∧ (ij.2 ≤ t ∧ t < ij.2 + H)) := by
  intro ij hij
  have hfirst := Finset.mem_filter.mp (windowIncreasingCollisions_subset p H t hH hij)
  have hj := (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2
  have hjwin := (Finset.mem_filter.mp hj).2
  exact Finset.mem_filter.mpr ⟨hfirst.1, hfirst.2, hjwin⟩

/-- For an increasing pair `i < j`, at most `H - (j-i)` windows contain both indices. -/
theorem sum_window_pair_incidence_weighted_le (p H : ℕ) (C : Finset (ℕ × ℕ))
    (hinc : ∀ ij ∈ C, ij.1 < ij.2) :
    (∑ t ∈ slidingWindowEnds p H,
      (C.filter fun ij => (ij.1 ≤ t ∧ t < ij.1 + H) ∧
        (ij.2 ≤ t ∧ t < ij.2 + H)).card) ≤
      ∑ ij ∈ C, (H - (ij.2 - ij.1)) := by
  rw [sum_card_filter_comm]
  apply Finset.sum_le_sum
  intro ij hij
  have hlt := hinc ij hij
  have hsub : (slidingWindowEnds p H).filter
      (fun t => (ij.1 ≤ t ∧ t < ij.1 + H) ∧ (ij.2 ≤ t ∧ t < ij.2 + H)) ⊆
        Finset.Ico ij.2 (ij.1 + H) := by
    intro t ht
    obtain ⟨ht', hfirst, hsecond⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Ico.mpr ⟨hsecond.1, hfirst.2⟩
  have hcount := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcount
  have heq : ij.1 + H - ij.2 = H - (ij.2 - ij.1) := by omega
  simpa only [heq] using hcount

/-- Decompose a weighted short-collision sum by its unique positive gap. -/
theorem weighted_shortGapCollisions_eq_sum (p H : ℕ) :
    (∑ ij ∈ factorialShortGapCollisions p (H - 1), (H - (ij.2 - ij.1))) =
      ∑ d ∈ Finset.Icc 1 (H - 1), (factorialGapCollisions p d).card * (H - d) := by
  classical
  have hdisj : (↑(Finset.Icc 1 (H - 1)) : Set ℕ).PairwiseDisjoint
      (fun d => (factorialGapCollisions p d).image (fun n => (n, n + d))) := by
    intro d _ e _ hde
    apply Finset.disjoint_left.mpr
    intro ij hijd hije
    rcases Finset.mem_image.mp hijd with ⟨n, hn, rfl⟩
    rcases Finset.mem_image.mp hije with ⟨m, hm, heq⟩
    have hfst : m = n := congrArg Prod.fst heq
    have hsnd : m + e = n + d := congrArg Prod.snd heq
    apply hde
    omega
  rw [factorialShortGapCollisions_eq_biUnion, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_image]
  · simp
  · intro a ha b hb heq
    exact congrArg Prod.fst heq

/-- The total number of increasing collisions, summed over windows, has the exact weights. -/
theorem sum_windowIncreasingCollisions_weighted_le (p H : ℕ) (hp : p.Prime)
    (hH : 1 ≤ H) :
    (∑ t ∈ slidingWindowEnds p H,
      (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card) ≤
        ∑ d ∈ Finset.Icc 1 (H - 1), d * (H - d) := by
  let C := factorialShortGapCollisions p (H - 1)
  have hinc : ∀ ij ∈ C, ij.1 < ij.2 := by
    intro ij hij
    exact (Finset.mem_filter.mp hij).2.1
  calc
    (∑ t ∈ slidingWindowEnds p H,
      (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card) ≤
        ∑ t ∈ slidingWindowEnds p H,
          (C.filter fun ij => (ij.1 ≤ t ∧ t < ij.1 + H) ∧
            (ij.2 ≤ t ∧ t < ij.2 + H)).card := by
      apply Finset.sum_le_sum
      intro t ht
      exact Finset.card_le_card (windowIncreasingCollisions_subset_both p H t hH)
    _ ≤ ∑ ij ∈ C, (H - (ij.2 - ij.1)) :=
      sum_window_pair_incidence_weighted_le p H C hinc
    _ = ∑ d ∈ Finset.Icc 1 (H - 1), (factorialGapCollisions p d).card * (H - d) :=
      weighted_shortGapCollisions_eq_sum p H
    _ ≤ ∑ d ∈ Finset.Icc 1 (H - 1), d * (H - d) := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.mul_le_mul_right _ (factorialGapCollisions_card_le p d hp
        (Finset.mem_Icc.mp hd).1)

/-- A division-free identity for the elementary weighted gap sum. -/
theorem weighted_gap_sum_range_identity (H : ℕ) :
    3 * (2 * ∑ d ∈ Finset.range H, d * (H - d)) + H = H ^ 3 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hstep :
        (∑ d ∈ Finset.range (H + 1), d * (H + 1 - d)) =
          (∑ d ∈ Finset.range H, d * (H - d)) + ∑ d ∈ Finset.range (H + 1), d := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hterm : (∑ d ∈ Finset.range H, d * (H + 1 - d)) =
          (∑ d ∈ Finset.range H, d * (H - d)) + ∑ d ∈ Finset.range H, d := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        have hsub : H + 1 - d = (H - d) + 1 := by
          have := Finset.mem_range.mp hd
          omega
        rw [hsub, Nat.mul_add, Nat.mul_one]
      rw [hterm]
      simp only [Nat.add_sub_cancel_left, Nat.mul_one]
      omega
    have htri : (∑ d ∈ Finset.range (H + 1), d) * 2 = (H + 1) * H := by
      simpa only [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (H + 1)
    change 3 * (2 * ∑ d ∈ Finset.range (H + 1), d * (H + 1 - d)) + (H + 1) = (H + 1) ^ 3
    rw [hstep]
    nlinarith [ih, htri]

/-- The exact elementary identity `2∑_{d=1}^{H-1} d(H-d) = (H³-H)/3`. -/
theorem twice_weighted_gap_sum (H : ℕ) (hH : 1 ≤ H) :
    2 * (∑ d ∈ Finset.Icc 1 (H - 1), d * (H - d)) = (H ^ 3 - H) / 3 := by
  have hIco : Finset.Ico 1 H = Finset.Icc 1 (H - 1) := by
    ext d
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hrange : (∑ d ∈ Finset.Icc 1 (H - 1), d * (H - d)) =
      ∑ d ∈ Finset.range H, d * (H - d) := by
    have h := Finset.sum_range_add_sum_Ico (fun d : ℕ => d * (H - d)) hH
    simpa only [Finset.range_one, Finset.sum_singleton, zero_mul, zero_add, hIco] using h
  have h := weighted_gap_sum_range_identity H
  rw [← hrange] at h
  have hsub : H ^ 3 - H = 3 * (2 * ∑ d ∈ Finset.Icc 1 (H - 1), d * (H - d)) := by
    omega
  rw [hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

/-- The total window energy with the exact cubic coefficient. -/
theorem sum_factorial_window_energy_le_exact (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    (∑ t ∈ slidingWindowEnds p H,
      collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p)) ≤
        (p - 1) * H + (H ^ 3 - H) / 3 := by
  have hinc := sum_windowIncreasingCollisions_weighted_le p H hp hH
  have hexact : (∑ t ∈ slidingWindowEnds p H,
      collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p)) =
      (p - 1) * H + 2 * ∑ t ∈ slidingWindowEnds p H,
        (increasingCollisionPairs (slidingWindowIndices p H t) (factorialResidueWord p)).card := by
    simp_rw [collisionEnergy_eq_card_add_twice]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_slidingWindowIndices_card]
  rw [hexact, ← twice_weighted_gap_sum H hH]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hinc) _

/-- The exact global energy inequality from intersected sliding windows and `c_d ≤ d`. -/
theorem factorialCollisionEnergy_window_bound_exact (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    H ^ 2 * factorialCollisionEnergy p ≤
      (p - 1 + H - 1) * ((p - 1) * H + (H ^ 3 - H) / 3) := by
  calc
    H ^ 2 * factorialCollisionEnergy p ≤
        (p - 1 + H - 1) * ∑ t ∈ slidingWindowEnds p H,
          collisionEnergy (slidingWindowIndices p H t) (factorialResidueWord p) :=
      slidingWindow_cauchy_energy p H (factorialResidueWord p)
    _ ≤ (p - 1 + H - 1) * ((p - 1) * H + (H ^ 3 - H) / 3) :=
      Nat.mul_le_mul_left _ (sum_factorial_window_energy_le_exact p H hp hH)


/- ## Stronger numerical consequence of the exact coefficient -/

/-- The exact window inequality yields an explicit global `O(p^{3/2})` energy bound. -/
theorem sqrt_pred_mul_factorialCollisionEnergy_lt (p : ℕ) (hp : p.Prime) :
    Nat.sqrt (p - 1) * factorialCollisionEnergy p < 2 * (p - 1) ^ 2 := by
  let q := p - 1
  let H := Nat.sqrt q
  let E := factorialCollisionEnergy p
  let B := (H ^ 3 - H) / 3
  have hq : 0 < q := by dsimp [q]; have := hp.two_le; omega
  have hH : 0 < H := (Nat.sqrt_pos).mpr hq
  have hHsq : H ^ 2 ≤ q := Nat.sqrt_le' q
  have hwindow : H ^ 2 * E ≤ (q + H - 1) * (q * H + B) :=
    factorialCollisionEnergy_window_bound_exact p H hp hH
  have hHbound : 2 * (H - 1) < H ^ 2 := by
    have aux (x : ℕ) (hx : 0 < x) : 2 * (x - 1) < x ^ 2 := by
      cases x with
      | zero => omega
      | succ k =>
        simp only [Nat.succ_sub_one]
        nlinarith [Nat.zero_le (k ^ 2)]
    exact aux H hH
  have hfirst : 2 * (q + H - 1) < 3 * q := by omega
  have hB : 3 * B ≤ H ^ 3 := by
    calc
      3 * B ≤ H ^ 3 - H := Nat.mul_div_le (H ^ 3 - H) 3
      _ ≤ H ^ 3 := Nat.sub_le _ _
  have hcubic : H ^ 3 ≤ q * H := by
    calc
      H ^ 3 = H ^ 2 * H := by ring
      _ ≤ q * H := Nat.mul_le_mul_right H hHsq
  have hsecond : 3 * (q * H + B) ≤ 4 * q * H := by
    calc
      3 * (q * H + B) = 3 * q * H + 3 * B := by ring
      _ ≤ 3 * q * H + H ^ 3 := Nat.add_le_add_left hB _
      _ ≤ 3 * q * H + q * H := Nat.add_le_add_left hcubic _
      _ = 4 * q * H := by ring
  have hpositive : 0 < 3 * (q * H + B) := by positivity
  have hcombined : 6 * (H ^ 2 * E) < 12 * q ^ 2 * H := by
    calc
      6 * (H ^ 2 * E) ≤ 6 * ((q + H - 1) * (q * H + B)) :=
        Nat.mul_le_mul_left 6 hwindow
      _ = (2 * (q + H - 1)) * (3 * (q * H + B)) := by ring
      _ < (3 * q) * (3 * (q * H + B)) :=
        Nat.mul_lt_mul_of_pos_right hfirst hpositive
      _ ≤ (3 * q) * (4 * q * H) := Nat.mul_le_mul_left (3 * q) hsecond
      _ = 12 * q ^ 2 * H := by ring
  have hHE : H * E < 2 * q ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 6)
    apply Nat.lt_of_mul_lt_mul_right (a := H)
    calc
      (6 * (H * E)) * H = 6 * (H ^ 2 * E) := by ring
      _ < 12 * q ^ 2 * H := hcombined
      _ = (6 * (2 * q ^ 2)) * H := by ring
  exact hHE

/-- An explicit global energy bound with no square root in the denominator. -/
theorem factorialCollisionEnergy_lt_sqrt_bound (p : ℕ) (hp : p.Prime) :
    factorialCollisionEnergy p < 2 * (p - 1) * (Nat.sqrt (p - 1) + 2) := by
  let q := p - 1
  let H := Nat.sqrt q
  let E := factorialCollisionEnergy p
  have hqbound : q ≤ H * (H + 2) := by
    calc
      q ≤ H * H + H + H := Nat.sqrt_le_add q
      _ = H * (H + 2) := by ring
  apply Nat.lt_of_mul_lt_mul_left (a := H)
  calc
    H * E < 2 * q ^ 2 := sqrt_pred_mul_factorialCollisionEnergy_lt p hp
    _ = (2 * q) * q := by ring
    _ ≤ (2 * q) * (H * (H + 2)) := Nat.mul_le_mul_left (2 * q) hqbound
    _ = H * (2 * q * (H + 2)) := by ring

/-- The exact cubic coefficient improves the square-root image bound. -/
theorem sqrt_pred_lt_twice_factorialResidues_card (p : ℕ) (hp : p.Prime) :
    Nat.sqrt (p - 1) < 2 * (factorialResidues p).card := by
  let q := p - 1
  let H := Nat.sqrt q
  let A := (factorialResidues p).card
  let E := factorialCollisionEnergy p
  have hA : 0 < A := factorialResidues_card_pos p hp
  have hHE : H * E < 2 * q ^ 2 := sqrt_pred_mul_factorialCollisionEnergy_lt p hp
  have hcs : q ^ 2 ≤ A * E := factorialResidues_card_mul_energy p
  have hcombine : q ^ 2 * H < q ^ 2 * (2 * A) := by
    calc
      q ^ 2 * H ≤ (A * E) * H := Nat.mul_le_mul_right H hcs
      _ = A * (H * E) := by ring
      _ < A * (2 * q ^ 2) := Nat.mul_lt_mul_of_pos_left hHE hA
      _ = q ^ 2 * (2 * A) := by ring
  exact Nat.lt_of_mul_lt_mul_left hcombine

/-- Concrete finite form: every prime satisfies `p ≤ 4 |A_p|²`. -/
theorem prime_le_four_image_sq (p : ℕ) (hp : p.Prime) :
    p ≤ 4 * (factorialResidues p).card ^ 2 := by
  have hfloor := Nat.succ_le_succ_sqrt' (p - 1)
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  rw [hp'] at hfloor
  have hle : Nat.sqrt (p - 1) + 1 ≤ 2 * (factorialResidues p).card := by
    have := sqrt_pred_lt_twice_factorialResidues_card p hp
    omega
  calc
    p ≤ (Nat.sqrt (p - 1) + 1) ^ 2 := hfloor
    _ ≤ (2 * (factorialResidues p).card) ^ 2 := Nat.pow_le_pow_left hle 2
    _ = 4 * (factorialResidues p).card ^ 2 := by ring

/-- Pointwise for every prime: `|A_p| ≥ √p / 2`. -/
theorem sqrt_prime_div_two_le_factorialResidues_card (p : ℕ) (hp : p.Prime) :
    Real.sqrt (p : ℝ) / 2 ≤ ((factorialResidues p).card : ℝ) := by
  have hnat := prime_le_four_image_sq p hp
  have hreal : (p : ℝ) ≤ 4 * ((factorialResidues p).card : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hsqrt : Real.sqrt (p : ℝ) ≤ 2 * ((factorialResidues p).card : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [hreal]
  linarith


/-- The global bound with the ordered collision set fully expanded. -/
theorem factorial_mod_ordered_collision_energy_bound (p H : ℕ) (hp : p.Prime) (hH : 1 ≤ H) :
    H ^ 2 * (((Finset.Ico 1 p).product (Finset.Ico 1 p)).filter
      fun ij => ij.1.factorial % p = ij.2.factorial % p).card ≤
        (p - 1 + H - 1) * ((p - 1) * H + (H ^ 3 - H) / 3) := by
  simpa only [factorialCollisionEnergy_eq_card] using
    factorialCollisionEnergy_window_bound_exact p H hp hH

/-- The pointwise lower bound with the factorial-residue image fully expanded. -/
theorem sqrt_prime_div_two_le_factorial_mod_image_card (p : ℕ) (hp : p.Prime) :
    Real.sqrt (p : ℝ) / 2 ≤
      (((Finset.Ico 1 p).image fun n => n.factorial % p).card : ℝ) := by
  exact sqrt_prime_div_two_le_factorialResidues_card p hp

end Erdos478
