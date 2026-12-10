import Submission.Contracts

/-! Finite incidence estimates for the high extraction argument. -/
namespace E571.HE
open Finset

variable {α β : Type*}

/-- Discard columns of small degree without dividing in `ℕ`. -/
theorem thick_columns (T : Finset β) (t : β → ℕ) (P H K d u : ℕ)
    (hd : 0 < d) (hT : T.card ≤ H*u) (ht : ∀ y ∈ T, t y ≤ K*d)
    (he : u*d ≤ P * ∑ y ∈ T, t y) :
    ∃ S ⊆ T, u ≤ (P*(P*H+1)*K)*S.card ∧ ∀ y ∈ S, d ≤ (P*H+1)*t y := by
  classical
  let q := P*H+1
  let S := T.filter fun y ↦ d ≤ q*t y
  refine ⟨S, filter_subset .., ?_, fun y hy ↦ (mem_filter.mp hy).2⟩
  have hsum : (∑ y ∈ T, q*t y) ≤ T.card*d + S.card*(q*(K*d)) := calc
    _ ≤ ∑ y ∈ T, (d + if d ≤ q*t y then q*(K*d) else 0) := by
      apply sum_le_sum
      intro y hy
      split_ifs with h
      · exact le_add_left (Nat.mul_le_mul_left q (ht y hy))
      · omega
    _ = _ := by simp only [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, S]
  have key : P*H*(u*d) + u*d ≤ P*H*(u*d) + ((P*q*K)*S.card)*d := calc
    _ = q*(u*d) := by dsimp [q]; ring
    _ ≤ q*(P*∑ y ∈ T, t y) := Nat.mul_le_mul_left _ he
    _ = P*(∑ y ∈ T, q*t y) := by rw [← mul_sum]; ring
    _ ≤ P*(T.card*d + S.card*(q*(K*d))) := Nat.mul_le_mul_left _ hsum
    _ ≤ P*((H*u)*d + S.card*(q*(K*d))) := by gcongr
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left key) hd

/-- The incidence sum is unchanged by swapping the two labeled sides. -/
theorem flip_sum (r : α → β → Prop) [∀ x y, Decidable (r x y)] (X : Finset α) (Y : Finset β) :
    (∑ x ∈ X, (Y.filter (r x)).card) = ∑ y ∈ Y, (X.filter fun x ↦ r x y).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

/-- Select distinct common anchors one at a time. At each step double counting gives
an unused anchor retaining at least a fixed fraction of the current columns. -/
theorem common_anchors (r : α → β → Prop) [∀ x y, Decidable (r x y)]
    (X : Finset α) (S : Finset β) (h q K d : ℕ) (hd : 0 < d) (hS : S.Nonempty)
    (hX : X.card ≤ K*d) (hD : 2*q*h ≤ d)
    (hthick : ∀ y ∈ S, d ≤ q*(X.filter fun x ↦ r x y).card) :
    ∃ U ⊆ X, U.card = h ∧ ∃ Y ⊆ S, S.card ≤ (2*q*K)^h * Y.card ∧
      ∀ x ∈ U, ∀ y ∈ Y, r x y := by
  classical
  suffices aux : ∀ i ≤ h, ∃ U ⊆ X, U.card = i ∧ ∃ Y ⊆ S,
      S.card ≤ (2*q*K)^i * Y.card ∧ ∀ x ∈ U, ∀ y ∈ Y, r x y from aux h le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨∅, empty_subset _, card_empty, S, Subset.rfl, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨U, hUX, hU, Y, hYS, hsize, hrel⟩ := ih (by omega)
    let A := X \ U
    have hrem (y) (hy : y ∈ Y) : d ≤ 2*q*(A.filter fun x ↦ r x y).card := by
      have hsplit : (X.filter fun x ↦ r x y).card ≤ (A.filter fun x ↦ r x y).card + U.card := by
        have eq : (X.filter (fun x ↦ r x y)) \ U = A.filter fun x ↦ r x y := by
          ext x; simp [A, and_right_comm]
        rw [← eq]; exact card_le_card_sdiff_add_card
      have h₁ := (hthick y (hYS hy)).trans (Nat.mul_le_mul_left q hsplit)
      rw [Nat.mul_add] at h₁
      have h₂ : 2*q*U.card ≤ d := (Nat.mul_le_mul_left _ (hU.le.trans (by omega))).trans hD
      rw [mul_assoc 2 q] at h₂ ⊢
      omega
    have hYn : Y.Nonempty := by
      by_contra! he
      simp [he] at hsize
      exact hS.ne_empty hsize
    obtain ⟨y, hy⟩ := hYn
    have hAn : A.Nonempty := by
      by_contra! he
      have := hrem y hy
      simp [he, hd.ne'] at this
    obtain ⟨x, hx, hmax⟩ := A.exists_max_image (fun x ↦ (Y.filter (r x)).card) hAn
    let Y' := Y.filter (r x)
    have hcount : Y.card*d ≤ (2*q*K*Y'.card)*d := calc
      _ = ∑ _ ∈ Y, d := by simp
      _ ≤ ∑ y ∈ Y, 2*q*(A.filter fun x ↦ r x y).card := sum_le_sum hrem
      _ = 2*q*∑ x ∈ A, (Y.filter (r x)).card := by rw [← mul_sum, flip_sum r A Y]
      _ ≤ 2*q*(A.card*Y'.card) := Nat.mul_le_mul_left _ (by simpa using A.sum_le_card_nsmul _ _ hmax)
      _ ≤ 2*q*((K*d)*Y'.card) := by gcongr; exact (card_le_card sdiff_subset).trans hX
      _ = _ := by ring
    refine ⟨insert x U, insert_subset (mem_sdiff.mp hx).1 hUX, by simp [(mem_sdiff.mp hx).2, hU],
      Y', (filter_subset ..).trans hYS, ?_, ?_⟩
    · calc S.card ≤ (2*q*K)^i * Y.card := hsize
           _ ≤ (2*q*K)^i * (2*q*K*Y'.card) := Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_right hcount hd)
           _ = _ := by rw [pow_succ]; ac_rfl
    · intro z hz w hw
      rcases mem_insert.mp hz with rfl | hz
      · exact (mem_filter.mp hw).2
      · exact hrel z hz w (mem_filter.mp hw).1

/-- Positive edge surplus over `M` times the total labeled order survives peeling
vertices of degree less than `M`, even when the underlying sets overlap. -/
theorem prune (r : α → β → Prop) [∀ x y, Decidable (r x y)] (M : ℕ)
    (Y : Finset α) (Z : Finset β)
    (he : M*(Y.card + Z.card) < ∑ y ∈ Y, (Z.filter (r y)).card) :
    ∃ Y' ⊆ Y, ∃ Z' ⊆ Z, Y'.Nonempty ∧ Z'.Nonempty ∧
      (∀ y ∈ Y', M ≤ (Z'.filter (r y)).card) ∧
      (∀ z ∈ Z', M ≤ (Y'.filter fun y ↦ r y z).card) := by
  classical
  by_cases hY : ∀ y ∈ Y, M ≤ (Z.filter (r y)).card
  · by_cases hZ : ∀ z ∈ Z, M ≤ (Y.filter fun y ↦ r y z).card
    · refine ⟨Y, Subset.rfl, Z, Subset.rfl, ?_, ?_, hY, hZ⟩ <;>
        by_contra! hempty <;> simp [hempty] at he
    · push Not at hZ
      obtain ⟨z, hz, hdeg⟩ := hZ
      have hc := card_erase_add_one hz
      have hsum := Z.sum_erase_add (fun z ↦ (Y.filter fun y ↦ r y z).card) hz
      have he' : M*(Y.card + (Z.erase z).card) < ∑ y ∈ Y, ((Z.erase z).filter (r y)).card := by
        rw [flip_sum r] at he ⊢
        have eq : M*(Y.card+Z.card) = M*(Y.card+(Z.erase z).card)+M := by
          rw [← hc]; ring
        omega
      obtain ⟨Y', hY', Z', hZ', hmin⟩ := prune r M Y (Z.erase z) he'
      exact ⟨Y', hY', Z', hZ'.trans (erase_subset ..), hmin⟩
  · push Not at hY
    obtain ⟨y, hy, hdeg⟩ := hY
    have hc := card_erase_add_one hy
    have hsum := Y.sum_erase_add (fun y ↦ (Z.filter (r y)).card) hy
    have he' : M*((Y.erase y).card + Z.card) < ∑ y' ∈ Y.erase y, (Z.filter (r y')).card := by
      have eq : M*(Y.card+Z.card) = M*((Y.erase y).card+Z.card)+M := by
        rw [← hc]; ring
      omega
    obtain ⟨Y', hY', Z', hZ', hmin⟩ := prune r M (Y.erase y) Z he'
    exact ⟨Y', hY'.trans (erase_subset ..), Z', hZ', hmin⟩
termination_by Y.card + Z.card
decreasing_by all_goals omega

end E571.HE
