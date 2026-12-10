import FormalConjecturesUtil

/-!
# Natural-number assembly of an essential-prime tail bound

This file separates the finite combinatorics from the determinant and gcd arithmetic.
All hypotheses are explicit. The resulting bound is polynomial and uses no logarithms.
-/

set_option autoImplicit false

namespace Erdos126Assembly

open Finset

variable {α ι : Type*}

/-- A maximum factor supplies a heavy coordinate in a finite product. -/
lemma exists_heavy_coordinate (I : Finset ι) (w : ι → ℕ) {M : ℕ}
    (hM : 2 ≤ M) (hlower : M ≤ ∏ i ∈ I, (w i) ^ 2) :
    ∃ i ∈ I, M ≤ (w i) ^ (2 * I.card) := by
  classical
  have hI : I.Nonempty := by
    by_contra hn
    have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he] at hlower
    omega
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image w hI
  refine ⟨i, hi, hlower.trans ?_⟩
  have hprod := I.prod_le_pow_card (fun j => (w j) ^ 2) ((w i) ^ 2)
    (fun j hj => Nat.pow_le_pow_left (hmax j hj) 2)
  simpa only [← pow_mul, Nat.mul_comm 2 I.card] using hprod

/-- A heavy fibre is small if a common lower value has a determinant-type tail. -/
lemma heavy_fiber_card_le (T : Finset α) (w : α → ℕ) {M K r : ℕ}
    (hM : 2 ≤ M) (_hK : 0 < K)
    (hheavy : ∀ x ∈ T, M ≤ (w x) ^ K)
    (htail : ∀ x ∈ T, (∀ y ∈ T, w x ≤ w y) → 1 < w x →
      2 ≤ T.card → (w x) ^ (T.card - 1) ≤ (2 * M) ^ (r - 1)) :
    T.card ≤ 2 * K * (r - 1) + 1 := by
  classical
  by_cases hsmall : T.card ≤ 1
  · omega
  have hcard : 2 ≤ T.card := by omega
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmin⟩ := T.exists_min_image w hT
  have hw : 1 < w x := by
    by_contra hn
    have hwle : w x ≤ 1 := by omega
    have hpow : (w x) ^ K ≤ 1 := by
      simpa using Nat.pow_le_pow_left hwle K
    have := hheavy x hx
    omega
  have hbase : 2 * M ≤ M ^ 2 := by nlinarith
  have hpow : M ^ (T.card - 1) ≤ M ^ (2 * K * (r - 1)) := by
    calc
      M ^ (T.card - 1) ≤ ((w x) ^ K) ^ (T.card - 1) :=
        Nat.pow_le_pow_left (hheavy x hx) _
      _ = ((w x) ^ (T.card - 1)) ^ K := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm K (T.card - 1)]
      _ ≤ ((2 * M) ^ (r - 1)) ^ K :=
        Nat.pow_le_pow_left (htail x hx hmin hw hcard) K
      _ ≤ ((M ^ 2) ^ (r - 1)) ^ K :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left hbase _) K
      _ = M ^ (2 * K * (r - 1)) := by
        simp only [← pow_mul]
        congr 1
        ring
  have hexp := (Nat.pow_le_pow_iff_right (by omega : 1 < M)).mp hpow
  omega

/-- Product lower bounds and common-prime tails give a finite polynomial bound. -/
theorem card_le_of_product_and_tail
    (X : Finset α) (I : Finset ι) (w : ι → α → ℕ) {M r : ℕ}
    (hM : 2 ≤ M)
    (hlower : ∀ x ∈ X, M ≤ ∏ i ∈ I, (w i x) ^ 2)
    (htail : ∀ i ∈ I, ∀ T : Finset α, T ⊆ X →
      ∀ x ∈ T, (∀ y ∈ T, w i x ≤ w i y) → 1 < w i x →
        2 ≤ T.card → (w i x) ^ (T.card - 1) ≤ (2 * M) ^ (r - 1)) :
    X.card ≤ I.card * (4 * I.card * (r - 1) + 1) := by
  classical
  by_cases hX : X.Nonempty
  · have hI : I.Nonempty := by
      obtain ⟨x, hx⟩ := hX
      obtain ⟨i, hi, _⟩ := exists_heavy_coordinate I (fun i => w i x) hM (hlower x hx)
      exact ⟨i, hi⟩
    let K := 2 * I.card
    have hK : 0 < K := by
      dsimp [K]
      have := hI.card_pos
      omega
    let T : ι → Finset α := fun i => X.filter (fun x => M ≤ (w i x) ^ K)
    have hcover : X ⊆ I.biUnion T := by
      intro x hx
      obtain ⟨i, hi, hheavy⟩ :=
        exists_heavy_coordinate I (fun i => w i x) hM (hlower x hx)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hx, hheavy⟩⟩
    have hbound : ∀ i ∈ I, (T i).card ≤ 2 * K * (r - 1) + 1 := by
      intro i hi
      apply heavy_fiber_card_le (T i) (w i) hM hK
      · intro x hx
        exact (Finset.mem_filter.mp hx).2
      · exact htail i hi (T i) (Finset.filter_subset _ _)
    calc
      X.card ≤ (I.biUnion T).card := Finset.card_le_card hcover
      _ ≤ ∑ i ∈ I, (T i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I, (2 * K * (r - 1) + 1) := Finset.sum_le_sum hbound
      _ = I.card * (4 * I.card * (r - 1) + 1) := by
        simp only [Finset.sum_const, smul_eq_mul]
        dsimp [K]
        ring
  · have he : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
    simp [he]

/-- A convenient explicit degree-five consequence for at most `r+2` anchor rows. -/
theorem card_le_six_mul_pow_five [DecidableEq α]
    (A B : Finset α) (I : Finset ι) (w : ι → α → ℕ) {M r : ℕ}
    (hBA : B ⊆ A) (hB : B.card ≤ r + 2) (hI : I.card ≤ B.card * r)
    (hM : 2 ≤ M)
    (hlower : ∀ x ∈ A \ B, M ≤ ∏ i ∈ I, (w i x) ^ 2)
    (htail : ∀ i ∈ I, ∀ T : Finset α, T ⊆ A \ B →
      ∀ x ∈ T, (∀ y ∈ T, w i x ≤ w i y) → 1 < w i x →
        2 ≤ T.card → (w i x) ^ (T.card - 1) ≤ (2 * M) ^ (r - 1)) :
    A.card ≤ 6 * (r + 2) ^ 5 := by
  classical
  have hcore := card_le_of_product_and_tail (A \ B) I w hM hlower htail
  have hsplit := Finset.card_sdiff_add_card_eq_card hBA
  have hi : I.card ≤ (r + 2) ^ 2 := by
    calc
      I.card ≤ B.card * r := hI
      _ ≤ (r + 2) * (r + 2) := Nat.mul_le_mul hB (by omega)
      _ = (r + 2) ^ 2 := by ring
  have hr : r - 1 ≤ r + 2 := by omega
  have hpoly : I.card * (4 * I.card * (r - 1) + 1) ≤
      (r + 2) ^ 2 * (4 * (r + 2) ^ 3 + 1) := by
    apply Nat.mul_le_mul hi
    have := Nat.mul_le_mul hi hr
    nlinarith
  have hpow1 : r + 2 ≤ (r + 2) ^ 5 := by
    have := Nat.pow_le_pow_right (by omega : 0 < r + 2) (by omega : 1 ≤ 5)
    simpa only [pow_one] using this
  have hpow2 : (r + 2) ^ 2 ≤ (r + 2) ^ 5 :=
    Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ 5)
  have hid : (r + 2) ^ 2 * (4 * (r + 2) ^ 3 + 1) + (r + 2) =
      4 * (r + 2) ^ 5 + (r + 2) ^ 2 + (r + 2) := by ring
  omega

#print axioms card_le_of_product_and_tail
#print axioms card_le_six_mul_pow_five

end Erdos126Assembly

