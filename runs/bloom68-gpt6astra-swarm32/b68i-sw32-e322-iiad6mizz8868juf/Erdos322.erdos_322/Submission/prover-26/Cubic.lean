import FormalConjecturesUtil

/-! Mahler's polynomial family, verified independently of the conjecture. -/

namespace Mahler

noncomputable def count (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

def coordinates (t u : ℕ) : Fin 3 → ℕ :=
  ![9 * u ^ 4, 9 * u * (9 * t ^ 3 - u ^ 3), 27 * t * (3 * t ^ 3 - u ^ 3)]

theorem coordinate_properties {t u : ℕ} (ht : 0 < t) (hu : 0 < u) (hut : u ≤ t) :
    (∀ i, 0 < coordinates t u i) ∧ ∑ i, (coordinates t u i) ^ 3 = (3 * t) ^ 12 := by
  have hp : u ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hut 3
  have ht3 : 0 < t ^ 3 := pow_pos ht 3
  have h9 : u ^ 3 < 9 * t ^ 3 := by omega
  have h3 : u ^ 3 < 3 * t ^ 3 := by omega
  constructor
  · intro i
    fin_cases i
    · change 0 < 9 * u ^ 4
      positivity
    · change 0 < 9 * u * (9 * t ^ 3 - u ^ 3)
      exact mul_pos (mul_pos (by decide) hu) (Nat.sub_pos_of_lt h9)
    · change 0 < 27 * t * (3 * t ^ 3 - u ^ 3)
      exact mul_pos (mul_pos (by decide) ht) (Nat.sub_pos_of_lt h3)
  · rw [Fin.sum_univ_three]
    change (9 * u ^ 4) ^ 3 + (9 * u * (9 * t ^ 3 - u ^ 3)) ^ 3 +
      (27 * t * (3 * t ^ 3 - u ^ 3)) ^ 3 = (3 * t) ^ 12
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub h9.le, Nat.cast_sub h3.le]
    ring

theorem coordinate_le {t u : ℕ} (ht : 0 < t) (hu : 0 < u) (hut : u ≤ t) (i : Fin 3) :
    coordinates t u i ≤ (3 * t) ^ 12 := by
  have h := (coordinate_properties ht hu hut).2
  calc
    coordinates t u i ≤ (coordinates t u i) ^ 3 := Nat.le_self_pow (by decide) _
    _ ≤ ∑ j, (coordinates t u j) ^ 3 := Finset.single_le_sum
      (f := fun j ↦ (coordinates t u j) ^ 3) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ = (3 * t) ^ 12 := h

def representation (t : ℕ) (ht : 0 < t) (i : Fin t) : Fin 3 → Fin ((3 * t) ^ 12 + 1) :=
  fun j ↦ ⟨coordinates t (i.val + 1) j,
    Nat.lt_add_one_of_le (coordinate_le ht (by omega) (by omega) j)⟩

theorem representation_injective (t : ℕ) (ht : 0 < t) :
    Function.Injective (representation t ht) := by
  intro i j hij
  have h := congrArg (fun f : Fin 3 → Fin ((3 * t) ^ 12 + 1) ↦ (f 0).val) hij
  change 9 * (i.val + 1) ^ 4 = 9 * (j.val + 1) ^ 4 at h
  have hh : (i.val + 1) ^ 4 = (j.val + 1) ^ 4 := by omega
  have hhh := Nat.pow_left_injective (by decide : 4 ≠ 0) hh
  exact Fin.ext (by omega)

theorem count_lower (t : ℕ) (ht : 0 < t) : t ≤ count 3 ((3 * t) ^ 12) := by
  unfold count
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin t)))
      (f := representation t ht)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        coordinate_properties ht (by omega) (by omega)⟩)
      (fun i _ j _ hij ↦ representation_injective t ht hij))

theorem spike {t : ℕ} (ht : 4 ≤ t) :
    (((3 * t) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < count 3 ((3 * t) ^ 12) := by
  have htr : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hroot : (((3 * t) ^ 12 : ℕ) : ℝ) ^ (1 / 24 : ℝ) < (t : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_lt (by positivity) (by positivity)).2
    nlinarith
  exact lt_of_lt_of_le hroot (by exact_mod_cast count_lower t (by omega))

theorem infinitely_many :
    {n : ℕ | (n : ℝ) ^ (1 / 24 : ℝ) < count 3 n}.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ ↦ (3 * (t + 4)) ^ 12)
  · intro i j hij
    have h := Nat.pow_left_injective (by decide : 12 ≠ 0) hij
    omega
  · intro t
    exact spike (by omega)

theorem cubic_conjecture : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < count 3 n}.Infinite :=
  ⟨1 / 24, by norm_num, infinitely_many⟩

end Mahler
