import Submission.SiftedHarmonicAnalysis
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities

/-!
# Moment Inequalities and the Croot-Sisask Almost-Periodicity Lemma

This file proves:
1. Even-power Jensen inequality for `Finset.expect`:
   `(𝔼 i ∈ s, f i) ^ (2 * m) ≤ 𝔼 i ∈ s, (f i) ^ (2 * m)`.
2. Integer-power `L^1 / L^{2m}` duality for `muSet A`:
   `(|A| / |G|) * (𝔼 x : G, muSet A x * F x) ^ (2 * m) ≤ 𝔼 x : G, (F x) ^ (2 * m)`.
3. Vanishing of singleton-fiber tuple expectations via the update involution
   `(b, z) ↦ (Function.update b j₀ z, b j₀)`.
4. Counting of non-singleton-fiber tuples `p : Fin (2 * m) → Fin ℓ` via the composition map
   `((Fin m → Fin ℓ) × (Fin (2 * m) → Fin m)) → (Fin (2 * m) → Fin ℓ)`, `(q, f) ↦ q ∘ f`,
   giving `#GoodTuples ≤ ℓ^m * m^(2*m)` without Stirling numbers or partition combinatorics.
5. The Croot-Sisask `2m`-th moment lemma on any finite abelian group `G`.
-/

namespace Erdos3

open Finset Function
open scoped BigOperators

/- ### 1. Even-Power Jensen Inequality and `muSet` Moment Duality -/

lemma expect_pow_le_of_even {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {n : ℕ} (hn : Even n) :
    (𝔼 i ∈ s, f i) ^ n ≤ 𝔼 i ∈ s, (f i) ^ n := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  let w : ι → ℝ := fun _ ↦ (s.card : ℝ)⁻¹
  have hw0 : ∀ i ∈ s, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ s, w i = 1 := by
    simp [w, hcard.ne']
  have hj := Real.pow_arith_mean_le_arith_mean_pow_of_even s w f hw0 hw1 hn
  have h_lhs : (∑ i ∈ s, w i * f i) = (∑ i ∈ s, f i) / (s.card : ℝ) := by
    simp [w, ← Finset.mul_sum, div_eq_inv_mul]
  have h_rhs : (∑ i ∈ s, w i * (f i) ^ n) = (∑ i ∈ s, (f i) ^ n) / (s.card : ℝ) := by
    simp [w, ← Finset.mul_sum, div_eq_inv_mul]
  rwa [h_lhs, h_rhs] at hj

lemma expect_pow_two_mul_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (m : ℕ) :
    (𝔼 i ∈ s, f i) ^ (2 * m) ≤ 𝔼 i ∈ s, (f i) ^ (2 * m) :=
  expect_pow_le_of_even hs f (even_two_mul m)

lemma dens_mul_expect_muSet_pow_le {G : Type*} [Fintype G] [DecidableEq G]
    (A : Finset G) (F : G → ℝ) (m : ℕ) :
    ((A.card : ℝ) / (Fintype.card G : ℝ)) * (𝔼 x : G, muSet A x * F x) ^ (2 * m) ≤
      𝔼 x : G, (F x) ^ (2 * m) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp
    exact expect_nonneg_of_forall fun x _ ↦ Even.pow_nonneg (even_two_mul m) (F x)
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨hA.choose⟩
    positivity
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [expect_muSet_mul]
  have hj := expect_pow_two_mul_le hA F m
  calc
    ((A.card : ℝ) / (Fintype.card G : ℝ)) * (𝔼 x ∈ A, F x) ^ (2 * m)
      ≤ ((A.card : ℝ) / (Fintype.card G : ℝ)) * (𝔼 x ∈ A, (F x) ^ (2 * m)) := by
        gcongr
    _ = (∑ x ∈ A, (F x) ^ (2 * m)) / (Fintype.card G : ℝ) := by
        rw [Finset.expect_eq_sum_div_card]
        field_simp [hG.ne', hA_pos.ne']
    _ ≤ (∑ x : G, (F x) ^ (2 * m)) / (Fintype.card G : ℝ) := by
        gcongr
        · exact fun x _ _ ↦ Even.pow_nonneg (even_two_mul m) (F x)
        · exact Finset.subset_univ A
    _ = 𝔼 x : G, (F x) ^ (2 * m) := (Fintype.expect_eq_sum_div_card _).symm

/- ### 2. Singleton-Fiber Vanishing via Update Involution -/

/-- If `v₀ : Fin n` is a singleton fiber of `p : Fin n → Fin ℓ` (meaning `p w ≠ p v₀` for all
`w ≠ v₀`) and `𝔼 z ∈ B, Y z = 0`, then the expectation over `b ∈ piFinset (fun _ ↦ B)` of
`∏ v : Fin n, Y (b (p v))` is zero. -/
lemma expect_piFinset_prod_eq_zero_of_unique_index {α : Type*} [DecidableEq α]
    (B : Finset α) (Y : α → ℝ) (hY : (𝔼 z ∈ B, Y z) = 0)
    {n ℓ : ℕ} (p : Fin n → Fin ℓ) (v₀ : Fin n) (hv₀ : ∀ w : Fin n, w ≠ v₀ → p w ≠ p v₀) :
    (𝔼 b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B), ∏ v : Fin n, Y (b (p v))) = 0 := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · cases n with
    | zero =>
      cases ℓ with
      | zero => exact Fin.elim0 v₀
      | succ ℓ => simp
    | succ n =>
      cases ℓ with
      | zero => exact Fin.elim0 (p v₀)
      | succ ℓ => simp
  let PB : Finset (Fin ℓ → α) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  let j₀ : Fin ℓ := p v₀
  have h_const : ∀ b : Fin ℓ → α,
      (∏ v : Fin n, Y (b (p v))) = 𝔼 _z ∈ B, ∏ v : Fin n, Y (b (p v)) :=
    fun b ↦ (Finset.expect_const hB _).symm
  rw [Finset.expect_congr rfl (fun b _ ↦ h_const b), ← Finset.expect_product']
  let Φ : (Fin ℓ → α) × α → (Fin ℓ → α) × α :=
    fun bz ↦ (Function.update bz.1 j₀ bz.2, bz.1 j₀)
  have hΦ_mem : ∀ bz ∈ PB ×ˢ B, Φ bz ∈ PB ×ˢ B := by
    intro ⟨b, z⟩ hbz
    simp only [PB, Finset.mem_product, Fintype.mem_piFinset] at hbz ⊢
    refine ⟨fun j ↦ ?_, hbz.1 j₀⟩
    dsimp [Φ]
    by_cases hj : j = j₀
    · subst hj
      simpa using hbz.2
    · simpa [Function.update_of_ne hj] using hbz.1 j
  have hΦ_inv : ∀ bz ∈ PB ×ˢ B, Φ (Φ bz) = bz := by
    intro ⟨b, z⟩ _
    ext j <;> simp [Φ]
  have h_bij := Finset.expect_nbij' Φ Φ hΦ_mem hΦ_mem hΦ_inv hΦ_inv
    (f := fun bz ↦ ∏ v : Fin n, Y ((Φ bz).1 (p v)))
    (g := fun bz ↦ ∏ v : Fin n, Y (bz.1 (p v)))
    (fun _ _ ↦ rfl)
  rw [← h_bij, Finset.expect_product]
  refine Finset.expect_eq_zero fun b _ ↦ ?_
  have h_split : ∀ z ∈ B,
      (∏ v : Fin n, Y ((Function.update b j₀ z) (p v))) =
        Y z * ∏ v ∈ Finset.univ.erase v₀, Y (b (p v)) := by
    intro z _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    congr 1
    · simp [j₀]
    · refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hne : w ≠ v₀ := (Finset.mem_erase.mp hw).1
      have hp_ne : p w ≠ j₀ := hv₀ w hne
      simp [Function.update_of_ne hp_ne]
  rw [Finset.expect_congr rfl h_split, ← Finset.expect_mul, hY, zero_mul]

/- ### 3. Counting Non-Singleton-Fiber Tuples via Composition -/

/-- A tuple `p : Fin n → Fin ℓ` has no singleton fibers if every index `v` shares its value with some
other index `w ≠ v`. -/
def NoSingletonFiber {n ℓ : ℕ} (p : Fin n → Fin ℓ) : Prop :=
  ∀ v : Fin n, ∃ w : Fin n, w ≠ v ∧ p w = p v

instance instDecidablePredNoSingletonFiber {n ℓ : ℕ} :
    DecidablePred (@NoSingletonFiber n ℓ) := by
  unfold NoSingletonFiber
  infer_instance

lemma card_image_le_of_noSingletonFiber {m ℓ : ℕ} {p : Fin (2 * m) → Fin ℓ}
    (hp : NoSingletonFiber p) :
    (Finset.univ.image p).card ≤ m := by
  have h_fiber : ∀ j ∈ Finset.univ.image p,
      2 ≤ (Finset.univ.filter (fun v : Fin (2 * m) ↦ p v = j)).card := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩
    rcases hp v with ⟨w, hw_ne, hpw⟩
    have hvw : ({v, w} : Finset (Fin (2 * m))) ⊆ Finset.univ.filter (fun u ↦ p u = p v) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hu with rfl | rfl
      · rfl
      · exact hpw
    have hcard2 : ({v, w} : Finset (Fin (2 * m))).card = 2 :=
      Finset.card_pair hw_ne.symm
    linarith [Finset.card_le_card hvw]
  have h_sum := Finset.card_eq_sum_card_image p Finset.univ
  have h_le : 2 * (Finset.univ.image p).card ≤ 2 * m := by
    calc
      2 * (Finset.univ.image p).card
        = ∑ _j ∈ Finset.univ.image p, 2 := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.univ.image p,
            (Finset.univ.filter (fun v : Fin (2 * m) ↦ p v = j)).card :=
          Finset.sum_le_sum h_fiber
      _ = (Finset.univ : Finset (Fin (2 * m))).card := h_sum.symm
      _ = 2 * m := by simp
  omega

/-- The number of tuples `p : Fin (2 * m) → Fin ℓ` with no singleton fibers is at most
`ℓ ^ m * m ^ (2 * m)`. -/
lemma card_filter_noSingletonFiber_le (m ℓ : ℕ) :
    (Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ)).card ≤ ℓ ^ m * m ^ (2 * m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · calc
      (Finset.univ.filter (@NoSingletonFiber (2 * 0) ℓ)).card
        ≤ (Finset.univ : Finset (Fin (2 * 0) → Fin ℓ)).card := Finset.card_filter_le _ _
      _ = ℓ ^ 0 * 0 ^ (2 * 0) := by simp
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h_empty : (Finset.univ : Finset (Fin (2 * m) → Fin 0)) = ∅ := by
      ext p
      exact Fin.elim0 (p ⟨0, by omega⟩)
    simp [h_empty]
  let compMap : (Fin m → Fin ℓ) × (Fin (2 * m) → Fin m) → (Fin (2 * m) → Fin ℓ) :=
    fun qf ↦ qf.1 ∘ qf.2
  have h_sub : Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ) ⊆
      Finset.univ.image compMap := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have himg : (Finset.univ.image p).card ≤ m := card_image_le_of_noSingletonFiber hp
    let e := (Finset.univ.image p).equivFin
    let defaultVal : Fin ℓ := ⟨0, hℓ⟩
    let q : Fin m → Fin ℓ := fun k ↦
      if hk : k.val < (Finset.univ.image p).card then
        (e.symm ⟨k.val, hk⟩).val
      else
        defaultVal
    let f : Fin (2 * m) → Fin m := fun v ↦
      let idx := e ⟨p v, Finset.mem_image_of_mem p (Finset.mem_univ v)⟩
      ⟨idx.val, lt_of_lt_of_le idx.isLt himg⟩
    rw [Finset.mem_image]
    refine ⟨(q, f), Finset.mem_univ _, ?_⟩
    funext v
    simp [compMap, q, f]
  calc
    (Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ)).card
      ≤ (Finset.univ.image compMap).card := Finset.card_le_card h_sub
    _ ≤ (Finset.univ : Finset ((Fin m → Fin ℓ) × (Fin (2 * m) → Fin m))).card :=
        Finset.card_image_le
    _ = ℓ ^ m * m ^ (2 * m) := by
        simp [Fintype.card_prod, Fintype.card_fin]

/- ### 4. The Croot-Sisask `2m`-th Moment Lemma for Bounded Centered Functions -/

/-- If `Y : α → ℝ` has `𝔼 z ∈ B, Y z = 0` and `∀ z ∈ B, |Y z| ≤ 1`, then for any `m, ℓ ≥ 1`,
the `2m`-th moment of the empirical average `𝔼 j : Fin ℓ, Y (b j)` over `b ∈ B^ℓ` is at most
`((m : ℝ) ^ 2 / ℓ) ^ m`. -/
theorem croot_sisask_moment_bound_bounded {α : Type*} [DecidableEq α]
    {B : Finset α} (hB : B.Nonempty) (Y : α → ℝ)
    (hY_mean : (𝔼 z ∈ B, Y z) = 0) (hY_bound : ∀ z ∈ B, |Y z| ≤ 1)
    {m ℓ : ℕ} (hℓ : 0 < ℓ) :
    (𝔼 b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B), (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m)) ≤
      ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
  let PB : Finset (Fin ℓ → α) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have h_exp_pow : ∀ b ∈ PB,
      (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m) =
        𝔼 p : Fin (2 * m) → Fin ℓ, ∏ v : Fin (2 * m), Y (b (p v)) := by
    intro b _
    simpa [Fintype.piFinset_univ] using
      Finset.expect_pow (s := Finset.univ) (f := fun j : Fin ℓ ↦ Y (b j)) (2 * m)
  rw [Finset.expect_congr rfl h_exp_pow, Finset.expect_comm]
  rw [Fintype.expect_eq_sum_div_card]
  have h_zero_outside : ∀ p : Fin (2 * m) → Fin ℓ, ¬ NoSingletonFiber p →
      (𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) = 0 := by
    intro p hp
    unfold NoSingletonFiber at hp
    push Not at hp
    rcases hp with ⟨v₀, hv₀⟩
    exact expect_piFinset_prod_eq_zero_of_unique_index B Y hY_mean p v₀ hv₀
  have h_le_one : ∀ p : Fin (2 * m) → Fin ℓ,
      (𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) ≤ 1 := by
    intro p
    have hPB_nonempty : PB.Nonempty := by
      rw [Fintype.piFinset_nonempty]
      intro _
      exact hB
    rw [← Finset.expect_const hPB_nonempty (1 : ℝ)]
    refine expect_le_expect_of_forall fun b hb ↦ ?_
    have hb_mem : ∀ j : Fin ℓ, b j ∈ B := Fintype.mem_piFinset.mp hb
    have h_abs : |∏ v : Fin (2 * m), Y (b (p v))| ≤ 1 := by
      rw [Finset.abs_prod]
      calc
        (∏ v : Fin (2 * m), |Y (b (p v))|)
          ≤ ∏ _v : Fin (2 * m), (1 : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun v _ ↦ ?_)
            exact hY_bound (b (p v)) (hb_mem (p v))
        _ = 1 := by simp
    exact le_trans (le_abs_self _) h_abs
  have h_sum_eq : (∑ p : Fin (2 * m) → Fin ℓ, 𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) =
      ∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
        𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : NoSingletonFiber p
    · simp [hp]
    · simp [hp, h_zero_outside p hp]
  rw [h_sum_eq]
  have h_sum_le : (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
      𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) ≤ (ℓ ^ m * m ^ (2 * m) : ℕ) := by
    calc
      (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
          𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v)))
        ≤ ∑ _p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ), (1 : ℝ) :=
          Finset.sum_le_sum (fun p _ ↦ h_le_one p)
      _ = ((Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ)).card : ℝ) := by simp
      _ ≤ ((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) := by
          exact_mod_cast card_filter_noSingletonFiber_le m ℓ
  have h_card : (Fintype.card (Fin (2 * m) → Fin ℓ) : ℝ) = (ℓ : ℝ) ^ (2 * m) := by
    simp [Fintype.card_fin]
  rw [h_card]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  calc
    (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
        𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) / (ℓ : ℝ) ^ (2 * m)
      ≤ ((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) / (ℓ : ℝ) ^ (2 * m) := by gcongr
    _ = ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
        push_cast
        rw [div_pow, ← pow_mul]
        have h_pow_ell : (ℓ : ℝ) ^ (2 * m) = (ℓ : ℝ) ^ m * (ℓ : ℝ) ^ m := by
          rw [two_mul, pow_add]
        rw [h_pow_ell]
        field_simp [hℓ_pos.ne']

/-- The `L^{2m}(G)` Croot-Sisask Lemma for `[0, 1]`-valued functions (such as `1_U`):
for any nonempty `B : Finset G`, `f : G → ℝ` with `0 ≤ f y ≤ 1`, and `m, ℓ ≥ 1`, the average over
`b ∈ B^ℓ` of `𝔼 x : G, (𝔼 j : Fin ℓ, f (x - b j) - nConv (muSet B) f x) ^ (2 * m)` is at most
`((m : ℝ) ^ 2 / ℓ) ^ m`, and in particular there exists `b ∈ B^ℓ` achieving this bound. -/
theorem croot_sisask_L2m_exists {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) (f : G → ℝ)
    (hf0 : ∀ y : G, 0 ≤ f y) (hf1 : ∀ y : G, f y ≤ 1)
    {m ℓ : ℕ} (hℓ : 0 < ℓ) :
    ∃ b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B),
      (𝔼 x : G, ((𝔼 j : Fin ℓ, f (x - b j)) - nConv (muSet B) f x) ^ (2 * m)) ≤
        ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by
  let PB : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have hPB : PB.Nonempty := by
    rw [Fintype.piFinset_nonempty]
    intro _
    exact hB
  suffices h_avg :
      (𝔼 b ∈ PB, 𝔼 x : G, ((𝔼 j : Fin ℓ, f (x - b j)) - nConv (muSet B) f x) ^ (2 * m)) ≤
        ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m by
    by_contra! h_all
    have h_gt : ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m <
        𝔼 b ∈ PB, 𝔼 x : G, ((𝔼 j : Fin ℓ, f (x - b j)) - nConv (muSet B) f x) ^ (2 * m) := by
      rw [Finset.expect_eq_sum_div_card]
      have hPB_pos : (0 : ℝ) < (PB.card : ℝ) := by exact_mod_cast hPB.card_pos
      rw [lt_div_iff₀ hPB_pos]
      calc
        ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (PB.card : ℝ)
          = ∑ _b ∈ PB, ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m := by simp [mul_comm]
        _ < ∑ b ∈ PB, 𝔼 x : G, ((𝔼 j : Fin ℓ, f (x - b j)) - nConv (muSet B) f x) ^ (2 * m) :=
            Finset.sum_lt_sum_of_nonempty hPB h_all
    exact not_lt_of_ge h_avg h_gt
  rw [Finset.expect_comm]
  have hG_nonempty : (Finset.univ : Finset G).Nonempty := ⟨hB.choose, Finset.mem_univ _⟩
  rw [← Finset.expect_const hG_nonempty (((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m)]
  refine expect_le_expect_of_forall fun x _ ↦ ?_
  let Y : G → ℝ := fun z ↦ f (x - z) - nConv (muSet B) f x
  have hY_mean : (𝔼 z ∈ B, Y z) = 0 := by
    simp only [Y, Finset.expect_sub_distrib, Finset.expect_const hB,
      expect_mem_sub_eq_nConv_muSet, sub_self]
  have hY_bound : ∀ z ∈ B, |Y z| ≤ 1 := by
    intro z _
    dsimp [Y]
    have hconv0 : 0 ≤ nConv (muSet B) f x := by
      rw [← expect_mem_sub_eq_nConv_muSet]
      exact expect_nonneg_of_forall fun b _ ↦ hf0 (x - b)
    have hconv1 : nConv (muSet B) f x ≤ 1 := by
      rw [← expect_mem_sub_eq_nConv_muSet, ← Finset.expect_const hB (1 : ℝ)]
      exact expect_le_expect_of_forall fun b _ ↦ hf1 (x - b)
    rw [abs_le]
    constructor <;> linarith [hf0 (x - z), hf1 (x - z)]
  have h_eq : ∀ b ∈ PB,
      ((𝔼 j : Fin ℓ, f (x - b j)) - nConv (muSet B) f x) ^ (2 * m) =
        (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m) := by
    intro b _
    have hFin_nonempty : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
    simp [Y, Finset.expect_sub_distrib, Finset.expect_const hFin_nonempty]
  rw [Finset.expect_congr rfl h_eq]
  exact croot_sisask_moment_bound_bounded hB Y hY_mean hY_bound hℓ

/- ### 5. Unbounded Translation-Invariant `L^{2m}(G)` Croot-Sisask Lemma via AM-GM -/

/-- By AM-GM on `Fin (2 * m)`, for `0 < m` and any `f : Fin (2 * m) → ℝ`,
`∏ v : Fin (2 * m), f v ≤ 𝔼 v : Fin (2 * m), (f v) ^ (2 * m)`. -/
lemma prod_le_expect_pow_two_mul {m : ℕ} (hm : 0 < m) (f : Fin (2 * m) → ℝ) :
    (∏ v : Fin (2 * m), f v) ≤ 𝔼 v : Fin (2 * m), (f v) ^ (2 * m) := by
  have hn_pos : (0 : ℝ) < (2 * m : ℕ) := by positivity
  let w : Fin (2 * m) → ℝ := fun _ ↦ ((2 * m : ℕ) : ℝ)⁻¹
  let z : Fin (2 * m) → ℝ := fun v ↦ (f v) ^ (2 * m)
  have hw0 : ∀ v ∈ (Finset.univ : Finset (Fin (2 * m))), 0 ≤ w v := fun _ _ ↦ by positivity
  have hw1 : ∑ v : Fin (2 * m), w v = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hn_pos.ne'
  have hz0 : ∀ v ∈ (Finset.univ : Finset (Fin (2 * m))), 0 ≤ z v :=
    fun v _ ↦ Even.pow_nonneg (even_two_mul m) (f v)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw0 hw1 hz0
  have h_factor : ∀ v : Fin (2 * m), (z v) ^ (w v) = |f v| := by
    intro v
    have hzv : z v = |f v| ^ ((2 * m : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact ((even_two_mul m).pow_abs (f v)).symm
    rw [hzv, ← Real.rpow_mul (abs_nonneg (f v)), mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  have h_prod : (∏ v : Fin (2 * m), (z v) ^ (w v)) = ∏ v : Fin (2 * m), |f v| :=
    Finset.prod_congr rfl (fun v _ ↦ h_factor v)
  have h_sum : (∑ v : Fin (2 * m), w v * z v) = 𝔼 v : Fin (2 * m), (f v) ^ (2 * m) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [w, z, ← Finset.mul_sum, div_eq_inv_mul]
  calc
    (∏ v : Fin (2 * m), f v)
      ≤ |∏ v : Fin (2 * m), f v| := le_abs_self _
    _ = ∏ v : Fin (2 * m), |f v| := Finset.abs_prod _ _
    _ = ∏ v : Fin (2 * m), (z v) ^ (w v) := h_prod.symm
    _ ≤ ∑ v : Fin (2 * m), w v * z v := hamgm
    _ = 𝔼 v : Fin (2 * m), (f v) ^ (2 * m) := h_sum

/-- Marginal expectation of a single coordinate `b j₀` over `b ∈ piFinset (fun _ ↦ B)`. -/
lemma expect_piFinset_eval {α : Type*} [DecidableEq α] (B : Finset α) (F : α → ℝ)
    {ℓ : ℕ} (j₀ : Fin ℓ) :
    (𝔼 b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B), F (b j₀)) = 𝔼 z ∈ B, F z := by
  obtain rfl | hB := B.eq_empty_or_nonempty
  · cases ℓ with
    | zero => exact Fin.elim0 j₀
    | succ ℓ => simp
  let PB : Finset (Fin ℓ → α) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have hPB : PB.Nonempty := (Fintype.piFinset_nonempty).mpr (fun _ ↦ hB)
  have h_const : ∀ b : Fin ℓ → α, F (b j₀) = 𝔼 _z ∈ B, F (b j₀) :=
    fun b ↦ (Finset.expect_const hB _).symm
  rw [Finset.expect_congr rfl (fun b _ ↦ h_const b), ← Finset.expect_product']
  let Φ : (Fin ℓ → α) × α → (Fin ℓ → α) × α :=
    fun bz ↦ (Function.update bz.1 j₀ bz.2, bz.1 j₀)
  have hΦ_mem : ∀ bz ∈ PB ×ˢ B, Φ bz ∈ PB ×ˢ B := by
    intro ⟨b, z⟩ hbz
    simp only [PB, Finset.mem_product, Fintype.mem_piFinset] at hbz ⊢
    refine ⟨fun j ↦ ?_, hbz.1 j₀⟩
    dsimp [Φ]
    by_cases hj : j = j₀
    · subst hj
      simpa using hbz.2
    · simpa [Function.update_of_ne hj] using hbz.1 j
  have hΦ_inv : ∀ bz ∈ PB ×ˢ B, Φ (Φ bz) = bz := by
    intro ⟨b, z⟩ _
    ext j <;> simp [Φ]
  have h_bij := Finset.expect_nbij' Φ Φ hΦ_mem hΦ_mem hΦ_inv hΦ_inv
    (f := fun bz ↦ F ((Φ bz).1 j₀))
    (g := fun bz ↦ F (bz.1 j₀))
    (fun _ _ ↦ rfl)
  rw [← h_bij, Finset.expect_product]
  have h_eval : ∀ b : Fin ℓ → α, (𝔼 z ∈ B, F ((Φ (b, z)).1 j₀)) = 𝔼 z ∈ B, F z := by
    intro b
    refine Finset.expect_congr rfl fun z _ ↦ ?_
    simp [Φ]
  rw [Finset.expect_congr rfl (fun b _ ↦ h_eval b), Finset.expect_const hPB]

/-- General `2m`-th moment Croot-Sisask inequality for arbitrary centered functions `Y : α → ℝ`
with `𝔼 z ∈ B, Y z = 0`:
`𝔼 b ∈ B^ℓ, (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m) ≤ ((m : ℝ) ^ 2 / ℓ) ^ m * (𝔼 z ∈ B, (Y z) ^ (2 * m))`. -/
theorem croot_sisask_moment_bound {α : Type*} [DecidableEq α]
    (B : Finset α) (Y : α → ℝ)
    (hY_mean : (𝔼 z ∈ B, Y z) = 0)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    (𝔼 b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B), (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m)) ≤
      ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 z ∈ B, (Y z) ^ (2 * m)) := by
  let PB : Finset (Fin ℓ → α) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  have h_exp_pow : ∀ b ∈ PB,
      (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m) =
        𝔼 p : Fin (2 * m) → Fin ℓ, ∏ v : Fin (2 * m), Y (b (p v)) := by
    intro b _
    simpa [Fintype.piFinset_univ] using
      Finset.expect_pow (s := Finset.univ) (f := fun j : Fin ℓ ↦ Y (b j)) (2 * m)
  rw [Finset.expect_congr rfl h_exp_pow, Finset.expect_comm]
  rw [Fintype.expect_eq_sum_div_card]
  have h_zero_outside : ∀ p : Fin (2 * m) → Fin ℓ, ¬ NoSingletonFiber p →
      (𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) = 0 := by
    intro p hp
    unfold NoSingletonFiber at hp
    push Not at hp
    rcases hp with ⟨v₀, hv₀⟩
    exact expect_piFinset_prod_eq_zero_of_unique_index B Y hY_mean p v₀ hv₀
  have h_le_mom : ∀ p : Fin (2 * m) → Fin ℓ,
      (𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) ≤ 𝔼 z ∈ B, (Y z) ^ (2 * m) := by
    intro p
    calc
      (𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v)))
        ≤ 𝔼 b ∈ PB, 𝔼 v : Fin (2 * m), (Y (b (p v))) ^ (2 * m) :=
          expect_le_expect_of_forall fun b _ ↦ prod_le_expect_pow_two_mul hm (fun v ↦ Y (b (p v)))
      _ = 𝔼 v : Fin (2 * m), 𝔼 b ∈ PB, (Y (b (p v))) ^ (2 * m) := Finset.expect_comm _ _ _
      _ = 𝔼 _v : Fin (2 * m), 𝔼 z ∈ B, (Y z) ^ (2 * m) := by
          refine Finset.expect_congr rfl fun v _ ↦ ?_
          exact expect_piFinset_eval B (fun z ↦ (Y z) ^ (2 * m)) (p v)
      _ = 𝔼 z ∈ B, (Y z) ^ (2 * m) := by
          have hFin_nonempty : (Finset.univ : Finset (Fin (2 * m))).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          exact Finset.expect_const hFin_nonempty _
  have h_sum_eq : (∑ p : Fin (2 * m) → Fin ℓ, 𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) =
      ∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
        𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : NoSingletonFiber p
    · simp [hp]
    · simp [hp, h_zero_outside p hp]
  rw [h_sum_eq]
  have hY2m_nonneg : 0 ≤ 𝔼 z ∈ B, (Y z) ^ (2 * m) :=
    expect_nonneg_of_forall fun z _ ↦ Even.pow_nonneg (even_two_mul m) (Y z)
  have h_sum_le : (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
      𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) ≤
        ((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) * (𝔼 z ∈ B, (Y z) ^ (2 * m)) := by
    calc
      (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
          𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v)))
        ≤ ∑ _p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ), (𝔼 z ∈ B, (Y z) ^ (2 * m)) :=
          Finset.sum_le_sum (fun p _ ↦ h_le_mom p)
      _ = ((Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ)).card : ℝ) *
            (𝔼 z ∈ B, (Y z) ^ (2 * m)) := by simp
      _ ≤ ((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) * (𝔼 z ∈ B, (Y z) ^ (2 * m)) := by
          gcongr
          exact_mod_cast card_filter_noSingletonFiber_le m ℓ
  have h_card : (Fintype.card (Fin (2 * m) → Fin ℓ) : ℝ) = (ℓ : ℝ) ^ (2 * m) := by
    simp [Fintype.card_fin]
  rw [h_card]
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  calc
    (∑ p ∈ Finset.univ.filter (@NoSingletonFiber (2 * m) ℓ),
        𝔼 b ∈ PB, ∏ v : Fin (2 * m), Y (b (p v))) / (ℓ : ℝ) ^ (2 * m)
      ≤ (((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) * (𝔼 z ∈ B, (Y z) ^ (2 * m))) / (ℓ : ℝ) ^ (2 * m) := by
        gcongr
    _ = (((ℓ ^ m * m ^ (2 * m) : ℕ) : ℝ) / (ℓ : ℝ) ^ (2 * m)) * (𝔼 z ∈ B, (Y z) ^ (2 * m)) :=
        mul_div_right_comm _ _ _
    _ = ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 z ∈ B, (Y z) ^ (2 * m)) := by
        congr 1
        push_cast
        rw [div_pow, ← pow_mul]
        have h_pow_ell : (ℓ : ℝ) ^ (2 * m) = (ℓ : ℝ) ^ m * (ℓ : ℝ) ^ m := by
          rw [two_mul, pow_add]
        rw [h_pow_ell]
        field_simp [hℓ_pos.ne']

/-- Elementary even-power bound `(a - b) ^ (2 * m) ≤ 2 ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m))`. -/
lemma sub_pow_two_mul_le (a b : ℝ) (m : ℕ) :
    (a - b) ^ (2 * m) ≤ (2 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m)) := by
  have ha0 : 0 ≤ a ^ (2 * m) := Even.pow_nonneg (even_two_mul m) a
  have hb0 : 0 ≤ b ^ (2 * m) := Even.pow_nonneg (even_two_mul m) b
  rcases le_total |a| |b| with hab | hba
  · have h_abs : |a - b| ≤ 2 * |b| := by
      calc
        |a - b| ≤ |a| + |b| := abs_sub a b
        _ ≤ |b| + |b| := by linarith
        _ = 2 * |b| := by ring
    calc
      (a - b) ^ (2 * m) = |a - b| ^ (2 * m) := ((even_two_mul m).pow_abs (a - b)).symm
      _ ≤ (2 * |b|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) h_abs (2 * m)
      _ = (2 : ℝ) ^ (2 * m) * |b| ^ (2 * m) := mul_pow 2 |b| (2 * m)
      _ = (2 : ℝ) ^ (2 * m) * b ^ (2 * m) := by rw [(even_two_mul m).pow_abs b]
      _ ≤ (2 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m)) := by
          gcongr
          linarith
  · have h_abs : |a - b| ≤ 2 * |a| := by
      calc
        |a - b| ≤ |a| + |b| := abs_sub a b
        _ ≤ |a| + |a| := by linarith
        _ = 2 * |a| := by ring
    calc
      (a - b) ^ (2 * m) = |a - b| ^ (2 * m) := ((even_two_mul m).pow_abs (a - b)).symm
      _ ≤ (2 * |a|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _) h_abs (2 * m)
      _ = (2 : ℝ) ^ (2 * m) * |a| ^ (2 * m) := mul_pow 2 |a| (2 * m)
      _ = (2 : ℝ) ^ (2 * m) * a ^ (2 * m) := by rw [(even_two_mul m).pow_abs a]
      _ ≤ (2 : ℝ) ^ (2 * m) * (a ^ (2 * m) + b ^ (2 * m)) := by
          gcongr
          linarith

/-- Translation-Invariant `L^{2m}(G)` Croot-Sisask Lemma for arbitrary functions `ψ : G → ℝ`:
for any nonempty `B : Finset G`, `ψ : G → ℝ`, and `m, ℓ ≥ 1`, the average over `b ∈ B^ℓ` of
`𝔼 x : G, (𝔼 j : Fin ℓ, ψ (x - b j) - nConv (muSet B) ψ x) ^ (2 * m)` is at most
`2 * ((2 * m : ℝ) ^ 2 / ℓ) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m))`. -/
theorem croot_sisask_L2m_general {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) (ψ : G → ℝ)
    {m ℓ : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ) :
    (𝔼 b ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ B),
      𝔼 x : G, ((𝔼 j : Fin ℓ, ψ (x - b j)) - nConv (muSet B) ψ x) ^ (2 * m)) ≤
        2 * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
  let PB : Finset (Fin ℓ → G) := Fintype.piFinset (fun _ : Fin ℓ ↦ B)
  rw [Finset.expect_comm]
  have h1 : ∀ x : G,
      (𝔼 b ∈ PB, ((𝔼 j : Fin ℓ, ψ (x - b j)) - nConv (muSet B) ψ x) ^ (2 * m)) ≤
        ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m *
          (𝔼 z ∈ B, (ψ (x - z) - nConv (muSet B) ψ x) ^ (2 * m)) := by
    intro x
    let Y : G → ℝ := fun z ↦ ψ (x - z) - nConv (muSet B) ψ x
    have hY_mean : (𝔼 z ∈ B, Y z) = 0 := by
      simp only [Y, Finset.expect_sub_distrib, Finset.expect_const hB,
        expect_mem_sub_eq_nConv_muSet, sub_self]
    have h_eq : ∀ b ∈ PB,
        ((𝔼 j : Fin ℓ, ψ (x - b j)) - nConv (muSet B) ψ x) ^ (2 * m) =
          (𝔼 j : Fin ℓ, Y (b j)) ^ (2 * m) := by
      intro b _
      have hFin_nonempty : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
      simp [Y, Finset.expect_sub_distrib, Finset.expect_const hFin_nonempty]
    rw [Finset.expect_congr rfl h_eq]
    exact croot_sisask_moment_bound B Y hY_mean hm hℓ
  have h2 : ∀ x : G,
      (𝔼 z ∈ B, (ψ (x - z) - nConv (muSet B) ψ x) ^ (2 * m)) ≤
        (2 : ℝ) ^ (2 * m) * (2 * 𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m)) := by
    intro x
    calc
      (𝔼 z ∈ B, (ψ (x - z) - nConv (muSet B) ψ x) ^ (2 * m))
        ≤ 𝔼 z ∈ B, (2 : ℝ) ^ (2 * m) * ((ψ (x - z)) ^ (2 * m) + (nConv (muSet B) ψ x) ^ (2 * m)) :=
          expect_le_expect_of_forall fun z _ ↦ sub_pow_two_mul_le _ _ m
      _ = (2 : ℝ) ^ (2 * m) *
            ((𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m)) + (nConv (muSet B) ψ x) ^ (2 * m)) := by
          rw [← Finset.mul_expect, Finset.expect_add_distrib, Finset.expect_const hB]
      _ ≤ (2 : ℝ) ^ (2 * m) *
            ((𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m)) + (𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m))) := by
          gcongr
          rw [← expect_mem_sub_eq_nConv_muSet]
          exact expect_pow_two_mul_le hB (fun z ↦ ψ (x - z)) m
      _ = (2 : ℝ) ^ (2 * m) * (2 * 𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m)) := by ring
  calc
    (𝔼 x : G, 𝔼 b ∈ PB, ((𝔼 j : Fin ℓ, ψ (x - b j)) - nConv (muSet B) ψ x) ^ (2 * m))
      ≤ 𝔼 x : G, ((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m *
          ((2 : ℝ) ^ (2 * m) * (2 * 𝔼 z ∈ B, (ψ (x - z)) ^ (2 * m))) := by
        refine expect_le_expect_of_forall fun x _ ↦ (h1 x).trans ?_
        gcongr
        exact h2 x
    _ = 2 * (((m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (2 : ℝ) ^ (2 * m)) *
          (𝔼 z ∈ B, 𝔼 x : G, (ψ (x - z)) ^ (2 * m)) := by
        simp only [← Finset.mul_expect]
        rw [Finset.expect_comm (s := Finset.univ) (t := B)]
        ring
    _ = 2 * ((2 * m : ℝ) ^ 2 / (ℓ : ℝ)) ^ m * (𝔼 x : G, (ψ x) ^ (2 * m)) := by
        have h_trans : ∀ z ∈ B, (𝔼 x : G, (ψ (x - z)) ^ (2 * m)) = 𝔼 x : G, (ψ x) ^ (2 * m) :=
          fun z _ ↦ expect_sub_right (fun x ↦ (ψ x) ^ (2 * m)) z
        rw [Finset.expect_congr rfl h_trans, Finset.expect_const hB]
        congr 2
        have h_four : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ 2) ^ m := pow_mul 2 2 m
        rw [h_four, ← mul_pow]
        congr 1
        ring

end Erdos3
