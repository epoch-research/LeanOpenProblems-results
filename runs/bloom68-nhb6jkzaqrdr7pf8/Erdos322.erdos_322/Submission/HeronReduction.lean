import Submission.RepresentationBounds

/-!
# Eisenstein Split and Heron Three-Square Fiber Reductions on `S₄(n)`

This file establishes the orthogonal Eisenstein decomposition
`2 * ((x₁^2 + x₂^2 + x₃^2)^2 + 3 * (x₀^2)^2) + ((2 * x₁^2 - x₂^2 - x₃^2)^2 + 3 * (x₂^2 - x₃^2)^2) = 6 * (x₀^4 + x₁^4 + x₂^4 + x₃^4)`
and deduces three further unconditional `O_ε(n^ε)` fiber reductions on `S₄(n)`:
1. `E₁(a) = (a₁^2 + a₂^2 + a₃^2)^2 + 3 * (a₀^2)^2` (`card_four_fourth_powers_le_mul_eisenstein_split_image`),
2. `(a₀, a₀^2 + a₁^2 + a₂^2 + a₃^2)` (`card_four_fourth_powers_le_mul_first_and_sum_sq_image`),
3. `f_Heron(a) = (a₁ + a₂ + a₃)(a₁ + a₂ - a₃)(a₁ - a₂ + a₃)(-a₁ + a₂ + a₃)`
   (`card_four_fourth_powers_le_mul_heron_three_image`).
-/

namespace Erdos322

/-- Orthogonal Eisenstein decomposition of `6 * (x₀^4 + x₁^4 + x₂^4 + x₃^4)` into two
positive-definite `ℤ[√-3]` norms in the squares `(x₀^2, x₁^2, x₂^2, x₃^2)`. -/
theorem eisenstein_three_one_fourth_power_identity (x0 x1 x2 x3 : ℤ) :
    let s4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let S123 := x1 ^ 2 + x2 ^ 2 + x3 ^ 2
    let T123 := x1 ^ 4 + x2 ^ 4 + x3 ^ 4
    let E1 := S123 ^ 2 + 3 * (x0 ^ 2) ^ 2
    let E2 := (2 * x1 ^ 2 - x2 ^ 2 - x3 ^ 2) ^ 2 + 3 * (x2 ^ 2 - x3 ^ 2) ^ 2
    (2 * E1 + E2 = 6 * s4) ∧
    (E2 = 6 * T123 - 2 * S123 ^ 2) ∧
    (E2 = 2 * ((x1 ^ 2 - x2 ^ 2) ^ 2 + (x1 ^ 2 - x3 ^ 2) ^ 2 + (x2 ^ 2 - x3 ^ 2) ^ 2)) := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Helper lemma: for fixed `(S123, a0_sq)` and fixed `(u, v) = (|2 a₁^2 - a₂^2 - a₃^2|, |a₂^2 - a₃^2|)`,
there are at most 4 tuples `a : Fin 4 → Fin (n + 1)`. -/
lemma card_eisenstein_uv_subfiber_le (n : ℕ) (q : (ℕ × ℕ) × (ℕ × ℕ))
    (F : Finset (Fin 4 → Fin (n + 1)))
    (hF : ∀ a ∈ F,
      (((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2, (a 0 : ℕ) ^ 2),
        (Int.natAbs (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
          Int.natAbs ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2))) = q) :
    F.card ≤ 4 := by
  let signMap : (Fin 4 → Fin (n + 1)) → ℤ × ℤ :=
    fun a ↦ (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2,
      (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  have h_inj : Set.InjOn signMap F := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hq₁ := hF a₁ ha₁
    have hq₂ := hF a₂ ha₂
    have h_eq := hq₁.trans hq₂.symm
    have hS : (a₁ 1 : ℕ) ^ 2 + (a₁ 2 : ℕ) ^ 2 + (a₁ 3 : ℕ) ^ 2 =
        (a₂ 1 : ℕ) ^ 2 + (a₂ 2 : ℕ) ^ 2 + (a₂ 3 : ℕ) ^ 2 :=
      (Prod.mk.inj (Prod.mk.inj h_eq).1).1
    have ha0_sq : (a₁ 0 : ℕ) ^ 2 = (a₂ 0 : ℕ) ^ 2 :=
      (Prod.mk.inj (Prod.mk.inj h_eq).1).2
    have hS_z : (a₁ 1 : ℤ) ^ 2 + (a₁ 2 : ℤ) ^ 2 + (a₁ 3 : ℤ) ^ 2 =
        (a₂ 1 : ℤ) ^ 2 + (a₂ 2 : ℤ) ^ 2 + (a₂ 3 : ℤ) ^ 2 := by
      exact_mod_cast hS
    have hd1 : 2 * (a₁ 1 : ℤ) ^ 2 - (a₁ 2 : ℤ) ^ 2 - (a₁ 3 : ℤ) ^ 2 =
        2 * (a₂ 1 : ℤ) ^ 2 - (a₂ 2 : ℤ) ^ 2 - (a₂ 3 : ℤ) ^ 2 :=
      (Prod.mk.inj heq).1
    have hd2 : (a₁ 2 : ℤ) ^ 2 - (a₁ 3 : ℤ) ^ 2 = (a₂ 2 : ℤ) ^ 2 - (a₂ 3 : ℤ) ^ 2 :=
      (Prod.mk.inj heq).2
    have ha1_sq : (a₁ 1 : ℕ) ^ 2 = (a₂ 1 : ℕ) ^ 2 := by
      have : (a₁ 1 : ℤ) ^ 2 = (a₂ 1 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha2_sq : (a₁ 2 : ℕ) ^ 2 = (a₂ 2 : ℕ) ^ 2 := by
      have : (a₁ 2 : ℤ) ^ 2 = (a₂ 2 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha3_sq : (a₁ 3 : ℕ) ^ 2 = (a₂ 3 : ℕ) ^ 2 := by
      have : (a₁ 3 : ℤ) ^ 2 = (a₂ 3 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    ext i
    fin_cases i
    · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq
    · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq
    · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq
    · exact Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq
  let s1 : Finset ℤ := {(q.2.1 : ℤ), -(q.2.1 : ℤ)}
  let s2 : Finset ℤ := {(q.2.2 : ℤ), -(q.2.2 : ℤ)}
  have h_img_sub : F.image signMap ⊆ s1 ×ˢ s2 := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
    have hqa := hF a ha
    have hu_eq : Int.natAbs (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) = q.2.1 :=
      (Prod.mk.inj (Prod.mk.inj hqa).2).1
    have hv_eq : Int.natAbs ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) = q.2.2 :=
      (Prod.mk.inj (Prod.mk.inj hqa).2).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [s1, Finset.mem_insert, Finset.mem_singleton]
      rw [← hu_eq]
      exact Int.natAbs_eq (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    · simp only [s2, Finset.mem_insert, Finset.mem_singleton]
      rw [← hv_eq]
      exact Int.natAbs_eq ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  have hs1 : s1.card ≤ 2 := Finset.card_le_two
  have hs2 : s2.card ≤ 2 := Finset.card_le_two
  calc F.card = (F.image signMap).card := (Finset.card_image_of_injOn h_inj).symm
    _ ≤ (s1 ×ˢ s2).card := Finset.card_le_card h_img_sub
    _ = s1.card * s2.card := Finset.card_product s1 s2
    _ ≤ 2 * 2 := Nat.mul_le_mul hs1 hs2
    _ = 4 := by ring

/-- Helper lemma: on any finite set `Fm` of solutions `a ∈ S₄(n)` with fixed Eisenstein norm
`E₁(a) = (a₁^2 + a₂^2 + a₃^2)^2 + 3 * (a₀^2)^2 = m`, the cardinality of `Fm` is bounded by
`64 * C₀^6 * 12^ε * n^ε`. -/
lemma card_eisenstein_split_fiber_le (ε C₀ : ℝ) (_hε : 0 < ε) (hC₀ : 0 < C₀)
    (hdiv : ∀ m n : ℕ, 1 ≤ m → m ≤ n → (m.divisors.card : ℝ) ≤ C₀ * (n : ℝ) ^ (ε / 6))
    (n m : ℕ) (_hn : 1 ≤ n)
    (Fm : Finset (Fin 4 → Fin (n + 1)))
    (hFm_S : ∀ a ∈ Fm, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
    (hFm_m : ∀ a ∈ Fm, ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 +
      3 * ((a 0 : ℕ) ^ 2) ^ 2 = m) :
    (Fm.card : ℝ) ≤ 64 * C₀ ^ 6 * (12 : ℝ) ^ ε * (n : ℝ) ^ ε := by
  rcases Fm.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀Fm⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  let S123 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2
  let a0_sq : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) ^ 2
  let u_fn : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ Int.natAbs (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let v_fn : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ Int.natAbs ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let E2_fn : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ u_fn a ^ 2 + 3 * v_fn a ^ 2
  have h_props : ∀ a ∈ Fm,
      2 * m + E2_fn a = 6 * n ∧ 1 ≤ m := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hFm_S a ha
    rw [Fin.sum_univ_four] at hsum
    have hm_a := hFm_m a ha
    have h0 := hpos 0
    have hu_sq : ((u_fn a : ℤ) ^ 2) = (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 :=
      Int.natAbs_sq (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    have hv_sq : ((v_fn a : ℤ) ^ 2) = ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 :=
      Int.natAbs_sq ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
    have h_id_z : (2 * (m : ℤ) + (E2_fn a : ℤ)) = 6 * (n : ℤ) := by
      have hm_z : (m : ℤ) = ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
          3 * ((a 0 : ℤ) ^ 2) ^ 2 := by exact_mod_cast hm_a.symm
      have hE2_z : (E2_fn a : ℤ) =
          (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
          3 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 := by
        dsimp [E2_fn]; rw [hu_sq, hv_sq]
      have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
        exact_mod_cast hsum.symm
      rw [hm_z, hE2_z, hn_z]
      exact (eisenstein_three_one_fourth_power_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)).1
    have hm_pos : 0 < m := by
      rw [← hm_a]
      positivity
    exact ⟨by exact_mod_cast h_id_z, hm_pos⟩
  obtain ⟨h_sum₀, hm_pos⟩ := h_props a₀ ha₀Fm
  let E2_val : ℕ := 6 * n - 2 * m
  have hm_le : m ≤ 3 * n := by omega
  let map1 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (S123 a, a0_sq a)
  let map2 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ (u_fn a, v_fn a)
  let map12 : (Fin 4 → Fin (n + 1)) → (ℕ × ℕ) × (ℕ × ℕ) := fun a ↦ (map1 a, map2 a)
  have h_img1 : ∀ p ∈ Fm.image map1, p.1 ^ 2 + 3 * p.2 ^ 2 = m := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact hFm_m a ha
  have h_card1 : (Fm.image map1).card ≤ 4 * ((2 * m).divisors.card) ^ 3 := by
    have h1 := card_binary_quad_le 3 m (by decide) hm_pos (Fm.image map1) h_img1
    have h2 : 1 ≤ ((2 * m).divisors.card) ^ 3 := one_le_pow₀ (one_le_card_divisors_two_mul hm_pos)
    omega
  have h_img2 : ∀ p ∈ Fm.image map2, p.1 ^ 2 + 3 * p.2 ^ 2 = E2_val := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have h_a := (h_props a ha).1
    dsimp [map2, E2_val]
    change E2_fn a = 6 * n - 2 * m
    omega
  have h_sub12 : Fm.image map12 ⊆ (Fm.image map1) ×ˢ (Fm.image map2) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
  have h_fiber12 : ∀ q ∈ Fm.image map12, (Fm.filter (fun a ↦ map12 a = q)).card ≤ 4 := by
    intro q _hq
    exact card_eisenstein_uv_subfiber_le n q _ (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_card2_rpow : ((Fm.image map2).card : ℝ) ≤
      4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rcases eq_or_ne E2_val 0 with hE2_zero | hE2_ne
    · have h_sub_zero : Fm.image map2 ⊆ {(0, 0)} := by
        intro p hp
        have hp_eq := h_img2 p hp
        rw [hE2_zero] at hp_eq
        have hp1 : p.1 = 0 := by nlinarith
        have hp2 : p.2 = 0 := by nlinarith
        simp only [Finset.mem_singleton]
        exact Prod.ext hp1 hp2
      have h_le_one : (Fm.image map2).card ≤ 1 :=
        (Finset.card_le_card h_sub_zero).trans (by simp)
      have h_cast : ((Fm.image map2).card : ℝ) ≤ 1 := by exact_mod_cast h_le_one
      have h_one_le : (1 : ℝ) ≤ 4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
        have h_div1 : (1 : ℝ) ≤ C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6) := by
          have h1 := hdiv 1 (12 * n) le_rfl (by omega)
          simpa using h1
        have h_pow : (1 : ℝ) ≤ (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by
          simpa using pow_le_pow_left₀ (by positivity) h_div1 3
        have h_rpow : (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
            (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
            mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ (ε / 6)) 3,
            ← Real.rpow_natCast ((n : ℝ) ^ (ε / 6)) 3,
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
          have hexp : ε / 6 * (3 : ℕ) = ε / 2 := by push_cast; ring
          rw [hexp]
        have h_eq : (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
            C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
          calc (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3
            _ = C₀ ^ 3 * (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by ring
            _ = C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by rw [h_rpow]; ring
        linarith [show (0 : ℝ) ≤ C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) by positivity]
      exact h_cast.trans h_one_le
    · have hE2_pos : 1 ≤ E2_val := Nat.one_le_iff_ne_zero.mpr hE2_ne
      have hE2_le : E2_val ≤ 6 * n := by dsimp [E2_val]; omega
      have h_card2 : (Fm.image map2).card ≤ 4 * ((2 * E2_val).divisors.card) ^ 3 := by
        have h1 := card_binary_quad_le 3 E2_val (by decide) hE2_pos (Fm.image map2) h_img2
        have h2 : 1 ≤ ((2 * E2_val).divisors.card) ^ 3 :=
          one_le_pow₀ (one_le_card_divisors_two_mul hE2_pos)
        omega
      have h_cast : ((Fm.image map2).card : ℝ) ≤ 4 * ((2 * E2_val).divisors.card : ℝ) ^ 3 := by
        exact_mod_cast h_card2
      have h_div2 : ((2 * E2_val).divisors.card : ℝ) ≤ C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6) :=
        hdiv (2 * E2_val) (12 * n) (by omega) (by omega)
      have h_pow2 : ((2 * E2_val).divisors.card : ℝ) ^ 3 ≤
          (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h_div2 3
      have h_rpow : (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
          (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
          mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ (ε / 6)) 3,
          ← Real.rpow_natCast ((n : ℝ) ^ (ε / 6)) 3,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        have hexp : ε / 6 * (3 : ℕ) = ε / 2 := by push_cast; ring
        rw [hexp]
      calc ((Fm.image map2).card : ℝ)
        _ ≤ 4 * (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by linarith
        _ = 4 * C₀ ^ 3 * (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by ring
        _ = 4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by rw [h_rpow]; ring
  have h_card1_rpow : ((Fm.image map1).card : ℝ) ≤
      4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    have h_cast : ((Fm.image map1).card : ℝ) ≤ 4 * ((2 * m).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_card1
    have h_div1 : ((2 * m).divisors.card : ℝ) ≤ C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6) :=
      hdiv (2 * m) (12 * n) (by omega) (by omega)
    have h_pow1 : ((2 * m).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_div1 3
    have h_rpow : (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
        (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((12 : ℝ) ^ (ε / 6)) 3,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 6)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 6 * (3 : ℕ) = ε / 2 := by push_cast; ring
      rw [hexp]
    calc ((Fm.image map1).card : ℝ)
      _ ≤ 4 * (C₀ * ((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by linarith
      _ = 4 * C₀ ^ 3 * (((12 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by ring
      _ = 4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by rw [h_rpow]; ring
  have h_Fm_nat : Fm.card ≤ 4 * ((Fm.image map1).card * (Fm.image map2).card) := by
    calc Fm.card
      _ = ∑ q ∈ Fm.image map12, (Fm.filter (fun a ↦ map12 a = q)).card :=
          Finset.card_eq_sum_card_image map12 Fm
      _ ≤ ∑ _q ∈ Fm.image map12, 4 := Finset.sum_le_sum h_fiber12
      _ = 4 * (Fm.image map12).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * ((Fm.image map1 ×ˢ Fm.image map2).card) :=
          Nat.mul_le_mul_left 4 (Finset.card_le_card h_sub12)
      _ = 4 * ((Fm.image map1).card * (Fm.image map2).card) := by rw [Finset.card_product]
  have h_Fm_cast : (Fm.card : ℝ) ≤
      4 * (((Fm.image map1).card : ℝ) * ((Fm.image map2).card : ℝ)) := by
    exact_mod_cast h_Fm_nat
  have h_prod : ((Fm.image map1).card : ℝ) * ((Fm.image map2).card : ℝ) ≤
      (4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
        (4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) :=
    mul_le_mul h_card1_rpow h_card2_rpow (Nat.cast_nonneg _) (by positivity)
  calc (Fm.card : ℝ)
    _ ≤ 4 * ((4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) *
        (4 * C₀ ^ 3 * (12 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2))) := by linarith
    _ = 64 * C₀ ^ 6 * ((12 : ℝ) ^ (ε / 2) * (12 : ℝ) ^ (ε / 2)) *
        ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
    _ = 64 * C₀ ^ 6 * (12 : ℝ) ^ ε * (n : ℝ) ^ ε := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), add_halves]

/-- Unconditional Eisenstein 3+1 split fiber bound on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for any `n ≥ 1` and any subset `S` of
solutions `(a₀, a₁, a₂, a₃)` to `a₀^4 + a₁^4 + a₂^4 + a₃^4 = n` with `aᵢ > 0`,
`(S.card : ℝ) ≤ C * n^ε * ((S.image f).card : ℝ)` where
`f a = (a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2) ^ 2 + 3 * (a 0 ^ 2) ^ 2`. -/
theorem card_four_fourth_powers_le_mul_eisenstein_split_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℕ :=
          fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 + 3 * ((a 0 : ℕ) ^ 2) ^ 2
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hε6 : 0 < ε / 6 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 6) hε6 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := 64 * C₀ ^ 6 * (12 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ m ∈ S.image f,
      (((S.filter (fun a ↦ f a = m)).card : ℝ) ≤ C * (n : ℝ) ^ ε) := by
    intro m _hm
    exact card_eisenstein_split_fiber_le ε C₀ hε hC₀ hdiv n m hn _
      (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ m ∈ S.image f, ((S.filter (fun a ↦ f a = m)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _m ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Unconditional fiber bound on `S₄(n)` for `(a₀, ∑ aᵢ^2)`:
Fixing one coordinate `a₀` and the sum of squares `∑ aᵢ^2` determines `(a₀, a₁, a₂, a₃) ∈ S₄(n)`
in `O_ε(n^ε)` ways. -/
theorem card_four_fourth_powers_le_mul_first_and_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
          fun a ↦ ((a 0 : ℕ), ∑ i, (a i : ℕ) ^ 2)
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  rcases card_four_fourth_powers_le_mul_eisenstein_split_image ε hε with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let fE : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 + 3 * ((a 0 : ℕ) ^ 2) ^ 2
  let g : ℕ × ℕ → ℕ := fun p ↦ (p.2 - p.1 ^ 2) ^ 2 + 3 * (p.1 ^ 2) ^ 2
  have h_img_sub : S.image fE ⊆ (S.image f).image g := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
    dsimp [g, f, fE]
    rw [Fin.sum_univ_four]
    have h_sub : (a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2 - (a 0 : ℕ) ^ 2 =
        (a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2 := by omega
    rw [h_sub]
  have h_card_img : (S.image fE).card ≤ (S.image f).card :=
    (Finset.card_le_card h_img_sub).trans Finset.card_image_le
  have h_cast : ((S.image fE).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card_img
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image fE).card : ℝ) := hbound n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_cast (by positivity)

/-- Unconditional Heron 3-variable fiber bound on `S₄(n)`:
For every `ε > 0`, there exists `C > 0` such that for any `n ≥ 1` and any subset `S` of
solutions `(a₀, a₁, a₂, a₃)` to `a₀^4 + a₁^4 + a₂^4 + a₃^4 = n` with `aᵢ > 0`,
`(S.card : ℝ) ≤ C * n^ε * ((S.image f).card : ℝ)` where
`f a = (a₁ + a₂ + a₃)(a₁ + a₂ - a₃)(a₁ - a₂ + a₃)(-a₁ + a₂ + a₃)`. -/
theorem card_four_fourth_powers_le_mul_heron_three_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      ∀ S : Finset (Fin 4 → Fin (n + 1)),
        (∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) →
        let f : (Fin 4 → Fin (n + 1)) → ℤ :=
          fun a ↦ ((a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
            ((a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
            ((a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)) *
            (-(a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
        (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hε2 : 0 < ε / 2 := by linarith
  rcases card_four_fourth_powers_le_mul_eisenstein_split_image (ε / 2) hε2 with ⟨C₁, hC₁, hE_bound⟩
  have hε6 : 0 < ε / 6 := by linarith
  rcases card_divisors_le_rpow_of_le (ε / 6) hε6 with ⟨C₀, hC₀, hdiv⟩
  let C : ℝ := C₁ * (4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2))
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let fE : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 + 3 * ((a 0 : ℕ) ^ 2) ^ 2
  let fH : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 + 2 * ((a 0 : ℕ) ^ 2) ^ 2
  let pairMap : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2, (a 0 : ℕ) ^ 2)
  have h_fH_props : ∀ a ∈ S,
      (fH a : ℤ) = 2 * (n : ℤ) + f a ∧ 1 ≤ fH a ∧ fH a ≤ 3 * n := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hS a ha
    rw [Fin.sum_univ_four] at hsum
    have h0 := hpos 0
    have h_id_z : (fH a : ℤ) = 2 * (n : ℤ) + f a := by
      have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
        exact_mod_cast hsum.symm
      dsimp [fH, f]
      rw [hn_z]
      exact heron_three_square_fourth_power_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
    have hfH_pos : 0 < fH a := by dsimp [fH]; positivity
    have hfH_le : fH a ≤ 3 * n := by
      have h_e12 := (eisenstein_three_one_fourth_power_identity
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)).1
      have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
        exact_mod_cast hsum.symm
      have hfH_z : (fH a : ℤ) ≤ 3 * (n : ℤ) := by
        dsimp [fH]
        rw [hn_z]
        nlinarith [sq_nonneg (2 * (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
          sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2), sq_nonneg ((a 0 : ℤ) ^ 2)]
      exact_mod_cast hfH_z
    exact ⟨h_id_z, hfH_pos, hfH_le⟩
  have h_pair_fiber : ∀ m ∈ S.image fH,
      (((S.image pairMap).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = m)).card : ℝ) ≤
        4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
    obtain ⟨_, hm_pos, hm_le⟩ := h_fH_props a ha
    let Pm := (S.image pairMap).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = fH a)
    have hPm : ∀ p ∈ Pm, p.1 ^ 2 + 2 * p.2 ^ 2 = fH a :=
      fun p hp ↦ (Finset.mem_filter.mp hp).2
    have h_card : Pm.card ≤ 4 * ((2 * fH a).divisors.card) ^ 3 := by
      have h1 := card_binary_quad_le 2 (fH a) (by decide) hm_pos Pm hPm
      have h2 : 1 ≤ ((2 * fH a).divisors.card) ^ 3 :=
        one_le_pow₀ (one_le_card_divisors_two_mul hm_pos)
      omega
    have h_cast : (Pm.card : ℝ) ≤ 4 * ((2 * fH a).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h_card
    have h_div : ((2 * fH a).divisors.card : ℝ) ≤ C₀ * ((6 * n : ℕ) : ℝ) ^ (ε / 6) :=
      hdiv (2 * fH a) (6 * n) (by omega) (by omega)
    have h_pow : ((2 * fH a).divisors.card : ℝ) ^ 3 ≤ (C₀ * ((6 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_div 3
    have h_rpow : (((6 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 =
        (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ (ε / 6)) 3,
        ← Real.rpow_natCast ((n : ℝ) ^ (ε / 6)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : ε / 6 * (3 : ℕ) = ε / 2 := by push_cast; ring
      rw [hexp]
    calc (Pm.card : ℝ)
      _ ≤ 4 * (C₀ * ((6 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by linarith
      _ = 4 * C₀ ^ 3 * (((6 * n : ℕ) : ℝ) ^ (ε / 6)) ^ 3 := by ring
      _ = 4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by rw [h_rpow]; ring
  let qH : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2
  have h_qH_img : (S.image pairMap).image qH = S.image fH := by
    rw [Finset.image_image]
    rfl
  have h_pair_card : ((S.image pairMap).card : ℝ) ≤
      4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * ((S.image fH).card : ℝ) := by
    have h_sum_eq : ((S.image pairMap).card : ℝ) =
        ∑ m ∈ S.image fH,
          (((S.image pairMap).filter (fun p ↦ qH p = m)).card : ℝ) := by
      rw [← h_qH_img]
      exact_mod_cast Finset.card_eq_sum_card_image qH (S.image pairMap)
    calc ((S.image pairMap).card : ℝ)
      _ = ∑ m ∈ S.image fH,
          (((S.image pairMap).filter (fun p ↦ p.1 ^ 2 + 2 * p.2 ^ 2 = m)).card : ℝ) := h_sum_eq
      _ ≤ ∑ _m ∈ S.image fH,
          (4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) :=
          Finset.sum_le_sum h_pair_fiber
      _ = 4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * ((S.image fH).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let qE : ℕ × ℕ → ℕ := fun p ↦ p.1 ^ 2 + 3 * p.2 ^ 2
  have h_fE_le : ((S.image fE).card : ℝ) ≤ ((S.image pairMap).card : ℝ) := by
    have h_eq : S.image fE = (S.image pairMap).image qE := by
      rw [Finset.image_image]; rfl
    rw [h_eq]
    exact_mod_cast Finset.card_image_le
  have h_fH_le_f : ((S.image fH).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    let shift : ℕ → ℤ := fun m ↦ (m : ℤ) - 2 * (n : ℤ)
    have h_sub : (S.image fH).image shift ⊆ S.image f := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := (h_fH_props a ha).1
      dsimp [shift]; linarith
    have h_inj : Function.Injective shift := by
      intro m₁ m₂ hm
      dsimp [shift] at hm
      omega
    have h_nat : (S.image fH).card ≤ (S.image f).card := by
      rw [← Finset.card_image_of_injective _ h_inj]
      exact Finset.card_le_card h_sub
    exact_mod_cast h_nat
  have h_S_le_E : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image fE).card : ℝ) :=
    hE_bound n hn S hS
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image fE).card : ℝ) := h_S_le_E
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image pairMap).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_fE_le (by positivity)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) *
        (4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * ((S.image fH).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h_pair_card (by positivity)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) *
        (4 * C₀ ^ 3 * (6 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ)) := by
        gcongr
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **Three-Square Pairwise-Difference Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the 3-variable sum of squared
differences of squares
$f(a) = ((a_1 : \mathbb{Z})^2 - (a_2 : \mathbb{Z})^2)^2 +
  ((a_1 : \mathbb{Z})^2 - (a_3 : \mathbb{Z})^2)^2 +
  ((a_2 : \mathbb{Z})^2 - (a_3 : \mathbb{Z})^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_diff_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
        ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := card_four_fourth_powers_le_mul_eisenstein_split_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let fE : (Fin 4 → Fin (n + 1)) → ℕ :=
    fun a ↦ ((a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2) ^ 2 + 3 * ((a 0 : ℕ) ^ 2) ^ 2
  have h_le : ((S.image fE).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    let g : ℕ → ℤ := fun m ↦ 3 * (n : ℤ) - (m : ℤ)
    have h_sub : (S.image fE).image g ⊆ S.image f := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      obtain ⟨_, hsum⟩ := hS a ha
      rw [Fin.sum_univ_four] at hsum
      have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
        exact_mod_cast hsum.symm
      have hid := eisenstein_three_one_fourth_power_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g, fE]
      linarith [hid.1, hid.2, hn_z]
    have h_inj : Function.Injective g := by
      intro m₁ m₂ hm
      dsimp [g] at hm
      omega
    have h_nat : (S.image fE).card ≤ (S.image f).card := by
      rw [← Finset.card_image_of_injective _ h_inj]
      exact Finset.card_le_card h_sub
    exact_mod_cast h_nat
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image fE).card : ℝ) := hbound n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
      mul_le_mul_of_nonneg_left h_le (by positivity)

/-- Uniform $O_\delta(M^\delta)$ bound on the number of integer solutions $(x, y) \in \mathbb{Z}^2$
to $x^2 + d y^2 = m$ for $d \in \{1, 2, 3\}$ and $0 \le m \le M$ (including $m = 0$). -/
theorem card_binary_quad_int_le_rpow_of_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ (d M m : ℕ) (_hd : d = 1 ∨ d = 2 ∨ d = 3)
      (_hM : 1 ≤ M) (_hm : m ≤ M)
      (T : Finset (ℤ × ℤ))
      (_hT : ∀ p ∈ T, p.1 ^ 2 + (d : ℤ) * p.2 ^ 2 = (m : ℤ)),
      (T.card : ℝ) ≤ K * (M : ℝ) ^ δ := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le (δ / 3) (by positivity)
  have hC₀_ge_one : (1 : ℝ) ≤ C₀ := by
    have h1 := hdiv 1 1 (le_refl 1) (le_refl 1)
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact h1
  let K : ℝ := 16 * C₀ ^ 3 * (2 : ℝ) ^ δ
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun d M m hd hM hm T hT ↦ ?_⟩
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl | rfl <;> omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have h_sub : T ⊆ {(0, 0)} := by
      intro p hp
      have hp_eq := hT p hp
      push_cast at hp_eq
      have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
      have hp1_sq : p.1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hp2_sq : p.2 ^ 2 ≤ 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have hp1 : p.1 = 0 := sq_eq_zero_iff.mp (le_antisymm hp1_sq (sq_nonneg p.1))
      have hp2 : p.2 = 0 := sq_eq_zero_iff.mp (le_antisymm hp2_sq (sq_nonneg p.2))
      rw [Finset.mem_singleton, Prod.ext_iff]
      exact ⟨hp1, hp2⟩
    have h_card_le_one : T.card ≤ 1 := by
      calc T.card ≤ ({(0, 0)} : Finset (ℤ × ℤ)).card := Finset.card_le_card h_sub
        _ = 1 := Finset.card_singleton (0, 0)
    have h_card_r : (T.card : ℝ) ≤ 1 := by exact_mod_cast h_card_le_one
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) (le_of_lt hδ)
    have hM_ge : (1 : ℝ) ≤ (M : ℝ) ^ δ :=
      Real.one_le_rpow (by exact_mod_cast hM) (le_of_lt hδ)
    have hC₀_pow : (1 : ℝ) ≤ C₀ ^ 3 := one_le_pow₀ hC₀_ge_one
    have hK_ge : (1 : ℝ) ≤ K * (M : ℝ) ^ δ := by
      dsimp [K]
      nlinarith [mul_le_mul hC₀_pow h2_ge (by positivity) (by positivity)]
    linarith
  · have h1 := card_binary_quad_int_le d m hd_pos hm_pos T hT
    have h_cast : (T.card : ℝ) ≤ 16 * ((2 * m).divisors.card : ℝ) ^ 3 := by
      exact_mod_cast h1
    have h_dm_pos : 1 ≤ 2 * m := by omega
    have h_dm_le : 2 * m ≤ 2 * M := by omega
    have h_div : ((2 * m).divisors.card : ℝ) ≤ C₀ * ((2 * M : ℕ) : ℝ) ^ (δ / 3) :=
      hdiv (2 * m) (2 * M) h_dm_pos h_dm_le
    have h_pow : ((2 * m).divisors.card : ℝ) ^ 3 ≤
        (C₀ * ((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h_div 3
    have h_rpow : (((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 = (2 : ℝ) ^ δ * (M : ℝ) ^ δ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (δ / 3)) 3,
        ← Real.rpow_natCast ((M : ℝ) ^ (δ / 3)) 3,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      have hexp : δ / 3 * (3 : ℕ) = δ := by push_cast; ring
      rw [hexp]
    calc (T.card : ℝ)
      _ ≤ 16 * (C₀ * ((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 := by linarith
      _ = 16 * C₀ ^ 3 * (((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 := by ring
      _ = K * (M : ℝ) ^ δ := by dsimp [K]; rw [h_rpow]; ring

/-- **General Orthogonal Two-Norm Fiber Theorem**:
Whenever an injective integer map $a \mapsto (U_0(a), U_1(a), U_2(a), U_3(a))$ on a finite set $S$
satisfies a weighted two-norm identity
$a_1 (U_0(a)^2 + d_1 U_1(a)^2) + a_2 (U_2(a)^2 + d_2 U_3(a)^2) = M$ with $d_1, d_2 \in \{1, 2, 3\}$
and $a_1, a_2, M \ge 1$, the cardinality of $S$ is bounded by $K M^\varepsilon$ times the image
cardinality of $Q_1(a) = U_0(a)^2 + d_1 U_1(a)^2$. -/
theorem card_le_mul_two_norm_image_of_injective (ε : ℝ) (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (d₁ d₂ a₁ a₂ M : ℕ)
      (_hd₁ : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3) (_hd₂ : d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3)
      (_ha₁ : 1 ≤ a₁) (_ha₂ : 1 ≤ a₂) (_hM : 1 ≤ M)
      (S : Finset α) (U₀ U₁ U₂ U₃ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set α))
      (_hsum : ∀ a ∈ S,
        (a₁ : ℤ) * (U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2) +
        (a₂ : ℤ) * (U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2) = (M : ℤ)),
      (S.card : ℝ) ≤ K * (M : ℝ) ^ ε *
        ((S.image (fun a ↦ U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2)).card : ℝ) := by
  obtain ⟨K₁, hK₁, hbound⟩ := card_binary_quad_int_le_rpow_of_le (ε / 2) (by positivity)
  let K : ℝ := K₁ * K₁
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {α} _ d₁ d₂ a₁ a₂ M hd₁ hd₂ ha₁ ha₂ hM S U₀ U₁ U₂ U₃ hinj hsum ↦ ?_⟩
  let Q₁ : α → ℤ := fun a ↦ U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2
  let Q₂ : α → ℤ := fun a ↦ U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2
  have hd₁_pos : (0 : ℤ) ≤ (d₁ : ℤ) := by positivity
  have hd₂_pos : (0 : ℤ) ≤ (d₂ : ℤ) := by positivity
  have ha₁_z : (1 : ℤ) ≤ (a₁ : ℤ) := by exact_mod_cast ha₁
  have ha₂_z : (1 : ℤ) ≤ (a₂ : ℤ) := by exact_mod_cast ha₂
  have h_fiber : ∀ z ∈ S.image Q₁,
      ((S.filter (fun a ↦ Q₁ a = z)).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ Q₁ a = Q₁ a₀)
    have hQ₁_nonneg : 0 ≤ Q₁ a₀ := by
      dsimp [Q₁]; nlinarith [sq_nonneg (U₀ a₀), sq_nonneg (U₁ a₀)]
    have hQ₂_nonneg : 0 ≤ Q₂ a₀ := by
      dsimp [Q₂]; nlinarith [sq_nonneg (U₂ a₀), sq_nonneg (U₃ a₀)]
    have hsum₀ : (a₁ : ℤ) * Q₁ a₀ + (a₂ : ℤ) * Q₂ a₀ = (M : ℤ) := hsum a₀ ha₀S
    have hQ₁_le : Q₁ a₀ ≤ (M : ℤ) := by nlinarith
    have hQ₂_le : Q₂ a₀ ≤ (M : ℤ) := by nlinarith
    let m₁ : ℕ := (Q₁ a₀).toNat
    let m₂ : ℕ := (Q₂ a₀).toNat
    have hm₁_eq : (m₁ : ℤ) = Q₁ a₀ := Int.toNat_of_nonneg hQ₁_nonneg
    have hm₂_eq : (m₂ : ℤ) = Q₂ a₀ := Int.toNat_of_nonneg hQ₂_nonneg
    have hm₁_le : m₁ ≤ M := by omega
    have hm₂_le : m₂ ≤ M := by omega
    let p₁ : α → ℤ × ℤ := fun a ↦ (U₀ a, U₁ a)
    let p₂ : α → ℤ × ℤ := fun a ↦ (U₂ a, U₃ a)
    let T₁ := Fz.image p₁
    let T₂ := Fz.image p₂
    have hT₁ : ∀ p ∈ T₁, p.1 ^ 2 + (d₁ : ℤ) * p.2 ^ 2 = (m₁ : ℤ) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have ha_eq := (Finset.mem_filter.mp ha).2
      rw [hm₁_eq, ← ha_eq]
    have hT₂ : ∀ p ∈ T₂, p.1 ^ 2 + (d₂ : ℤ) * p.2 ^ 2 = (m₂ : ℤ) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      obtain ⟨haS, ha_eq⟩ := Finset.mem_filter.mp ha
      have hsuma : (a₁ : ℤ) * Q₁ a + (a₂ : ℤ) * Q₂ a = (M : ℤ) := hsum a haS
      have hQ₂_eq : Q₂ a = Q₂ a₀ := by
        have h1_eq : (a₁ : ℤ) * Q₁ a = (a₁ : ℤ) * Q₁ a₀ := by rw [ha_eq]
        have h_mul : (a₂ : ℤ) * Q₂ a = (a₂ : ℤ) * Q₂ a₀ := by linarith
        exact mul_left_cancel₀ (by omega) h_mul
      rw [hm₂_eq, ← hQ₂_eq]
    have h_sub_prod : Fz.image (fun a ↦ (p₁ a, p₂ a)) ⊆ T₁ ×ˢ T₂ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
    have h_inj_pair : Set.InjOn (fun a ↦ (p₁ a, p₂ a)) (Fz : Set α) := by
      intro a ha b hb hab
      have haS : a ∈ (S : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mp ha).1
      have hbS : b ∈ (S : Set α) := Finset.mem_coe.mpr (Finset.mem_filter.mp hb).1
      rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
      rcases Prod.ext_iff.mp h1 with ⟨h1a, h1b⟩
      rcases Prod.ext_iff.mp h2 with ⟨h2a, h2b⟩
      exact hinj haS hbS (Prod.ext h1a (Prod.ext h1b (Prod.ext h2a h2b)))
    have h_card_prod : Fz.card ≤ T₁.card * T₂.card := by
      rw [← Finset.card_image_of_injOn h_inj_pair, ← Finset.card_product]
      exact Finset.card_le_card h_sub_prod
    have h_card_r : (Fz.card : ℝ) ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := by
      exact_mod_cast h_card_prod
    have hB₁ := hbound d₁ M m₁ hd₁ hM hm₁_le T₁ hT₁
    have hB₂ := hbound d₂ M m₂ hd₂ hM hm₂_le T₂ hT₂
    have hM_rpow : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_add (by positivity), add_halves]
    calc (Fz.card : ℝ)
      _ ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := h_card_r
      _ ≤ (K₁ * (M : ℝ) ^ (ε / 2)) * (K₁ * (M : ℝ) ^ (ε / 2)) :=
          mul_le_mul hB₁ hB₂ (Nat.cast_nonneg _) (by positivity)
      _ = K * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) := by dsimp [K]; ring
      _ = K * (M : ℝ) ^ ε := by rw [hM_rpow]
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image Q₁, ((S.filter (fun a ↦ Q₁ a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image Q₁ S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image Q₁, ((S.filter (fun a ↦ Q₁ a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image Q₁, (K * (M : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = K * (M : ℝ) ^ ε * ((S.image Q₁).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Mixed Difference-Product Four-Square Identity**:
$(x_0^2 - x_1^2)^2 + (x_0 x_1 + x_2 x_3)^2 + (x_2^2 - x_3^2)^2 + (x_0 x_1 - x_2 x_3)^2
= x_0^4 + x_1^4 + x_2^4 + x_3^4$. -/
theorem mixed_diff_prod_four_squares_identity (x₀ x₁ x₂ x₃ : ℤ) :
    (x₀ ^ 2 - x₁ ^ 2) ^ 2 + (x₀ * x₁ + x₂ * x₃) ^ 2 +
    (x₂ ^ 2 - x₃ ^ 2) ^ 2 + (x₀ * x₁ - x₂ * x₃) ^ 2 =
      x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4 := by
  ring

/-- **Hadamard $\mathbb{Z}[\sqrt{-2}]$ Two-Norm Sum Identity**:
$(x_0^2 - x_1^2 + x_2^2 - x_3^2)^2 + 2(x_0 x_1 + x_2 x_3)^2 +
 (x_0^2 - x_1^2 - x_2^2 + x_3^2)^2 + 2(x_0 x_1 - x_2 x_3)^2
= 2(x_0^4 + x_1^4 + x_2^4 + x_3^4)$. -/
theorem hadamard_zsqrt2_sum_identity (x₀ x₁ x₂ x₃ : ℤ) :
    (x₀ ^ 2 - x₁ ^ 2 + x₂ ^ 2 - x₃ ^ 2) ^ 2 + 2 * (x₀ * x₁ + x₂ * x₃) ^ 2 +
    (x₀ ^ 2 - x₁ ^ 2 - x₂ ^ 2 + x₃ ^ 2) ^ 2 + 2 * (x₀ * x₁ - x₂ * x₃) ^ 2 =
      2 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) := by
  ring

/-- The mixed difference-product map
$a \mapsto (a_0^2 - a_1^2, a_0 a_1 + a_2 a_3, a_2^2 - a_3^2, a_0 a_1 - a_2 a_3)$ is injective on
$\text{Fin } 4 \to \text{Fin } (n + 1)$. -/
lemma mixed_diff_prod_injective (n : ℕ) :
    Function.Injective (fun a : Fin 4 → Fin (n + 1) ↦
      ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2,
       (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ),
       (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2,
       (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  rcases hab with ⟨hW0, hW2, hW1, hW3⟩
  have hp01 : (a 0 : ℤ) * (a 1 : ℤ) = (b 0 : ℤ) * (b 1 : ℤ) := by linarith
  have hp23 : (a 2 : ℤ) * (a 3 : ℤ) = (b 2 : ℤ) * (b 3 : ℤ) := by linarith
  have hsum01_sq : ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) ^ 2 =
      ((b 0 : ℤ) ^ 2 + (b 1 : ℤ) ^ 2) ^ 2 := by
    calc ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) ^ 2
      _ = ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 + 4 * ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 := by ring
      _ = ((b 0 : ℤ) ^ 2 - (b 1 : ℤ) ^ 2) ^ 2 + 4 * ((b 0 : ℤ) * (b 1 : ℤ)) ^ 2 := by
          rw [hW0, hp01]
      _ = ((b 0 : ℤ) ^ 2 + (b 1 : ℤ) ^ 2) ^ 2 := by ring
  have hsum23_sq : ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 =
      ((b 2 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2) ^ 2 := by
    calc ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      _ = ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 + 4 * ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2 := by ring
      _ = ((b 2 : ℤ) ^ 2 - (b 3 : ℤ) ^ 2) ^ 2 + 4 * ((b 2 : ℤ) * (b 3 : ℤ)) ^ 2 := by
          rw [hW1, hp23]
      _ = ((b 2 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2) ^ 2 := by ring
  have hsum01 : (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 + (b 1 : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (a 0 : ℤ), sq_nonneg (a 1 : ℤ), sq_nonneg (b 0 : ℤ), sq_nonneg (b 1 : ℤ)]
  have hsum23 : (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (a 2 : ℤ), sq_nonneg (a 3 : ℤ), sq_nonneg (b 2 : ℤ), sq_nonneg (b 3 : ℤ)]
  have ha0_sq : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
  have ha1_sq : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
  have ha2_sq : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
  have ha3_sq : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
  have h0_nat : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast ha0_sq
  have h1_nat : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast ha1_sq
  have h2_nat : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast ha2_sq
  have h3_nat : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by exact_mod_cast ha3_sq
  funext i
  fin_cases i
  · exact Fin.ext (Nat.pow_left_injective (by decide) h0_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide) h1_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide) h2_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide) h3_nat)

/-- **Mixed Gaussian-Norm Sum Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^2 - (a_1 : \mathbb{Z})^2)^2 +
  ((a_0 : \mathbb{Z})(a_1 : \mathbb{Z}) + (a_2 : \mathbb{Z})(a_3 : \mathbb{Z}))^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_gaussian_plus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) :=
    (mixed_diff_prod_injective n).injOn
  have hsum : ∀ a ∈ S,
      (1 : ℤ) * (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) +
      (1 : ℤ) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) = (n : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 1 1 1 1 n (Or.inl rfl) (Or.inl rfl) (le_refl 1) (le_refl 1) hn
    S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]; ring
  rw [hf_eq] at hbound
  exact hbound

/-- **Mixed Gaussian-Norm Difference Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_2 : \mathbb{Z})^2 - (a_3 : \mathbb{Z})^2)^2 +
  ((a_0 : \mathbb{Z})(a_1 : \mathbb{Z}) - (a_2 : \mathbb{Z})(a_3 : \mathbb{Z}))^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_gaussian_minus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    exact ⟨h3, h4, h1, h2⟩
  have hsum : ∀ a ∈ S,
      (1 : ℤ) * (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) +
      (1 : ℤ) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) = (n : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 1 1 1 1 n (Or.inl rfl) (Or.inl rfl) (le_refl 1) (le_refl 1) hn
    S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]; ring
  rw [hf_eq] at hbound
  exact hbound

/-- **Hadamard $\mathbb{Z}[\sqrt{-2}]$ Sum-Norm Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^2 - (a_1 : \mathbb{Z})^2 + (a_2 : \mathbb{Z})^2 - (a_3 : \mathbb{Z})^2)^2 +
  2((a_0 : \mathbb{Z})(a_1 : \mathbb{Z}) + (a_2 : \mathbb{Z})(a_3 : \mathbb{Z}))^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_hadamard_zsqrt2_plus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (2 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h1 h2 h3 h4
    exact ⟨by linarith, h2, by linarith, h4⟩
  have hsum : ∀ a ∈ S,
      (1 : ℤ) * (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) +
      (1 : ℤ) * (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) = ((2 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 2 2 1 1 (2 * n) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (le_refl 1) (le_refl 1) (by omega) S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]
  rw [hf_eq] at hbound
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((2 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h2n_rpow]; ring

/-- **Hadamard $\mathbb{Z}[\sqrt{-2}]$ Difference-Norm Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^2 - (a_1 : \mathbb{Z})^2 - (a_2 : \mathbb{Z})^2 + (a_3 : \mathbb{Z})^2)^2 +
  2((a_0 : \mathbb{Z})(a_1 : \mathbb{Z}) - (a_2 : \mathbb{Z})(a_3 : \mathbb{Z}))^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_hadamard_zsqrt2_minus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
        2 * ((a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (2 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h1 h2 h3 h4
    exact ⟨by linarith, h4, by linarith, h2⟩
  have hsum : ∀ a ∈ S,
      (1 : ℤ) * (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) +
      (1 : ℤ) * (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) = ((2 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 2 2 1 1 (2 * n) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (le_refl 1) (le_refl 1) (by omega) S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]
  rw [hf_eq] at hbound
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((2 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h2n_rpow]; ring

/-- **Mixed Eisenstein 3+1 First-Norm Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0^2 - a_1^2) + (a_2^2 - a_3^2) + (a_0 a_1 + a_2 a_3))^2 +
  3 (a_0 a_1 - a_2 a_3)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_eisenstein_first_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) + ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) +
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))) ^ 2 +
        3 * ((a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (6 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) + ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) +
      ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) -
      ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, h2⟩
  have hsum : ∀ a ∈ S,
      (2 : ℤ) * (U₀ a ^ 2 + (3 : ℤ) * U₁ a ^ 2) +
      (1 : ℤ) * (U₂ a ^ 2 + (3 : ℤ) * U₃ a ^ 2) = ((6 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 3 3 2 1 (6 * n) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    (by decide) (le_refl 1) (by omega) S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((3 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]
  rw [hf_eq] at hbound
  have h6n_rpow : ((6 * n : ℕ) : ℝ) ^ ε = (6 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((6 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h6n_rpow]; ring

/-- **Mixed Eisenstein 3+1 Second-Norm Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2(a_0 a_1 + a_2 a_3) - (a_0^2 - a_1^2) - (a_2^2 - a_3^2))^2 +
  3 ((a_0^2 - a_1^2) - (a_2^2 - a_3^2))^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_eisenstein_second_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) -
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)) ^ 2 +
        3 * (((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (6 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) -
      ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) + ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) +
      ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, h4⟩
  have hsum : ∀ a ∈ S,
      (1 : ℤ) * (U₀ a ^ 2 + (3 : ℤ) * U₁ a ^ 2) +
      (2 : ℤ) * (U₂ a ^ 2 + (3 : ℤ) * U₃ a ^ 2) = ((6 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    ring
  have hbound := hmaster 3 3 1 2 (6 * n) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
    (le_refl 1) (by decide) (by omega) S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((3 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]
  rw [hf_eq] at hbound
  have h6n_rpow : ((6 * n : ℕ) : ℝ) ^ ε = (6 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((6 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h6n_rpow]; ring

/-- **General Product-of-Two-Norms Fiber Theorem**:
Whenever an injective integer map $a \mapsto (U_0(a), U_1(a), U_2(a), U_3(a))$ on a finite set $S$
satisfies $1 \le U_0(a)^2 + d_1 U_1(a)^2$, $1 \le U_2(a)^2 + d_2 U_3(a)^2$, and
$(U_0(a)^2 + d_1 U_1(a)^2)(U_2(a)^2 + d_2 U_3(a)^2) \le M$ with $d_1, d_2 \in \{1, 2, 3\}$ and
$M \ge 1$, the cardinality of $S$ is bounded by $K M^\varepsilon$ times the image cardinality of the
product $(U_0(a)^2 + d_1 U_1(a)^2)(U_2(a)^2 + d_2 U_3(a)^2)$, without requiring any additive
relation between the two norms. -/
theorem card_le_mul_prod_two_norms_image_of_injective (ε : ℝ) (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (d₁ d₂ M : ℕ)
      (_hd₁ : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3) (_hd₂ : d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3)
      (_hM : 1 ≤ M)
      (S : Finset α) (U₀ U₁ U₂ U₃ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set α))
      (_hpos₁ : ∀ a ∈ S, 1 ≤ U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2)
      (_hpos₂ : ∀ a ∈ S, 1 ≤ U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2)
      (_hle : ∀ a ∈ S,
        (U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2) ≤ (M : ℤ)),
      (S.card : ℝ) ≤ K * (M : ℝ) ^ ε *
        ((S.image (fun a ↦
          (U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2))).card : ℝ) := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le (ε / 3) (by positivity)
  obtain ⟨K₁, hK₁, hbound⟩ := card_binary_quad_int_le_rpow_of_le (ε / 3) (by positivity)
  let K : ℝ := C₀ * K₁ * K₁
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {α} _ d₁ d₂ M hd₁ hd₂ hM S U₀ U₁ U₂ U₃ hinj hpos₁ hpos₂ hle ↦ ?_⟩
  let Q₁ : α → ℤ := fun a ↦ U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2
  let Q₂ : α → ℤ := fun a ↦ U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2
  let P : α → ℤ := fun a ↦ Q₁ a * Q₂ a
  have h_fiber : ∀ z ∈ S.image P,
      ((S.filter (fun a ↦ P a = z)).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ P a = P a₀)
    have hQ₁_pos₀ : 1 ≤ Q₁ a₀ := hpos₁ a₀ ha₀S
    have hQ₂_pos₀ : 1 ≤ Q₂ a₀ := hpos₂ a₀ ha₀S
    have hP_pos₀ : 1 ≤ P a₀ := by dsimp [P]; nlinarith
    have hP_le₀ : P a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    let m : ℕ := (P a₀).toNat
    have hm_eq : (m : ℤ) = P a₀ := Int.toNat_of_nonneg (by omega)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ M := by omega
    let q₁_fn : α → ℕ := fun a ↦ (Q₁ a).toNat
    have h_q₁_mem : ∀ a ∈ Fz, q₁_fn a ∈ m.divisors := by
      intro a ha
      obtain ⟨haS, haP⟩ := Finset.mem_filter.mp ha
      have h1 : 1 ≤ Q₁ a := hpos₁ a haS
      have h2 : 1 ≤ Q₂ a := hpos₂ a haS
      let q₁ : ℕ := (Q₁ a).toNat
      let q₂ : ℕ := (Q₂ a).toNat
      have hq₁_z : (q₁ : ℤ) = Q₁ a := Int.toNat_of_nonneg (by omega)
      have hq₂_z : (q₂ : ℤ) = Q₂ a := Int.toNat_of_nonneg (by omega)
      have hmul_z : (q₁ : ℤ) * (q₂ : ℤ) = (m : ℤ) := by
        rw [hq₁_z, hq₂_z, hm_eq, ← haP]
      have hmul_n : q₁ * q₂ = m := by exact_mod_cast hmul_z
      exact Nat.mem_divisors.mpr ⟨⟨q₂, hmul_n.symm⟩, by omega⟩
    have h_sub_div : Fz.image q₁_fn ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a, ha, rfl⟩
      exact h_q₁_mem a ha
    have h_subfiber : ∀ d ∈ Fz.image q₁_fn,
        ((Fz.filter (fun a ↦ q₁_fn a = d)).card : ℝ) ≤
          K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨a₁, ha₁Fz, rfl⟩
      let Fd := Fz.filter (fun a ↦ q₁_fn a = q₁_fn a₁)
      obtain ⟨ha₁S, ha₁P⟩ := Finset.mem_filter.mp ha₁Fz
      have h1_a₁ : 1 ≤ Q₁ a₁ := hpos₁ a₁ ha₁S
      have h2_a₁ : 1 ≤ Q₂ a₁ := hpos₂ a₁ ha₁S
      let m₁ : ℕ := q₁_fn a₁
      let m₂ : ℕ := (Q₂ a₁).toNat
      have hm₁_eq : (m₁ : ℤ) = Q₁ a₁ := Int.toNat_of_nonneg (by omega)
      have hm₂_eq : (m₂ : ℤ) = Q₂ a₁ := Int.toNat_of_nonneg (by omega)
      have hP_a₁ : P a₁ ≤ (M : ℤ) := hle a₁ ha₁S
      have hm₁_le : m₁ ≤ M := by
        have h_le_z : Q₁ a₁ ≤ (M : ℤ) := by dsimp [P] at hP_a₁; nlinarith
        omega
      have hm₂_le : m₂ ≤ M := by
        have h_le_z : Q₂ a₁ ≤ (M : ℤ) := by dsimp [P] at hP_a₁; nlinarith
        omega
      let p₁ : α → ℤ × ℤ := fun a ↦ (U₀ a, U₁ a)
      let p₂ : α → ℤ × ℤ := fun a ↦ (U₂ a, U₃ a)
      let T₁ := Fd.image p₁
      let T₂ := Fd.image p₂
      have hT₁ : ∀ p ∈ T₁, p.1 ^ 2 + (d₁ : ℤ) * p.2 ^ 2 = (m₁ : ℤ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        obtain ⟨haFz, ha_q₁⟩ := Finset.mem_filter.mp ha
        have haS := (Finset.mem_filter.mp haFz).1
        have h1_a : 1 ≤ Q₁ a := hpos₁ a haS
        have hq₁_a : (q₁_fn a : ℤ) = Q₁ a := Int.toNat_of_nonneg (by omega)
        have hQ₁_eq : Q₁ a = (m₁ : ℤ) := by
          rw [← hq₁_a, ha_q₁]
        exact hQ₁_eq
      have hT₂ : ∀ p ∈ T₂, p.1 ^ 2 + (d₂ : ℤ) * p.2 ^ 2 = (m₂ : ℤ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        obtain ⟨haFz, ha_q₁⟩ := Finset.mem_filter.mp ha
        obtain ⟨haS, haP⟩ := Finset.mem_filter.mp haFz
        have h1_a : 1 ≤ Q₁ a := hpos₁ a haS
        have hq₁_a : (q₁_fn a : ℤ) = Q₁ a := Int.toNat_of_nonneg (by omega)
        have hQ₁_eq : Q₁ a = Q₁ a₁ := by
          rw [← hq₁_a, ha_q₁, hm₁_eq]
        have h_mul : Q₁ a₁ * Q₂ a = Q₁ a₁ * Q₂ a₁ := by
          calc Q₁ a₁ * Q₂ a = Q₁ a * Q₂ a := by rw [hQ₁_eq]
            _ = P a₀ := haP
            _ = Q₁ a₁ * Q₂ a₁ := ha₁P.symm
        have hQ₂_eq : Q₂ a = Q₂ a₁ := mul_left_cancel₀ (by omega) h_mul
        rw [hm₂_eq, ← hQ₂_eq]
      have h_sub_prod : Fd.image (fun a ↦ (p₁ a, p₂ a)) ⊆ T₁ ×ˢ T₂ := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
      have h_inj_pair : Set.InjOn (fun a ↦ (p₁ a, p₂ a)) (Fd : Set α) := by
        intro a ha b hb hab
        have haS : a ∈ (S : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hbS : b ∈ (S : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
        rcases Prod.ext_iff.mp h1 with ⟨h1a, h1b⟩
        rcases Prod.ext_iff.mp h2 with ⟨h2a, h2b⟩
        exact hinj haS hbS (Prod.ext h1a (Prod.ext h1b (Prod.ext h2a h2b)))
      have h_card_prod : Fd.card ≤ T₁.card * T₂.card := by
        rw [← Finset.card_image_of_injOn h_inj_pair, ← Finset.card_product]
        exact Finset.card_le_card h_sub_prod
      have h_card_r : (Fd.card : ℝ) ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := by
        exact_mod_cast h_card_prod
      have hB₁ := hbound d₁ M m₁ hd₁ hM hm₁_le T₁ hT₁
      have hB₂ := hbound d₂ M m₂ hd₂ hM hm₂_le T₂ hT₂
      calc (Fd.card : ℝ)
        _ ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := h_card_r
        _ ≤ (K₁ * (M : ℝ) ^ (ε / 3)) * (K₁ * (M : ℝ) ^ (ε / 3)) :=
            mul_le_mul hB₁ hB₂ (Nat.cast_nonneg _) (by positivity)
        _ = K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) := by ring
    have h_Fz_sum : (Fz.card : ℝ) =
        ∑ d ∈ Fz.image q₁_fn, ((Fz.filter (fun a ↦ q₁_fn a = d)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image q₁_fn Fz
    have h_img_le_div : ((Fz.image q₁_fn).card : ℝ) ≤ C₀ * (M : ℝ) ^ (ε / 3) := by
      have h_nat : (Fz.image q₁_fn).card ≤ m.divisors.card := Finset.card_le_card h_sub_div
      have h_r : ((Fz.image q₁_fn).card : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast h_nat
      have h_d := hdiv m M hm_pos hm_le
      linarith
    have hM_rpow : (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      have hexp : ε / 3 + ε / 3 + ε / 3 = ε := by ring
      rw [hexp]
    calc (Fz.card : ℝ)
      _ = ∑ d ∈ Fz.image q₁_fn, ((Fz.filter (fun a ↦ q₁_fn a = d)).card : ℝ) := h_Fz_sum
      _ ≤ ∑ _d ∈ Fz.image q₁_fn, (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) :=
          Finset.sum_le_sum h_subfiber
      _ = ((Fz.image q₁_fn).card : ℝ) *
          (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₀ * (M : ℝ) ^ (ε / 3)) *
          (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) :=
          mul_le_mul_of_nonneg_right h_img_le_div (by positivity)
      _ = K * ((M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) := by
          dsimp [K]; ring
      _ = K * (M : ℝ) ^ ε := by rw [hM_rpow]
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image P, ((S.filter (fun a ↦ P a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image P S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image P, ((S.filter (fun a ↦ P a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image P, (K * (M : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = K * (M : ℝ) ^ ε * ((S.image P).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Product of Two Sums of Two Squares Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^2 + (a_1 : \mathbb{Z})^2)((a_2 : \mathbb{Z})^2 + (a_3 : \mathbb{Z})^2)
= \frac{1}{4}(L_0(a)^2 - L_1(a)^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_two_squares_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_prod_two_norms_image_of_injective ε hε
  let C : ℝ := K * (4 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    funext i
    fin_cases i
    · exact Fin.ext (Int.ofNat.inj h0)
    · exact Fin.ext (Int.ofNat.inj h1)
    · exact Fin.ext (Int.ofNat.inj h2)
    · exact Fin.ext (Int.ofNat.inj h3)
  have hpos₁ : ∀ a ∈ S, 1 ≤ U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2 := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    dsimp [U₀, U₁]; nlinarith [sq_nonneg (a 1 : ℤ)]
  have hpos₂ : ∀ a ∈ S, 1 ≤ U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2 := by
    intro a ha
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    dsimp [U₂, U₃]; nlinarith [sq_nonneg (a 3 : ℤ)]
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) ≤ ((4 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2),
      sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
      sq_nonneg ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2))]
  have hbound := hmaster 1 1 (4 * n) (Or.inl rfl) (Or.inl rfl) (by omega)
    S U₀ U₁ U₂ U₃ hinj hpos₁ hpos₂ hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2)) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]; ring
  rw [hf_eq] at hbound
  have h4n_rpow : ((4 * n : ℕ) : ℝ) ^ ε = (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((4 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h4n_rpow]; ring

/-- Helper lemma: an integer $x$ is uniquely determined by its `natAbs` and `decide (0 ≤ x)`. -/
lemma int_eq_of_natAbs_eq_and_nonneg_iff {x y : ℤ}
    (habs : x.natAbs = y.natAbs) (hsign : decide (0 ≤ x) = decide (0 ≤ y)) : x = y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := of_decide_eq_true (hsign ▸ decide_eq_true hx)
    have hx_eq : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
    have hy_eq : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
    omega
  · have hy : ¬ (0 ≤ y) := fun hy ↦ hx (of_decide_eq_true (hsign.symm ▸ decide_eq_true hy))
    have hx_eq : (x.natAbs : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (by omega)
    have hy_eq : (y.natAbs : ℤ) = -y := Int.ofNat_natAbs_of_nonpos (by omega)
    omega

/-- **Four-Factor Divisor Split Bound**:
For any $\delta > 0$, there exists $K > 0$ such that if $L_1, L_2, L_3, L_4 : \alpha \to \mathbb{Z}$
is injective on a finite set $F$ and $L_1(a) L_2(a) L_3(a) L_4(a) = z \ne 0$ with $|z| \le M$ for all
$a \in F$, then $(F.\text{card} : \mathbb{R}) \le K M^\delta$. -/
theorem card_four_linear_prod_fiber_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M) (z : ℤ)
      (_hz_ne : z ≠ 0) (_hz_le : z.natAbs ≤ M)
      (F : Finset α) (L₁ L₂ L₃ L₄ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (F : Set α))
      (_hprod : ∀ a ∈ F, L₁ a * L₂ a * L₃ a * L₄ a = z),
      (F.card : ℝ) ≤ K * (M : ℝ) ^ δ := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le (δ / 3) (by positivity)
  let K : ℝ := 8 * C₀ ^ 3
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {α} _ M hM z hz_ne hz_le F L₁ L₂ L₃ L₄ hinj hprod ↦ ?_⟩
  let m : ℕ := z.natAbs
  have hm_pos : 1 ≤ m := Int.natAbs_pos.mpr hz_ne
  let D := m.divisors ×ˢ (Finset.univ : Finset Bool)
  let enc : α → ((ℕ × Bool) × (ℕ × Bool)) × (ℕ × Bool) := fun a ↦
    ((((L₁ a).natAbs, decide (0 ≤ L₁ a)), ((L₂ a).natAbs, decide (0 ≤ L₂ a))),
     ((L₃ a).natAbs, decide (0 ≤ L₃ a)))
  have h_sub : F.image enc ⊆ (D ×ˢ D) ×ˢ D := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have ha_eq := hprod a ha
    have hm_mul : (L₁ a).natAbs * (L₂ a).natAbs * (L₃ a).natAbs * (L₄ a).natAbs = m := by
      have h1 := congrArg Int.natAbs ha_eq
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul] at h1
      exact h1
    have hd1 : (L₁ a).natAbs ∈ m.divisors := Nat.mem_divisors.mpr
      ⟨⟨(L₂ a).natAbs * (L₃ a).natAbs * (L₄ a).natAbs, by linarith [hm_mul]⟩, by omega⟩
    have hd2 : (L₂ a).natAbs ∈ m.divisors := Nat.mem_divisors.mpr
      ⟨⟨(L₁ a).natAbs * (L₃ a).natAbs * (L₄ a).natAbs, by linarith [hm_mul]⟩, by omega⟩
    have hd3 : (L₃ a).natAbs ∈ m.divisors := Nat.mem_divisors.mpr
      ⟨⟨(L₁ a).natAbs * (L₂ a).natAbs * (L₄ a).natAbs, by linarith [hm_mul]⟩, by omega⟩
    dsimp [enc]
    simp only [D, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨⟨hd1, hd2⟩, hd3⟩
  have h_inj : Set.InjOn enc (F : Set α) := by
    intro a ha b hb hab
    have haF : a ∈ F := Finset.mem_coe.mp ha
    have hbF : b ∈ F := Finset.mem_coe.mp hb
    dsimp [enc] at hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨⟨⟨h1a, h1s⟩, ⟨h2a, h2s⟩⟩, ⟨h3a, h3s⟩⟩
    have hL1 : L₁ a = L₁ b := int_eq_of_natAbs_eq_and_nonneg_iff h1a h1s
    have hL2 : L₂ a = L₂ b := int_eq_of_natAbs_eq_and_nonneg_iff h2a h2s
    have hL3 : L₃ a = L₃ b := int_eq_of_natAbs_eq_and_nonneg_iff h3a h3s
    have hpa := hprod a haF
    have hpb := hprod b hbF
    have h123_ne : L₁ a * L₂ a * L₃ a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpa
      exact hz_ne hpa.symm
    have hL4 : L₄ a = L₄ b := by
      apply mul_left_cancel₀ h123_ne
      calc (L₁ a * L₂ a * L₃ a) * L₄ a = z := hpa
        _ = (L₁ b * L₂ b * L₃ b) * L₄ b := hpb.symm
        _ = (L₁ a * L₂ a * L₃ a) * L₄ b := by rw [hL1, hL2, hL3]
    exact hinj ha hb (Prod.ext hL1 (Prod.ext hL2 (Prod.ext hL3 hL4)))
  have h_card_nat : F.card ≤ 8 * (m.divisors.card) ^ 3 := by
    have h1 : F.card ≤ ((D ×ˢ D) ×ˢ D).card := by
      rw [← Finset.card_image_of_injOn h_inj]
      exact Finset.card_le_card h_sub
    have hD : D.card = 2 * m.divisors.card := by
      simp only [D, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
    calc F.card ≤ ((D ×ˢ D) ×ˢ D).card := h1
      _ = D.card * D.card * D.card := by rw [Finset.card_product, Finset.card_product]
      _ = 8 * (m.divisors.card) ^ 3 := by rw [hD]; ring
  have h_card_r : (F.card : ℝ) ≤ 8 * ((m.divisors.card : ℝ) ^ 3) := by
    exact_mod_cast h_card_nat
  have h_d := hdiv m M hm_pos hz_le
  have h_pow : ((m.divisors.card : ℝ) ^ 3) ≤ (C₀ * (M : ℝ) ^ (δ / 3)) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h_d 3
  have h_rpow : ((M : ℝ) ^ (δ / 3)) ^ 3 = (M : ℝ) ^ δ := by
    rw [← Real.rpow_natCast ((M : ℝ) ^ (δ / 3)) 3, ← Real.rpow_mul (by positivity)]
    have hexp : δ / 3 * (3 : ℕ) = δ := by push_cast; ring
    rw [hexp]
  calc (F.card : ℝ)
    _ ≤ 8 * (C₀ * (M : ℝ) ^ (δ / 3)) ^ 3 := by linarith
    _ = K * (((M : ℝ) ^ (δ / 3)) ^ 3) := by dsimp [K]; ring
    _ = K * (M : ℝ) ^ δ := by rw [h_rpow]

/-- **Product of Two Eisenstein Norms Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^2 - (a_0 : \mathbb{Z})(a_1 : \mathbb{Z}) + (a_1 : \mathbb{Z})^2)
  ((a_2 : \mathbb{Z})^2 - (a_2 : \mathbb{Z})(a_3 : \mathbb{Z}) + (a_3 : \mathbb{Z})^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_eisenstein_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2) *
        ((a 2 : ℤ) ^ 2 - (a 2 : ℤ) * (a 3 : ℤ) + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_prod_two_norms_image_of_injective ε hε
  let C : ℝ := K * (64 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) + (a 3 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) - (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    have ha0 : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have ha1 : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have ha2 : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have ha3 : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
    funext i
    fin_cases i
    · exact Fin.ext (Int.ofNat.inj ha0)
    · exact Fin.ext (Int.ofNat.inj ha1)
    · exact Fin.ext (Int.ofNat.inj ha2)
    · exact Fin.ext (Int.ofNat.inj ha3)
  have hpos₁ : ∀ a ∈ S, 1 ≤ U₀ a ^ 2 + (3 : ℤ) * U₁ a ^ 2 := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    dsimp [U₀, U₁]; nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))]
  have hpos₂ : ∀ a ∈ S, 1 ≤ U₂ a ^ 2 + (3 : ℤ) * U₃ a ^ 2 := by
    intro a ha
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [U₂, U₃]; nlinarith [sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))]
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (3 : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (3 : ℤ) * U₃ a ^ 2) ≤ ((64 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by positivity
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) := by positivity
    have h01_nonneg : 0 ≤ (a 0 : ℤ) * (a 1 : ℤ) := mul_nonneg h0 h1
    have h23_nonneg : 0 ≤ (a 2 : ℤ) * (a 3 : ℤ) := mul_nonneg h2 h3
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ)), sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ)),
      sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2), sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
      sq_nonneg (U₀ a ^ 2 + 3 * U₁ a ^ 2 - (U₂ a ^ 2 + 3 * U₃ a ^ 2))]
  have hbound := hmaster 3 3 (64 * n) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by omega)
    S U₀ U₁ U₂ U₃ hinj hpos₁ hpos₂ hle
  let f16 : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (U₀ a ^ 2 + ((3 : ℕ) : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + ((3 : ℕ) : ℤ) * U₃ a ^ 2)
  have h_img_le : ((S.image f16).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    let mul16 : ℤ → ℤ := fun z ↦ 16 * z
    have h_eq : S.image f16 = (S.image f).image mul16 := by
      rw [Finset.image_image]
      congr 1
      funext a
      dsimp [f16, mul16, f, U₀, U₁, U₂, U₃]
      ring
    rw [h_eq]
    exact_mod_cast Finset.card_image_le
  have h64n_rpow : ((64 * n : ℕ) : ℝ) ^ ε = (64 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((64 * n : ℕ) : ℝ) ^ ε * ((S.image f16).card : ℝ) := hbound
    _ ≤ K * ((64 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_img_le (by positivity)
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h64n_rpow]; ring

/-- **Product of Two Swapped $\mathbb{Z}[\sqrt{-2}]$ Norms Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (((a_0 : \mathbb{Z})^2 - (a_1 : \mathbb{Z})^2)^2 + 2((a_2 : \mathbb{Z})(a_3 : \mathbb{Z}))^2)
  (((a_2 : \mathbb{Z})^2 - (a_3 : \mathbb{Z})^2)^2 + 2((a_0 : \mathbb{Z})(a_1 : \mathbb{Z}))^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_swapped_norm_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 + 2 * ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2) *
        (((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 + 2 * ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_prod_two_norms_image_of_injective (ε / 2) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    exact ⟨h0, by linarith, h2, by linarith⟩
  have hpos₁ : ∀ a ∈ S, 1 ≤ U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2 := by
    intro a ha
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    have h23 : (1 : ℤ) ≤ (a 2 : ℤ) * (a 3 : ℤ) := one_le_mul_of_one_le_of_one_le h2 h3
    dsimp [U₀, U₁]; nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)]
  have hpos₂ : ∀ a ∈ S, 1 ≤ U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2 := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h01 : (1 : ℤ) ≤ (a 0 : ℤ) * (a 1 : ℤ) := one_le_mul_of_one_le_of_one_le h0 h1
    dsimp [U₂, U₃]; nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)]
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) ≤ ((n * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h_sum_eq : (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) + (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) = (n : ℤ) := by
      dsimp [U₀, U₁, U₂, U₃]; rw [hn_z]; ring
    have h1_pos := hpos₁ a ha
    have h2_pos := hpos₂ a ha
    push_cast
    nlinarith
  have hbound := hmaster 2 2 (n * n) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (Nat.mul_pos hn hn) S U₀ U₁ U₂ U₃ hinj hpos₁ hpos₂ hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + ((2 : ℕ) : ℤ) * U₃ a ^ 2)) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]
  rw [hf_eq] at hbound
  have hnn_rpow : ((n * n : ℕ) : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ K * ((n * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := hbound
    _ = K * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hnn_rpow]

/-- **Product of Two Biquadrate Sums Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0 : \mathbb{Z})^4 + (a_1 : \mathbb{Z})^4)((a_2 : \mathbb{Z})^4 + (a_3 : \mathbb{Z})^4)$
achieved on $S$ (proved purely via `card_le_mul_prod_two_norms_image_of_injective` without using
the additive relation $(a_0^4 + a_1^4) + (a_2^4 + a_3^4) = n$). -/
theorem card_four_fourth_powers_le_mul_prod_biquadrate_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_prod_two_norms_image_of_injective (ε / 2) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    exact ⟨h0, by linarith, h2, by linarith⟩
  have hpos₁ : ∀ a ∈ S, 1 ≤ U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2 := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h01 : (1 : ℤ) ≤ (a 0 : ℤ) * (a 1 : ℤ) := one_le_mul_of_one_le_of_one_le h0 h1
    dsimp [U₀, U₁]; nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)]
  have hpos₂ : ∀ a ∈ S, 1 ≤ U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2 := by
    intro a ha
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    have h23 : (1 : ℤ) ≤ (a 2 : ℤ) * (a 3 : ℤ) := one_le_mul_of_one_le_of_one_le h2 h3
    dsimp [U₂, U₃]; nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)]
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) ≤ ((n * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h_sum_eq : (U₀ a ^ 2 + (2 : ℤ) * U₁ a ^ 2) + (U₂ a ^ 2 + (2 : ℤ) * U₃ a ^ 2) = (n : ℤ) := by
      dsimp [U₀, U₁, U₂, U₃]; rw [hn_z]; ring
    have h1_pos := hpos₁ a ha
    have h2_pos := hpos₂ a ha
    push_cast
    nlinarith
  have hbound := hmaster 2 2 (n * n) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (Nat.mul_pos hn hn) S U₀ U₁ U₂ U₃ hinj hpos₁ hpos₂ hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) * (U₂ a ^ 2 + ((2 : ℕ) : ℤ) * U₃ a ^ 2)) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]; ring
  rw [hf_eq] at hbound
  have hnn_rpow : ((n * n : ℕ) : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ K * ((n * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := hbound
    _ = K * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hnn_rpow]

/-- **Jacobi-Ferrari Eisenstein Norm Identity**:
For $U_1 = (x_0^2 - x_3^2)(x_1^2 - x_2^2)$, $U_2 = (x_0^2 - x_1^2)(x_2^2 - x_3^2)$,
$U_3 = (x_0^2 - x_2^2)(x_3^2 - x_1^2)$, we have $U_1 + U_2 + U_3 = 0$ and
$2(U_1^2 + U_2^2 + U_3^2) = (2 U_1 + U_2)^2 + 3 U_2^2$. -/
theorem jacobi_ferrari_eisenstein_identity (x₀ x₁ x₂ x₃ : ℤ) :
    let U₁ := (x₀ ^ 2 - x₃ ^ 2) * (x₁ ^ 2 - x₂ ^ 2)
    let U₂ := (x₀ ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x₃ ^ 2)
    let U₃ := (x₀ ^ 2 - x₂ ^ 2) * (x₃ ^ 2 - x₁ ^ 2)
    U₁ + U₂ + U₃ = 0 ∧
    2 * (U₁ ^ 2 + U₂ ^ 2 + U₃ ^ 2) = (2 * U₁ + U₂) ^ 2 + 3 * U₂ ^ 2 := by
  constructor <;> ring

/-- **Global Quartic $I$-Invariant Positive Fiber Bound**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $M \ge 1$, any $1 \le m \le M$,
and any finite set $S \subseteq \mathbb{N}^4$ on which
$F(a) = (a_0^2 - a_3^2)^2 (a_1^2 - a_2^2)^2 + (a_0^2 - a_1^2)^2 (a_2^2 - a_3^2)^2 +
  (a_0^2 - a_2^2)^2 (a_3^2 - a_1^2)^2 = m$
(without requiring any bound on $a_i$ or any fourth-power sum condition), we have
$(S.\text{card} : \mathbb{R}) \le C M^\varepsilon$. -/
theorem card_quartic_I_invariant_pos_fiber_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (M m : ℕ) (_hM : 1 ≤ M) (_hm_pos : 1 ≤ m) (_hm_le : m ≤ M)
      (S : Finset (Fin 4 → ℕ))
      (_hS : ∀ a ∈ S,
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 = (m : ℤ)),
      (S.card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, hquad⟩ := card_binary_quad_int_le_rpow_of_le (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂, hdiv4⟩ := card_four_linear_prod_fiber_le_rpow (ε / 2) (by positivity)
  let C : ℝ := K₁ * (2 : ℝ) ^ (ε / 2) * K₂
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M m hM hm_pos hm_le S hS ↦ ?_⟩
  let U₁ : (Fin 4 → ℕ) → ℤ := fun a ↦ ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2)
  let U₂ : (Fin 4 → ℕ) → ℤ := fun a ↦ ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  let pairE : (Fin 4 → ℕ) → ℤ × ℤ := fun a ↦ (2 * U₁ a + U₂ a, U₂ a)
  let T := S.image pairE
  have hT_eq : ∀ p ∈ T, p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = ((2 * m : ℕ) : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    have ha_eq := hS a ha
    have hid := (jacobi_ferrari_eisenstein_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)).2
    dsimp [pairE, U₁, U₂]
    linarith [ha_eq, hid]
  have hT_card : (T.card : ℝ) ≤ K₁ * (2 : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) := by
    have h1 := hquad 3 (2 * M) (2 * m) (Or.inr (Or.inr rfl)) (by omega) (by omega) T hT_eq
    have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
    calc (T.card : ℝ)
      _ ≤ K₁ * ((2 * M : ℕ) : ℝ) ^ (ε / 2) := h1
      _ = K₁ * (2 : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) := by rw [h2M_rpow]; ring
  have h_subfiber : ∀ p ∈ T,
      ((S.filter (fun a ↦ pairE a = p)).card : ℝ) ≤ K₂ * (M : ℝ) ^ (ε / 2) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a₀, ha₀S, rfl⟩
    let Fp := S.filter (fun a ↦ pairE a = pairE a₀)
    have hp_norm := hT_eq (pairE a₀) hp
    have ha₀_eq := hS a₀ ha₀S
    by_cases hu₂ : U₂ a₀ = 0
    · have hu₁ : U₁ a₀ ≠ 0 := by
        intro hu₁
        dsimp [pairE] at hp_norm
        rw [hu₁, hu₂] at hp_norm
        omega
      have hu₁_abs : (U₁ a₀).natAbs ≤ M := by
        have h_sq : (U₁ a₀) ^ 2 ≤ (m : ℤ) := by
          dsimp [U₁]
          nlinarith [ha₀_eq,
            sq_nonneg (((a₀ 0 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2) * ((a₀ 2 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2)),
            sq_nonneg (((a₀ 0 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) * ((a₀ 3 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2))]
        have h_abs_sq : (U₁ a₀).natAbs ^ 2 ≤ m := by
          have h1 : ((U₁ a₀).natAbs : ℤ) ^ 2 ≤ (m : ℤ) := by
            rw [Int.natAbs_sq]; exact h_sq
          exact_mod_cast h1
        have h_le_m : (U₁ a₀).natAbs ≤ m := by
          nlinarith [Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu₁)]
        omega
      let L₁ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 0 : ℤ) - (a 3 : ℤ)
      let L₂ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 0 : ℤ) + (a 3 : ℤ)
      let L₃ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 1 : ℤ) - (a 2 : ℤ)
      let L₄ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
      have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (Fp : Set (Fin 4 → ℕ)) := by
        intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨h1, h2, h3, h4⟩
        dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
        have ha0 : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
        have ha3 : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
        have ha1 : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
        have ha2 : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
        funext i
        fin_cases i
        · exact Int.ofNat.inj ha0
        · exact Int.ofNat.inj ha1
        · exact Int.ofNat.inj ha2
        · exact Int.ofNat.inj ha3
      have hprod : ∀ a ∈ Fp, L₁ a * L₂ a * L₃ a * L₄ a = U₁ a₀ := by
        intro a ha
        have ha_eq := (Finset.mem_filter.mp ha).2
        dsimp [pairE] at ha_eq
        rcases Prod.ext_iff.mp ha_eq with ⟨h1, h2⟩
        have hU₁_eq : U₁ a = U₁ a₀ := by linarith
        rw [← hU₁_eq]
        dsimp [L₁, L₂, L₃, L₄, U₁]; ring
      exact hdiv4 M hM (U₁ a₀) hu₁ hu₁_abs Fp L₁ L₂ L₃ L₄ hinj hprod
    · have hu₂_abs : (U₂ a₀).natAbs ≤ M := by
        have h_sq : (U₂ a₀) ^ 2 ≤ (m : ℤ) := by
          dsimp [U₂]
          nlinarith [ha₀_eq,
            sq_nonneg (((a₀ 0 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2) * ((a₀ 1 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2)),
            sq_nonneg (((a₀ 0 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) * ((a₀ 3 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2))]
        have h_abs_sq : (U₂ a₀).natAbs ^ 2 ≤ m := by
          have h1 : ((U₂ a₀).natAbs : ℤ) ^ 2 ≤ (m : ℤ) := by
            rw [Int.natAbs_sq]; exact h_sq
          exact_mod_cast h1
        have h_le_m : (U₂ a₀).natAbs ≤ m := by
          nlinarith [Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hu₂)]
        omega
      let L₁ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ)
      let L₂ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
      let L₃ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 2 : ℤ) - (a 3 : ℤ)
      let L₄ : (Fin 4 → ℕ) → ℤ := fun a ↦ (a 2 : ℤ) + (a 3 : ℤ)
      have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (Fp : Set (Fin 4 → ℕ)) := by
        intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        rcases hab with ⟨h1, h2, h3, h4⟩
        dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
        have ha0 : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
        have ha1 : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
        have ha2 : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
        have ha3 : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
        funext i
        fin_cases i
        · exact Int.ofNat.inj ha0
        · exact Int.ofNat.inj ha1
        · exact Int.ofNat.inj ha2
        · exact Int.ofNat.inj ha3
      have hprod : ∀ a ∈ Fp, L₁ a * L₂ a * L₃ a * L₄ a = U₂ a₀ := by
        intro a ha
        have ha_eq := (Finset.mem_filter.mp ha).2
        dsimp [pairE] at ha_eq
        rcases Prod.ext_iff.mp ha_eq with ⟨_, h2⟩
        change U₂ a = U₂ a₀ at h2
        rw [← h2]
        dsimp [L₁, L₂, L₃, L₄, U₂]; ring
      exact hdiv4 M hM (U₂ a₀) hu₂ hu₂_abs Fp L₁ L₂ L₃ L₄ hinj hprod
  have h_sum_eq : (S.card : ℝ) =
      ∑ p ∈ T, ((S.filter (fun a ↦ pairE a = p)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image pairE S
  have hM_rpow : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ = ∑ p ∈ T, ((S.filter (fun a ↦ pairE a = p)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _p ∈ T, (K₂ * (M : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_subfiber
    _ = (T.card : ℝ) * (K₂ * (M : ℝ) ^ (ε / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K₁ * (2 : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) * (K₂ * (M : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right hT_card (by positivity)
    _ = C * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) := by dsimp [C]; ring
    _ = C * (M : ℝ) ^ ε := by rw [hM_rpow]

/-- Helper lemma: if $U_1(a)^2 + U_2(a)^2 + U_3(a)^2 = 0$, then at least three of the four squares
$a_0^2, a_1^2, a_2^2, a_3^2$ are equal. -/
lemma three_sq_eq_of_quartic_I_eq_zero {x₀ x₁ x₂ x₃ : ℤ}
    (h : (x₀ ^ 2 - x₃ ^ 2) ^ 2 * (x₁ ^ 2 - x₂ ^ 2) ^ 2 +
         (x₀ ^ 2 - x₁ ^ 2) ^ 2 * (x₂ ^ 2 - x₃ ^ 2) ^ 2 +
         (x₀ ^ 2 - x₂ ^ 2) ^ 2 * (x₃ ^ 2 - x₁ ^ 2) ^ 2 = 0) :
    (x₁ ^ 2 = x₂ ^ 2 ∧ x₂ ^ 2 = x₃ ^ 2) ∨
    (x₀ ^ 2 = x₂ ^ 2 ∧ x₂ ^ 2 = x₃ ^ 2) ∨
    (x₀ ^ 2 = x₁ ^ 2 ∧ x₁ ^ 2 = x₃ ^ 2) ∨
    (x₀ ^ 2 = x₁ ^ 2 ∧ x₁ ^ 2 = x₂ ^ 2) := by
  have h1_sq : ((x₀ ^ 2 - x₃ ^ 2) * (x₁ ^ 2 - x₂ ^ 2)) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ((x₀ ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x₃ ^ 2)),
      sq_nonneg ((x₀ ^ 2 - x₂ ^ 2) * (x₃ ^ 2 - x₁ ^ 2))]
  have h2_sq : ((x₀ ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x₃ ^ 2)) ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ((x₀ ^ 2 - x₃ ^ 2) * (x₁ ^ 2 - x₂ ^ 2)),
      sq_nonneg ((x₀ ^ 2 - x₂ ^ 2) * (x₃ ^ 2 - x₁ ^ 2))]
  have h1 : (x₀ ^ 2 - x₃ ^ 2) * (x₁ ^ 2 - x₂ ^ 2) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm h1_sq (sq_nonneg _))
  have h2 : (x₀ ^ 2 - x₁ ^ 2) * (x₂ ^ 2 - x₃ ^ 2) = 0 :=
    sq_eq_zero_iff.mp (le_antisymm h2_sq (sq_nonneg _))
  rcases mul_eq_zero.mp h1 with h1a | h1b <;> rcases mul_eq_zero.mp h2 with h2a | h2b
  · right; right; left; exact ⟨by linarith, by linarith⟩
  · right; left; exact ⟨by linarith, by linarith⟩
  · right; right; right; exact ⟨by linarith, by linarith⟩
  · left; exact ⟨by linarith, by linarith⟩

/-- Bound on the zero fiber $I(Q_X)(a) = 0$ on $S_4(n)$. -/
theorem card_quartic_I_zero_fiber_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C₀ > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (F₀ : Finset (Fin 4 → Fin (n + 1)))
      (_hF₀ : ∀ a ∈ F₀, ∑ i, (a i : ℕ) ^ 4 = n ∧
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 = 0),
      (F₀.card : ℝ) ≤ C₀ * (n : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, hquad⟩ := card_binary_quad_int_le_rpow_of_le ε hε
  let C₀ : ℝ := 4 * K₁
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun n hn F₀ hF₀ ↦ ?_⟩
  let tag : (Fin 4 → Fin (n + 1)) → Fin 4 := fun a ↦
    if (a 1 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then 0
    else if (a 0 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then 1
    else if (a 0 : ℤ) ^ 2 = (a 1 : ℤ) ^ 2 ∧ (a 1 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then 2
    else 3
  let pairFn : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    if (a 1 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then
      ((a 0 : ℤ) ^ 2, (a 1 : ℤ) ^ 2)
    else if (a 0 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then
      ((a 1 : ℤ) ^ 2, (a 0 : ℤ) ^ 2)
    else if (a 0 : ℤ) ^ 2 = (a 1 : ℤ) ^ 2 ∧ (a 1 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2 then
      ((a 2 : ℤ) ^ 2, (a 0 : ℤ) ^ 2)
    else
      ((a 3 : ℤ) ^ 2, (a 0 : ℤ) ^ 2)
  let T := F₀.image pairFn
  have hT_eq : ∀ p ∈ T, p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = (n : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨hs, hzero⟩ := hF₀ a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) =
        ((a 0 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2) ^ 2 + ((a 2 : ℤ) ^ 2) ^ 2 + ((a 3 : ℤ) ^ 2) ^ 2 := by
      have h1 : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
        exact_mod_cast hs.symm
      rw [h1]; ring
    have hcases := three_sq_eq_of_quartic_I_eq_zero hzero
    dsimp [pairFn]
    split_ifs with c0 c1 c2
    · rw [hn_z, ← c0.1, ← c0.2, ← c0.1]; ring
    · rw [hn_z, ← c1.1, ← c1.2, ← c1.1]; ring
    · rw [hn_z, ← c2.1, ← c2.2, ← c2.1]; ring
    · have c3 : (a 0 : ℤ) ^ 2 = (a 1 : ℤ) ^ 2 ∧ (a 1 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 := by
        rcases hcases with h | h | h | h
        · exact False.elim (c0 h)
        · exact False.elim (c1 h)
        · exact False.elim (c2 h)
        · exact h
      rw [hn_z, ← c3.1, ← c3.2, ← c3.1]; ring
  have h_recover : ∀ a ∈ F₀, ∀ i : Fin 4,
      (a i : ℤ) ^ 2 = if i = tag a then (pairFn a).1 else (pairFn a).2 := by
    intro a ha i
    have hcases := three_sq_eq_of_quartic_I_eq_zero (hF₀ a ha).2
    by_cases c0 : (a 1 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2
    · have htag : tag a = 0 := by dsimp [tag]; rw [if_pos c0]
      have hpair : pairFn a = ((a 0 : ℤ) ^ 2, (a 1 : ℤ) ^ 2) := by dsimp [pairFn]; rw [if_pos c0]
      simp only [htag, hpair]
      fin_cases i <;> simp [c0.1, c0.2]
    · by_cases c1 : (a 0 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 ∧ (a 2 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2
      · have htag : tag a = 1 := by dsimp [tag]; rw [if_neg c0, if_pos c1]
        have hpair : pairFn a = ((a 1 : ℤ) ^ 2, (a 0 : ℤ) ^ 2) := by
          dsimp [pairFn]; rw [if_neg c0, if_pos c1]
        simp only [htag, hpair]
        fin_cases i <;> simp [c1.1, c1.2]
      · by_cases c2 : (a 0 : ℤ) ^ 2 = (a 1 : ℤ) ^ 2 ∧ (a 1 : ℤ) ^ 2 = (a 3 : ℤ) ^ 2
        · have htag : tag a = 2 := by dsimp [tag]; rw [if_neg c0, if_neg c1, if_pos c2]
          have hpair : pairFn a = ((a 2 : ℤ) ^ 2, (a 0 : ℤ) ^ 2) := by
            dsimp [pairFn]; rw [if_neg c0, if_neg c1, if_pos c2]
          simp only [htag, hpair]
          fin_cases i <;> simp [c2.1, c2.2]
        · have htag : tag a = 3 := by dsimp [tag]; rw [if_neg c0, if_neg c1, if_neg c2]
          have hpair : pairFn a = ((a 3 : ℤ) ^ 2, (a 0 : ℤ) ^ 2) := by
            dsimp [pairFn]; rw [if_neg c0, if_neg c1, if_neg c2]
          have c3 : (a 0 : ℤ) ^ 2 = (a 1 : ℤ) ^ 2 ∧ (a 1 : ℤ) ^ 2 = (a 2 : ℤ) ^ 2 := by
            rcases hcases with h | h | h | h
            · exact False.elim (c0 h)
            · exact False.elim (c1 h)
            · exact False.elim (c2 h)
            · exact h
          simp only [htag, hpair]
          fin_cases i <;> simp [c3.1, c3.2]
  have h_inj : Set.InjOn (fun a ↦ (tag a, pairFn a)) (F₀ : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    have haF : a ∈ F₀ := Finset.mem_coe.mp ha
    have hbF : b ∈ F₀ := Finset.mem_coe.mp hb
    rcases Prod.ext_iff.mp hab with ⟨htag, hpair⟩
    change tag a = tag b at htag
    change pairFn a = pairFn b at hpair
    funext i
    have hi_z : (a i : ℤ) ^ 2 = (b i : ℤ) ^ 2 := by
      rw [h_recover a haF i, h_recover b hbF i, htag, hpair]
    have hi_n : (a i : ℕ) ^ 2 = (b i : ℕ) ^ 2 := by exact_mod_cast hi_z
    exact Fin.ext (Nat.pow_left_injective (by decide) hi_n)
  have h_sub : F₀.image (fun a ↦ (tag a, pairFn a)) ⊆ (Finset.univ : Finset (Fin 4)) ×ˢ T := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩
  have h_card_nat : F₀.card ≤ 4 * T.card := by
    rw [← Finset.card_image_of_injOn h_inj]
    calc (F₀.image (fun a ↦ (tag a, pairFn a))).card
      _ ≤ ((Finset.univ : Finset (Fin 4)) ×ˢ T).card := Finset.card_le_card h_sub
      _ = 4 * T.card := by simp [Finset.card_product]
  have h_card_r : (F₀.card : ℝ) ≤ 4 * (T.card : ℝ) := by exact_mod_cast h_card_nat
  have hT_bound := hquad 3 n n (Or.inr (Or.inr rfl)) hn (le_refl n) T hT_eq
  calc (F₀.card : ℝ)
    _ ≤ 4 * (T.card : ℝ) := h_card_r
    _ ≤ 4 * (K₁ * (n : ℝ) ^ ε) := by linarith
    _ = C₀ * (n : ℝ) ^ ε := by dsimp [C₀]; ring

/-- **Classical Quartic $I$-Invariant Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_3^2)^2 (a_1^2 - a_2^2)^2 + (a_0^2 - a_1^2)^2 (a_2^2 - a_3^2)^2 +
  (a_0^2 - a_2^2)^2 (a_3^2 - a_1^2)^2 = 2 I(Q_X)(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_quartic_I_invariant_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, hzero⟩ := card_quartic_I_zero_fiber_le_rpow ε hε
  obtain ⟨C₁, hC₁, hpos_bound⟩ := card_quartic_I_invariant_pos_fiber_le_rpow (ε / 2) (by positivity)
  let C : ℝ := C₀ + C₁ * (3 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hf_nonneg : 0 ≤ f a₀ := by dsimp [f]; positivity
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg hf_nonneg
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hf0 : f a₀ = 0 := by omega
      have hFz : ∀ a ∈ Fz, ∑ i, (a i : ℕ) ^ 4 = n ∧
          ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 = 0 := by
        intro a ha
        obtain ⟨haS, ha_eq⟩ := Finset.mem_filter.mp ha
        exact ⟨(hS a haS).2, by rw [← hf0, ← ha_eq]⟩
      have hB0 := hzero n hn Fz hFz
      have h_le_C : C₀ ≤ C := by
        dsimp [C]
        linarith [mul_pos hC₁ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (3 : ℝ)) (ε / 2))]
      have h_add : C₀ * (n : ℝ) ^ ε ≤ C * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right h_le_C (by positivity)
      linarith
    · have hm_le : m ≤ 3 * n * n := by
        obtain ⟨_, hs⟩ := hS a₀ ha₀S
        rw [Fin.sum_univ_four] at hs
        have hn_z : (n : ℤ) = (a₀ 0 : ℤ) ^ 4 + (a₀ 1 : ℤ) ^ 4 + (a₀ 2 : ℤ) ^ 4 + (a₀ 3 : ℤ) ^ 4 := by
          exact_mod_cast hs.symm
        have h1_le : ((a₀ 0 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2) ^ 2 *
            ((a₀ 1 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) * (n : ℤ) := by
          have ha : ((a₀ 0 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 0 : ℤ) * (a₀ 3 : ℤ)), sq_nonneg ((a₀ 1 : ℤ) ^ 2),
              sq_nonneg ((a₀ 2 : ℤ) ^ 2)]
          have hb : ((a₀ 1 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 1 : ℤ) * (a₀ 2 : ℤ)), sq_nonneg ((a₀ 0 : ℤ) ^ 2),
              sq_nonneg ((a₀ 3 : ℤ) ^ 2)]
          exact mul_le_mul ha hb (sq_nonneg _) (by positivity)
        have h2_le : ((a₀ 0 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2) ^ 2 *
            ((a₀ 2 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) * (n : ℤ) := by
          have ha : ((a₀ 0 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 0 : ℤ) * (a₀ 1 : ℤ)), sq_nonneg ((a₀ 2 : ℤ) ^ 2),
              sq_nonneg ((a₀ 3 : ℤ) ^ 2)]
          have hb : ((a₀ 2 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 2 : ℤ) * (a₀ 3 : ℤ)), sq_nonneg ((a₀ 0 : ℤ) ^ 2),
              sq_nonneg ((a₀ 1 : ℤ) ^ 2)]
          exact mul_le_mul ha hb (sq_nonneg _) (by positivity)
        have h3_le : ((a₀ 0 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) ^ 2 *
            ((a₀ 3 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) * (n : ℤ) := by
          have ha : ((a₀ 0 : ℤ) ^ 2 - (a₀ 2 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 0 : ℤ) * (a₀ 2 : ℤ)), sq_nonneg ((a₀ 1 : ℤ) ^ 2),
              sq_nonneg ((a₀ 3 : ℤ) ^ 2)]
          have hb : ((a₀ 3 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2) ^ 2 ≤ (n : ℤ) := by
            rw [hn_z]
            nlinarith [sq_nonneg ((a₀ 3 : ℤ) * (a₀ 1 : ℤ)), sq_nonneg ((a₀ 0 : ℤ) ^ 2),
              sq_nonneg ((a₀ 2 : ℤ) ^ 2)]
          exact mul_le_mul ha hb (sq_nonneg _) (by positivity)
        have hm_z : (m : ℤ) ≤ 3 * (n : ℤ) * (n : ℤ) := by
          rw [hm_eq]; dsimp [f]; linarith
        exact_mod_cast hm_z
      let toNatVec : (Fin 4 → Fin (n + 1)) → (Fin 4 → ℕ) := fun a i ↦ (a i : ℕ)
      have hinj_vec : Function.Injective toNatVec := by
        intro a b hab
        funext i
        exact Fin.ext (congrFun hab i)
      let Fz_nat := Fz.image toNatVec
      have hFz_nat : ∀ a ∈ Fz_nat,
          ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 = (m : ℤ) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        have ha_eq := (Finset.mem_filter.mp ha).2
        rw [hm_eq, ← ha_eq]
      have h_card_eq : (Fz.card : ℝ) = (Fz_nat.card : ℝ) := by
        rw [Finset.card_image_of_injective _ hinj_vec]
      have hM_pos : 1 ≤ 3 * n * n := by nlinarith
      have hB1 := hpos_bound (3 * n * n) m hM_pos hm_pos hm_le Fz_nat hFz_nat
      have h3nn_rpow : ((3 * n * n : ℕ) : ℝ) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          mul_assoc, ← Real.rpow_add (by positivity), add_halves]
      rw [h_card_eq]
      calc (Fz_nat.card : ℝ)
        _ ≤ C₁ * ((3 * n * n : ℕ) : ℝ) ^ (ε / 2) := hB1
        _ = C₁ * (3 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by rw [h3nn_rpow]; ring
        _ ≤ C * (n : ℝ) ^ ε := by
            dsimp [C]
            nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ)) ε]
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Translation Line Uniqueness on $S_4(n)$**:
On any subset $S$ of $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the map sending $a$ to the three
differences $((a_1 - a_0), (a_2 - a_0), (a_3 - a_0))$ is injective. That is, every translation line
$\{(t, t + d_1, t + d_2, t + d_3) : t \in \mathbb{Z}\}$ intersects the nonnegative fourth-power
sphere in at most one point. -/
theorem diff_from_zero_injOn_four_fourth_powers (n : ℕ)
    (S : Finset (Fin 4 → Fin (n + 1)))
    (hS : ∀ a ∈ S, ∑ i, (a i : ℕ) ^ 4 = n) :
    Set.InjOn
      (fun a : Fin 4 → Fin (n + 1) ↦
        ((a 1 : ℤ) - (a 0 : ℤ), (a 2 : ℤ) - (a 0 : ℤ), (a 3 : ℤ) - (a 0 : ℤ)))
      (S : Set (Fin 4 → Fin (n + 1))) := by
  intro a ha b hb hab
  have haS : a ∈ S := Finset.mem_coe.mp ha
  have hbS : b ∈ S := Finset.mem_coe.mp hb
  rcases Prod.ext_iff.mp hab with ⟨hd1, hd23⟩
  rcases Prod.ext_iff.mp hd23 with ⟨hd2, hd3⟩
  change (a 1 : ℤ) - (a 0 : ℤ) = (b 1 : ℤ) - (b 0 : ℤ) at hd1
  change (a 2 : ℤ) - (a 0 : ℤ) = (b 2 : ℤ) - (b 0 : ℤ) at hd2
  change (a 3 : ℤ) - (a 0 : ℤ) = (b 3 : ℤ) - (b 0 : ℤ) at hd3
  have hsa := hS a haS
  have hsb := hS b hbS
  rw [Fin.sum_univ_four] at hsa hsb
  have h0_eq : (a 0 : ℕ) = (b 0 : ℕ) := by
    rcases lt_trichotomy (a 0 : ℕ) (b 0 : ℕ) with hlt | heq | hgt
    · have h1 : (a 1 : ℕ) < (b 1 : ℕ) := by omega
      have h2 : (a 2 : ℕ) < (b 2 : ℕ) := by omega
      have h3 : (a 3 : ℕ) < (b 3 : ℕ) := by omega
      have hp0 : (a 0 : ℕ) ^ 4 < (b 0 : ℕ) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      have hp1 : (a 1 : ℕ) ^ 4 < (b 1 : ℕ) ^ 4 := Nat.pow_lt_pow_left h1 (by decide)
      have hp2 : (a 2 : ℕ) ^ 4 < (b 2 : ℕ) ^ 4 := Nat.pow_lt_pow_left h2 (by decide)
      have hp3 : (a 3 : ℕ) ^ 4 < (b 3 : ℕ) ^ 4 := Nat.pow_lt_pow_left h3 (by decide)
      omega
    · exact heq
    · have h1 : (b 1 : ℕ) < (a 1 : ℕ) := by omega
      have h2 : (b 2 : ℕ) < (a 2 : ℕ) := by omega
      have h3 : (b 3 : ℕ) < (a 3 : ℕ) := by omega
      have hp0 : (b 0 : ℕ) ^ 4 < (a 0 : ℕ) ^ 4 := Nat.pow_lt_pow_left hgt (by decide)
      have hp1 : (b 1 : ℕ) ^ 4 < (a 1 : ℕ) ^ 4 := Nat.pow_lt_pow_left h1 (by decide)
      have hp2 : (b 2 : ℕ) ^ 4 < (a 2 : ℕ) ^ 4 := Nat.pow_lt_pow_left h2 (by decide)
      have hp3 : (b 3 : ℕ) ^ 4 < (a 3 : ℕ) ^ 4 := Nat.pow_lt_pow_left h3 (by decide)
      omega
  funext i
  fin_cases i <;> (dsimp; exact Fin.ext (by omega))

/-- **Squared Translation Line Uniqueness on $S_4(n)$**:
On any subset $S$ of $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the map sending $a$ to the three
differences of squares $((a_1^2 - a_0^2), (a_2^2 - a_0^2), (a_3^2 - a_0^2))$ is injective. -/
theorem sq_diff_from_zero_injOn_four_fourth_powers (n : ℕ)
    (S : Finset (Fin 4 → Fin (n + 1)))
    (hS : ∀ a ∈ S, ∑ i, (a i : ℕ) ^ 4 = n) :
    Set.InjOn
      (fun a : Fin 4 → Fin (n + 1) ↦
        ((a 1 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2,
         (a 2 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2,
         (a 3 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2))
      (S : Set (Fin 4 → Fin (n + 1))) := by
  intro a ha b hb hab
  have haS : a ∈ S := Finset.mem_coe.mp ha
  have hbS : b ∈ S := Finset.mem_coe.mp hb
  rcases Prod.ext_iff.mp hab with ⟨hd1, hd23⟩
  rcases Prod.ext_iff.mp hd23 with ⟨hd2, hd3⟩
  change (a 1 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 - (b 0 : ℤ) ^ 2 at hd1
  change (a 2 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 - (b 0 : ℤ) ^ 2 at hd2
  change (a 3 : ℤ) ^ 2 - (a 0 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 - (b 0 : ℤ) ^ 2 at hd3
  have hsa := hS a haS
  have hsb := hS b hbS
  rw [Fin.sum_univ_four] at hsa hsb
  have hpow4 : ∀ m : ℕ, (m ^ 2) ^ 2 = m ^ 4 := fun m ↦ by ring
  have h0_eq : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by
    rcases lt_trichotomy ((a 0 : ℤ) ^ 2) ((b 0 : ℤ) ^ 2) with hlt | heq | hgt
    · have h0_n : (a 0 : ℕ) ^ 2 < (b 0 : ℕ) ^ 2 := by exact_mod_cast hlt
      have h1_n : (a 1 : ℕ) ^ 2 < (b 1 : ℕ) ^ 2 := by
        have : (a 1 : ℤ) ^ 2 < (b 1 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have h2_n : (a 2 : ℕ) ^ 2 < (b 2 : ℕ) ^ 2 := by
        have : (a 2 : ℤ) ^ 2 < (b 2 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have h3_n : (a 3 : ℕ) ^ 2 < (b 3 : ℕ) ^ 2 := by
        have : (a 3 : ℤ) ^ 2 < (b 3 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have hp0 : (a 0 : ℕ) ^ 4 < (b 0 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h0_n (by decide)
      have hp1 : (a 1 : ℕ) ^ 4 < (b 1 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h1_n (by decide)
      have hp2 : (a 2 : ℕ) ^ 4 < (b 2 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h2_n (by decide)
      have hp3 : (a 3 : ℕ) ^ 4 < (b 3 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h3_n (by decide)
      omega
    · exact heq
    · have h0_n : (b 0 : ℕ) ^ 2 < (a 0 : ℕ) ^ 2 := by exact_mod_cast hgt
      have h1_n : (b 1 : ℕ) ^ 2 < (a 1 : ℕ) ^ 2 := by
        have : (b 1 : ℤ) ^ 2 < (a 1 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have h2_n : (b 2 : ℕ) ^ 2 < (a 2 : ℕ) ^ 2 := by
        have : (b 2 : ℤ) ^ 2 < (a 2 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have h3_n : (b 3 : ℕ) ^ 2 < (a 3 : ℕ) ^ 2 := by
        have : (b 3 : ℤ) ^ 2 < (a 3 : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have hp0 : (b 0 : ℕ) ^ 4 < (a 0 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h0_n (by decide)
      have hp1 : (b 1 : ℕ) ^ 4 < (a 1 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h1_n (by decide)
      have hp2 : (b 2 : ℕ) ^ 4 < (a 2 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h2_n (by decide)
      have hp3 : (b 3 : ℕ) ^ 4 < (a 3 : ℕ) ^ 4 := by
        rw [← hpow4, ← hpow4]; exact Nat.pow_lt_pow_left h3_n (by decide)
      omega
  funext i
  have hi_z : (a i : ℤ) ^ 2 = (b i : ℤ) ^ 2 := by
    fin_cases i <;> (dsimp; linarith)
  have hi_n : (a i : ℕ) ^ 2 = (b i : ℕ) ^ 2 := by exact_mod_cast hi_z
  exact Fin.ext (Nat.pow_left_injective (by decide) hi_n)

/-- **Traceless Hadamard $(Z_1, Z_2, Z_3)$ Injectivity on $S_4(n)$**:
Without knowing the total sum $Z_0 = a_0 + a_1 + a_2 + a_3$, the three balanced Hadamard
differences $(Z_1, Z_2, Z_3) = (a_0 + a_1 - a_2 - a_3, a_0 - a_1 + a_2 - a_3, a_0 - a_1 - a_2 + a_3)$
alone uniquely determine $a \in S_4(n)$. -/
theorem hadamard_Z123_injOn_four_fourth_powers (n : ℕ)
    (S : Finset (Fin 4 → Fin (n + 1)))
    (hS : ∀ a ∈ S, ∑ i, (a i : ℕ) ^ 4 = n) :
    Set.InjOn
      (fun a : Fin 4 → Fin (n + 1) ↦
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ),
         (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ),
         (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)))
      (S : Set (Fin 4 → Fin (n + 1))) := by
  intro a ha b hb hab
  rcases Prod.ext_iff.mp hab with ⟨hz1, hz23⟩
  rcases Prod.ext_iff.mp hz23 with ⟨hz2, hz3⟩
  change (a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ) =
    (b 0 : ℤ) + (b 1 : ℤ) - (b 2 : ℤ) - (b 3 : ℤ) at hz1
  change (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ) =
    (b 0 : ℤ) - (b 1 : ℤ) + (b 2 : ℤ) - (b 3 : ℤ) at hz2
  change (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ) =
    (b 0 : ℤ) - (b 1 : ℤ) - (b 2 : ℤ) + (b 3 : ℤ) at hz3
  apply diff_from_zero_injOn_four_fourth_powers n S hS ha hb
  refine Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

/-- **Traceless Hadamard $(L_1, L_2, L_3)$ Injectivity on $S_4(n)$**:
Without knowing $L_0 = a_0^2 + a_1^2 + a_2^2 + a_3^2$, the three balanced squared Hadamard
differences $(L_1, L_2, L_3)$ alone uniquely determine $a \in S_4(n)$. -/
theorem hadamard_L123_injOn_four_fourth_powers (n : ℕ)
    (S : Finset (Fin 4 → Fin (n + 1)))
    (hS : ∀ a ∈ S, ∑ i, (a i : ℕ) ^ 4 = n) :
    Set.InjOn
      (fun a : Fin 4 → Fin (n + 1) ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2))
      (S : Set (Fin 4 → Fin (n + 1))) := by
  intro a ha b hb hab
  rcases Prod.ext_iff.mp hab with ⟨hl1, hl23⟩
  rcases Prod.ext_iff.mp hl23 with ⟨hl2, hl3⟩
  change (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 =
    (b 0 : ℤ) ^ 2 + (b 1 : ℤ) ^ 2 - (b 2 : ℤ) ^ 2 - (b 3 : ℤ) ^ 2 at hl1
  change (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 =
    (b 0 : ℤ) ^ 2 - (b 1 : ℤ) ^ 2 + (b 2 : ℤ) ^ 2 - (b 3 : ℤ) ^ 2 at hl2
  change (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 =
    (b 0 : ℤ) ^ 2 - (b 1 : ℤ) ^ 2 - (b 2 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2 at hl3
  apply sq_diff_from_zero_injOn_four_fourth_powers n S hS ha hb
  dsimp
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> linarith

/-- **General Three-Square-Difference Positive Fiber Bound in $\mathbb{Z}^3$**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $1 \le m \le M$ and any finite
set $T \subset \mathbb{Z}^3$ of integer triples $w = (w_1, w_2, w_3)$ satisfying
$(w_1^2 - w_2^2)^2 + (w_2^2 - w_3^2)^2 + (w_3^2 - w_1^2)^2 = m$,
we have $(T.\text{card} : \mathbb{R}) \le C M^\varepsilon$. -/
theorem card_three_sq_diff_pos_fiber_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (M m : ℕ) (_hM : 1 ≤ M) (_hm_pos : 1 ≤ m) (_hm : m ≤ M)
      (T : Finset (ℤ × ℤ × ℤ))
      (_hT : ∀ w ∈ T,
        (w.1 ^ 2 - w.2.1 ^ 2) ^ 2 + (w.2.1 ^ 2 - w.2.2 ^ 2) ^ 2 + (w.2.2 ^ 2 - w.1 ^ 2) ^ 2 = (m : ℤ)),
      (T.card : ℝ) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨K₁, hK₁, hquad⟩ := card_binary_quad_int_le_rpow_of_le (ε / 2) (by positivity)
  obtain ⟨K₂, hK₂, hdiv⟩ := card_divisors_le_rpow (ε / 2) (by positivity)
  let C : ℝ := 8 * K₁ * K₂ * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun M m hM hm_pos hm T hT ↦ ?_⟩
  let pFn : ℤ × ℤ × ℤ → ℤ × ℤ := fun w ↦
    (2 * w.1 ^ 2 - w.2.1 ^ 2 - w.2.2 ^ 2, w.2.1 ^ 2 - w.2.2 ^ 2)
  let P := T.image pFn
  have hP_eq : ∀ p ∈ P, p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = ((2 * m : ℕ) : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
    have hmw := hT w hw
    dsimp [pFn]
    linarith
  have hP_card : (P.card : ℝ) ≤ K₁ * ((2 * M : ℕ) : ℝ) ^ (ε / 2) :=
    hquad 3 (2 * M) (2 * m) (Or.inr (Or.inr rfl)) (by omega) (by omega) P hP_eq
  have h_fiber : ∀ p ∈ P,
      ((T.filter (fun w ↦ pFn w = p)).card : ℝ) ≤ 8 * K₂ * (M : ℝ) ^ (ε / 2) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨w₀, hw₀, rfl⟩
    let Fp := T.filter (fun w ↦ pFn w = pFn w₀)
    have hmw₀ := hT w₀ hw₀
    let D12 : ℤ := w₀.1 ^ 2 - w₀.2.1 ^ 2
    let D23 : ℤ := w₀.2.1 ^ 2 - w₀.2.2 ^ 2
    let k : ℕ := if D12 = 0 then D23.natAbs else D12.natAbs
    have hk_pos : 1 ≤ k := by
      dsimp [k]
      split_ifs with h12
      · have h23 : D23 ≠ 0 := by
          intro h23_0
          have h31 : w₀.2.2 ^ 2 - w₀.1 ^ 2 = 0 := by dsimp [D12, D23] at h12 h23_0; linarith
          have hm0 : (m : ℤ) = 0 := by
            rw [← hmw₀]
            change D12 ^ 2 + D23 ^ 2 + (w₀.2.2 ^ 2 - w₀.1 ^ 2) ^ 2 = 0
            rw [h12, h23_0, h31]; ring
          omega
        exact Nat.succ_le_of_lt (Int.natAbs_pos.mpr h23)
      · exact Nat.succ_le_of_lt (Int.natAbs_pos.mpr h12)
    have hk_le_m : k ≤ m := by
      dsimp [k]
      split_ifs with h12
      · have hsq : D23 ^ 2 ≤ (m : ℤ) := by
          rw [← hmw₀]
          change D23 ^ 2 ≤ D12 ^ 2 + D23 ^ 2 + (w₀.2.2 ^ 2 - w₀.1 ^ 2) ^ 2
          nlinarith [sq_nonneg D12, sq_nonneg (w₀.2.2 ^ 2 - w₀.1 ^ 2)]
        have hk2 : (D23.natAbs : ℤ) ^ 2 ≤ (m : ℤ) := by rw [Int.natAbs_sq]; exact hsq
        have hk_z : (D23.natAbs : ℤ) ≤ (m : ℤ) := by nlinarith
        exact_mod_cast hk_z
      · have hsq : D12 ^ 2 ≤ (m : ℤ) := by
          rw [← hmw₀]
          change D12 ^ 2 ≤ D12 ^ 2 + D23 ^ 2 + (w₀.2.2 ^ 2 - w₀.1 ^ 2) ^ 2
          nlinarith [sq_nonneg D23, sq_nonneg (w₀.2.2 ^ 2 - w₀.1 ^ 2)]
        have hk2 : (D12.natAbs : ℤ) ^ 2 ≤ (m : ℤ) := by rw [Int.natAbs_sq]; exact hsq
        have hk_z : (D12.natAbs : ℤ) ≤ (m : ℤ) := by nlinarith
        exact_mod_cast hk_z
    let divFn : ℤ × ℤ × ℤ → ℕ := fun w ↦
      if D12 = 0 then w.2.1.natAbs + w.2.2.natAbs else w.1.natAbs + w.2.1.natAbs
    let signFn : ℤ × ℤ × ℤ → Bool × Bool × Bool := fun w ↦
      (decide (0 ≤ w.1), decide (0 ≤ w.2.1), decide (0 ≤ w.2.2))
    let enc : ℤ × ℤ × ℤ → ℕ × (Bool × Bool × Bool) := fun w ↦ (divFn w, signFn w)
    have h_diffs : ∀ w ∈ Fp, w.1 ^ 2 - w.2.1 ^ 2 = D12 ∧ w.2.1 ^ 2 - w.2.2 ^ 2 = D23 := by
      intro w hw
      have hpw := (Finset.mem_filter.mp hw).2
      rcases Prod.ext_iff.mp hpw with ⟨hp1, hp2⟩
      dsimp [pFn] at hp1 hp2
      dsimp [D12, D23]
      constructor <;> linarith
    have h_mem : ∀ w ∈ Fp,
        enc w ∈ k.divisors ×ˢ (Finset.univ : Finset (Bool × Bool × Bool)) := by
      intro w hw
      have ⟨hd12, hd23⟩ := h_diffs w hw
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      dsimp [enc, divFn, k]
      split_ifs with h12
      · have hprod_z : ((w.2.1.natAbs : ℤ) + (w.2.2.natAbs : ℤ)) *
            ((w.2.1.natAbs : ℤ) - (w.2.2.natAbs : ℤ)) = D23 := by
          calc ((w.2.1.natAbs : ℤ) + (w.2.2.natAbs : ℤ)) *
                ((w.2.1.natAbs : ℤ) - (w.2.2.natAbs : ℤ))
            _ = (w.2.1.natAbs : ℤ) ^ 2 - (w.2.2.natAbs : ℤ) ^ 2 := by ring
            _ = w.2.1 ^ 2 - w.2.2 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
            _ = D23 := hd23
        have hdvd_z : ((w.2.1.natAbs + w.2.2.natAbs : ℕ) : ℤ) ∣ D23 :=
          ⟨(w.2.1.natAbs : ℤ) - (w.2.2.natAbs : ℤ), by rw [Nat.cast_add]; exact hprod_z.symm⟩
        exact Int.ofNat_dvd_left.mp hdvd_z
      · have hprod_z : ((w.1.natAbs : ℤ) + (w.2.1.natAbs : ℤ)) *
            ((w.1.natAbs : ℤ) - (w.2.1.natAbs : ℤ)) = D12 := by
          calc ((w.1.natAbs : ℤ) + (w.2.1.natAbs : ℤ)) *
                ((w.1.natAbs : ℤ) - (w.2.1.natAbs : ℤ))
            _ = (w.1.natAbs : ℤ) ^ 2 - (w.2.1.natAbs : ℤ) ^ 2 := by ring
            _ = w.1 ^ 2 - w.2.1 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
            _ = D12 := hd12
        have hdvd_z : ((w.1.natAbs + w.2.1.natAbs : ℕ) : ℤ) ∣ D12 :=
          ⟨(w.1.natAbs : ℤ) - (w.2.1.natAbs : ℤ), by rw [Nat.cast_add]; exact hprod_z.symm⟩
        exact Int.ofNat_dvd_left.mp hdvd_z
    have h_abs_sign : ∀ x y : ℤ, x.natAbs = y.natAbs → decide (0 ≤ x) = decide (0 ≤ y) → x = y := by
      intro x y habs hsign
      have hx : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := Int.natAbs_eq x
      have hy : y = (y.natAbs : ℤ) ∨ y = -(y.natAbs : ℤ) := Int.natAbs_eq y
      by_cases h0 : 0 ≤ x
      · have hy0 : 0 ≤ y := of_decide_eq_true (hsign.symm.trans (decide_eq_true h0))
        omega
      · have hy0 : ¬ (0 ≤ y) := of_decide_eq_false (hsign.symm.trans (decide_eq_false h0))
        omega
    have h_inj : Set.InjOn enc (Fp : Set (ℤ × ℤ × ℤ)) := by
      intro a ha b hb hab
      have haF : a ∈ Fp := Finset.mem_coe.mp ha
      have hbF : b ∈ Fp := Finset.mem_coe.mp hb
      have ⟨ha12, ha23⟩ := h_diffs a haF
      have ⟨hb12, hb23⟩ := h_diffs b hbF
      rcases Prod.ext_iff.mp hab with ⟨hdiv_eq, hsign_eq⟩
      rcases Prod.ext_iff.mp hsign_eq with ⟨hs1, hs23⟩
      rcases Prod.ext_iff.mp hs23 with ⟨hs2, hs3⟩
      change divFn a = divFn b at hdiv_eq
      change decide (0 ≤ a.1) = decide (0 ≤ b.1) at hs1
      change decide (0 ≤ a.2.1) = decide (0 ≤ b.2.1) at hs2
      change decide (0 ≤ a.2.2) = decide (0 ≤ b.2.2) at hs3
      have h_abs_eq : a.1.natAbs = b.1.natAbs ∧ a.2.1.natAbs = b.2.1.natAbs ∧
          a.2.2.natAbs = b.2.2.natAbs := by
        by_cases h12 : D12 = 0
        · have h23 : D23 ≠ 0 := by
            intro h23_0
            have h31 : w₀.2.2 ^ 2 - w₀.1 ^ 2 = 0 := by dsimp [D12, D23] at h12 h23_0; linarith
            have hm0 : (m : ℤ) = 0 := by
              rw [← hmw₀]
              change D12 ^ 2 + D23 ^ 2 + (w₀.2.2 ^ 2 - w₀.1 ^ 2) ^ 2 = 0
              rw [h12, h23_0, h31]; ring
            omega
          have hda : divFn a = a.2.1.natAbs + a.2.2.natAbs := by dsimp [divFn]; rw [if_pos h12]
          have hdb : divFn b = b.2.1.natAbs + b.2.2.natAbs := by dsimp [divFn]; rw [if_pos h12]
          have hsum_eq : a.2.1.natAbs + a.2.2.natAbs = b.2.1.natAbs + b.2.2.natAbs := by omega
          have hda_pos : (0 : ℤ) < ((a.2.1.natAbs + a.2.2.natAbs : ℕ) : ℤ) := by
            have hne : a.2.1.natAbs + a.2.2.natAbs ≠ 0 := by
              intro h0
              have ha2 : a.2.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
              have ha3 : a.2.2 = 0 := Int.natAbs_eq_zero.mp (by omega)
              apply h23
              rw [← ha23, ha2, ha3]; ring
            omega
          have hprod_a : ((a.2.1.natAbs : ℤ) - (a.2.2.natAbs : ℤ)) *
              ((a.2.1.natAbs + a.2.2.natAbs : ℕ) : ℤ) = D23 := by
            rw [Nat.cast_add]
            calc ((a.2.1.natAbs : ℤ) - (a.2.2.natAbs : ℤ)) * ((a.2.1.natAbs : ℤ) + (a.2.2.natAbs : ℤ))
              _ = (a.2.1.natAbs : ℤ) ^ 2 - (a.2.2.natAbs : ℤ) ^ 2 := by ring
              _ = a.2.1 ^ 2 - a.2.2 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
              _ = D23 := ha23
          have hprod_b : ((b.2.1.natAbs : ℤ) - (b.2.2.natAbs : ℤ)) *
              ((a.2.1.natAbs + a.2.2.natAbs : ℕ) : ℤ) = D23 := by
            rw [hsum_eq, Nat.cast_add]
            calc ((b.2.1.natAbs : ℤ) - (b.2.2.natAbs : ℤ)) * ((b.2.1.natAbs : ℤ) + (b.2.2.natAbs : ℤ))
              _ = (b.2.1.natAbs : ℤ) ^ 2 - (b.2.2.natAbs : ℤ) ^ 2 := by ring
              _ = b.2.1 ^ 2 - b.2.2 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
              _ = D23 := hb23
          have hdiff_eq : (a.2.1.natAbs : ℤ) - (a.2.2.natAbs : ℤ) =
              (b.2.1.natAbs : ℤ) - (b.2.2.natAbs : ℤ) :=
            mul_right_cancel₀ (ne_of_gt hda_pos) (hprod_a.trans hprod_b.symm)
          have habs2 : a.2.1.natAbs = b.2.1.natAbs := by omega
          have habs3 : a.2.2.natAbs = b.2.2.natAbs := by omega
          have hsq2 : a.2.1 ^ 2 = b.2.1 ^ 2 := by
            rw [← Int.natAbs_sq a.2.1, ← Int.natAbs_sq b.2.1, habs2]
          have hsq1 : (a.1.natAbs : ℤ) ^ 2 = (b.1.natAbs : ℤ) ^ 2 := by
            rw [Int.natAbs_sq, Int.natAbs_sq]; linarith
          have hsq1_n : a.1.natAbs ^ 2 = b.1.natAbs ^ 2 := by exact_mod_cast hsq1
          have habs1 : a.1.natAbs = b.1.natAbs :=
            Nat.pow_left_injective (by decide) hsq1_n
          exact ⟨habs1, habs2, habs3⟩
        · have hda : divFn a = a.1.natAbs + a.2.1.natAbs := by dsimp [divFn]; rw [if_neg h12]
          have hdb : divFn b = b.1.natAbs + b.2.1.natAbs := by dsimp [divFn]; rw [if_neg h12]
          have hsum_eq : a.1.natAbs + a.2.1.natAbs = b.1.natAbs + b.2.1.natAbs := by omega
          have hda_pos : (0 : ℤ) < ((a.1.natAbs + a.2.1.natAbs : ℕ) : ℤ) := by
            have hne : a.1.natAbs + a.2.1.natAbs ≠ 0 := by
              intro h0
              have ha1 : a.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
              have ha2 : a.2.1 = 0 := Int.natAbs_eq_zero.mp (by omega)
              apply h12
              rw [← ha12, ha1, ha2]; ring
            omega
          have hprod_a : ((a.1.natAbs : ℤ) - (a.2.1.natAbs : ℤ)) *
              ((a.1.natAbs + a.2.1.natAbs : ℕ) : ℤ) = D12 := by
            rw [Nat.cast_add]
            calc ((a.1.natAbs : ℤ) - (a.2.1.natAbs : ℤ)) * ((a.1.natAbs : ℤ) + (a.2.1.natAbs : ℤ))
              _ = (a.1.natAbs : ℤ) ^ 2 - (a.2.1.natAbs : ℤ) ^ 2 := by ring
              _ = a.1 ^ 2 - a.2.1 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
              _ = D12 := ha12
          have hprod_b : ((b.1.natAbs : ℤ) - (b.2.1.natAbs : ℤ)) *
              ((a.1.natAbs + a.2.1.natAbs : ℕ) : ℤ) = D12 := by
            rw [hsum_eq, Nat.cast_add]
            calc ((b.1.natAbs : ℤ) - (b.2.1.natAbs : ℤ)) * ((b.1.natAbs : ℤ) + (b.2.1.natAbs : ℤ))
              _ = (b.1.natAbs : ℤ) ^ 2 - (b.2.1.natAbs : ℤ) ^ 2 := by ring
              _ = b.1 ^ 2 - b.2.1 ^ 2 := by rw [Int.natAbs_sq, Int.natAbs_sq]
              _ = D12 := hb12
          have hdiff_eq : (a.1.natAbs : ℤ) - (a.2.1.natAbs : ℤ) =
              (b.1.natAbs : ℤ) - (b.2.1.natAbs : ℤ) :=
            mul_right_cancel₀ (ne_of_gt hda_pos) (hprod_a.trans hprod_b.symm)
          have habs1 : a.1.natAbs = b.1.natAbs := by omega
          have habs2 : a.2.1.natAbs = b.2.1.natAbs := by omega
          have hsq2 : a.2.1 ^ 2 = b.2.1 ^ 2 := by
            rw [← Int.natAbs_sq a.2.1, ← Int.natAbs_sq b.2.1, habs2]
          have hsq3 : (a.2.2.natAbs : ℤ) ^ 2 = (b.2.2.natAbs : ℤ) ^ 2 := by
            rw [Int.natAbs_sq, Int.natAbs_sq]; linarith
          have hsq3_n : a.2.2.natAbs ^ 2 = b.2.2.natAbs ^ 2 := by exact_mod_cast hsq3
          have habs3 : a.2.2.natAbs = b.2.2.natAbs :=
            Nat.pow_left_injective (by decide) hsq3_n
          exact ⟨habs1, habs2, habs3⟩
      refine Prod.ext (h_abs_sign a.1 b.1 h_abs_eq.1 hs1)
        (Prod.ext (h_abs_sign a.2.1 b.2.1 h_abs_eq.2.1 hs2)
          (h_abs_sign a.2.2 b.2.2 h_abs_eq.2.2 hs3))
    have h_sub : Fp.image enc ⊆ k.divisors ×ˢ (Finset.univ : Finset (Bool × Bool × Bool)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      exact h_mem w hw
    have h_card_nat : Fp.card ≤ 8 * k.divisors.card := by
      rw [← Finset.card_image_of_injOn h_inj]
      calc (Fp.image enc).card
        _ ≤ (k.divisors ×ˢ (Finset.univ : Finset (Bool × Bool × Bool))).card :=
            Finset.card_le_card h_sub
        _ = 8 * k.divisors.card := by simp [Finset.card_product]; ring
    have h_card_r : (Fp.card : ℝ) ≤ 8 * (k.divisors.card : ℝ) := by exact_mod_cast h_card_nat
    have hdiv_k := hdiv k hk_pos
    have hkM_rpow : (k : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast le_trans hk_le_m hm) (by positivity)
    calc (Fp.card : ℝ)
      _ ≤ 8 * (k.divisors.card : ℝ) := h_card_r
      _ ≤ 8 * (K₂ * (k : ℝ) ^ (ε / 2)) := by linarith
      _ ≤ 8 * (K₂ * (M : ℝ) ^ (ε / 2)) := by nlinarith
      _ = 8 * K₂ * (M : ℝ) ^ (ε / 2) := by ring
  have h_sum_eq : (T.card : ℝ) =
      ∑ p ∈ P, ((T.filter (fun w ↦ pFn w = p)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image pFn T
  have h2M_rpow : ((2 * M : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hM_rpow : (M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (T.card : ℝ)
    _ = ∑ p ∈ P, ((T.filter (fun w ↦ pFn w = p)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _p ∈ P, (8 * K₂ * (M : ℝ) ^ (ε / 2)) := Finset.sum_le_sum h_fiber
    _ = (P.card : ℝ) * (8 * K₂ * (M : ℝ) ^ (ε / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K₁ * ((2 * M : ℕ) : ℝ) ^ (ε / 2)) * (8 * K₂ * (M : ℝ) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right hP_card (by positivity)
    _ = 8 * K₁ * K₂ * (2 : ℝ) ^ (ε / 2) * ((M : ℝ) ^ (ε / 2) * (M : ℝ) ^ (ε / 2)) := by
        rw [h2M_rpow]; ring
    _ = C * (M : ℝ) ^ ε := by
        rw [hM_rpow]

/-- **Unsquared Quartic $I$-Invariant Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the unsquared quartic $I$-invariant
$f(a) = (a_0 - a_3)^2 (a_1 - a_2)^2 + (a_0 - a_1)^2 (a_2 - a_3)^2 +
  (a_0 - a_2)^2 (a_3 - a_1)^2 = 2(e_2(a)^2 - 3 e_1(a) e_3(a) + 12 e_4(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_unsquared_quartic_I_invariant_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 3 : ℤ)) ^ 2 * ((a 1 : ℤ) - (a 2 : ℤ)) ^ 2 +
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 * ((a 2 : ℤ) - (a 3 : ℤ)) ^ 2 +
        ((a 0 : ℤ) - (a 2 : ℤ)) ^ 2 * ((a 3 : ℤ) - (a 1 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, hzero⟩ := card_quartic_I_zero_fiber_le_rpow ε hε
  obtain ⟨C₁, hC₁, hpos_bound⟩ := card_three_sq_diff_pos_fiber_le_rpow (ε / 2) (by positivity)
  let C : ℝ := C₀ + C₁ * (48 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ C * (n : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hf_nonneg : 0 ≤ f a₀ := by dsimp [f]; positivity
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg hf_nonneg
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hf0 : f a₀ = 0 := by omega
      have hFz : ∀ a ∈ Fz, ∑ i, (a i : ℕ) ^ 4 = n ∧
          ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 = 0 := by
        intro a ha
        obtain ⟨haS, ha_eq⟩ := Finset.mem_filter.mp ha
        refine ⟨(hS a haS).2, ?_⟩
        have h_unsq0 : f a = 0 := by rw [ha_eq, hf0]
        dsimp [f] at h_unsq0
        have hr1 : ((a 0 : ℤ) - (a 3 : ℤ)) ^ 2 * ((a 1 : ℤ) - (a 2 : ℤ)) ^ 2 = 0 := by
          linarith [mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ))) (sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))) (sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 2 : ℤ))) (sq_nonneg ((a 3 : ℤ) - (a 1 : ℤ)))]
        have hr2 : ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 * ((a 2 : ℤ) - (a 3 : ℤ)) ^ 2 = 0 := by
          linarith [mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ))) (sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))) (sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 2 : ℤ))) (sq_nonneg ((a 3 : ℤ) - (a 1 : ℤ)))]
        have hr3 : ((a 0 : ℤ) - (a 2 : ℤ)) ^ 2 * ((a 3 : ℤ) - (a 1 : ℤ)) ^ 2 = 0 := by
          linarith [mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ))) (sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))) (sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))),
            mul_nonneg (sq_nonneg ((a 0 : ℤ) - (a 2 : ℤ))) (sq_nonneg ((a 3 : ℤ) - (a 1 : ℤ)))]
        calc ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
              ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
              ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2
          _ = (((a 0 : ℤ) - (a 3 : ℤ)) ^ 2 * ((a 1 : ℤ) - (a 2 : ℤ)) ^ 2) *
                (((a 0 : ℤ) + (a 3 : ℤ)) ^ 2 * ((a 1 : ℤ) + (a 2 : ℤ)) ^ 2) +
              (((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 * ((a 2 : ℤ) - (a 3 : ℤ)) ^ 2) *
                (((a 0 : ℤ) + (a 1 : ℤ)) ^ 2 * ((a 2 : ℤ) + (a 3 : ℤ)) ^ 2) +
              (((a 0 : ℤ) - (a 2 : ℤ)) ^ 2 * ((a 3 : ℤ) - (a 1 : ℤ)) ^ 2) *
                (((a 0 : ℤ) + (a 2 : ℤ)) ^ 2 * ((a 3 : ℤ) + (a 1 : ℤ)) ^ 2) := by ring
          _ = 0 := by rw [hr1, hr2, hr3]; ring
      have hB0 := hzero n hn Fz hFz
      have h_le_C : C₀ ≤ C := by
        dsimp [C]
        linarith [mul_pos hC₁ (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (48 : ℝ)) (ε / 2))]
      have h_add : C₀ * (n : ℝ) ^ ε ≤ C * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_right h_le_C (by positivity)
      linarith
    · have hm_le : 16 * m ≤ 48 * n * n := by
        obtain ⟨hpos, hs⟩ := hS a₀ ha₀S
        rw [Fin.sum_univ_four] at hs
        have hn_z : (n : ℤ) = (a₀ 0 : ℤ) ^ 4 + (a₀ 1 : ℤ) ^ 4 + (a₀ 2 : ℤ) ^ 4 + (a₀ 3 : ℤ) ^ 4 := by
          exact_mod_cast hs.symm
        have h_diff_le_n : ∀ i j : Fin 4, ((a₀ i : ℤ) - (a₀ j : ℤ)) ^ 2 ≤ (n : ℤ) := by
          intro i j
          have hi : (1 : ℤ) ≤ (a₀ i : ℤ) := by exact_mod_cast hpos i
          have hj : (1 : ℤ) ≤ (a₀ j : ℤ) := by exact_mod_cast hpos j
          have hi4 : (a₀ i : ℤ) ^ 2 ≤ (n : ℤ) := by
            have hle4 : ((a₀ i : ℕ) ^ 4) ≤ n := by
              fin_cases i <;> (dsimp; omega)
            have hle4_z : (a₀ i : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hle4
            nlinarith [sq_nonneg ((a₀ i : ℤ) ^ 2 - 1)]
          have hj4 : (a₀ j : ℤ) ^ 2 ≤ (n : ℤ) := by
            have hle4 : ((a₀ j : ℕ) ^ 4) ≤ n := by
              fin_cases j <;> (dsimp; omega)
            have hle4_z : (a₀ j : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hle4
            nlinarith [sq_nonneg ((a₀ j : ℤ) ^ 2 - 1)]
          by_cases hij : (a₀ i : ℤ) ≤ (a₀ j : ℤ)
          · nlinarith
          · nlinarith
        have h1_le : ((a₀ 0 : ℤ) - (a₀ 3 : ℤ)) ^ 2 * ((a₀ 1 : ℤ) - (a₀ 2 : ℤ)) ^ 2 ≤
            (n : ℤ) * (n : ℤ) :=
          mul_le_mul (h_diff_le_n 0 3) (h_diff_le_n 1 2) (sq_nonneg _) (by positivity)
        have h2_le : ((a₀ 0 : ℤ) - (a₀ 1 : ℤ)) ^ 2 * ((a₀ 2 : ℤ) - (a₀ 3 : ℤ)) ^ 2 ≤
            (n : ℤ) * (n : ℤ) :=
          mul_le_mul (h_diff_le_n 0 1) (h_diff_le_n 2 3) (sq_nonneg _) (by positivity)
        have h3_le : ((a₀ 0 : ℤ) - (a₀ 2 : ℤ)) ^ 2 * ((a₀ 3 : ℤ) - (a₀ 1 : ℤ)) ^ 2 ≤
            (n : ℤ) * (n : ℤ) :=
          mul_le_mul (h_diff_le_n 0 2) (h_diff_le_n 3 1) (sq_nonneg _) (by positivity)
        have hm_z : (16 : ℤ) * (m : ℤ) ≤ 48 * (n : ℤ) * (n : ℤ) := by
          rw [hm_eq]; dsimp [f]; linarith
        exact_mod_cast hm_z
      let z123Fn : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ),
         (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ),
         (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ))
      have hinj_z : Set.InjOn z123Fn (Fz : Set (Fin 4 → Fin (n + 1))) := by
        apply hadamard_Z123_injOn_four_fourth_powers n Fz
        intro a ha
        exact (hS a (Finset.mem_filter.mp ha).1).2
      let Tz := Fz.image z123Fn
      have hTz : ∀ w ∈ Tz,
          (w.1 ^ 2 - w.2.1 ^ 2) ^ 2 + (w.2.1 ^ 2 - w.2.2 ^ 2) ^ 2 +
          (w.2.2 ^ 2 - w.1 ^ 2) ^ 2 = ((16 * m : ℕ) : ℤ) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        have ha_eq := (Finset.mem_filter.mp ha).2
        push_cast
        rw [hm_eq, ← ha_eq]
        dsimp [z123Fn, f]
        ring
      have h_card_eq : (Fz.card : ℝ) = (Tz.card : ℝ) := by
        rw [Finset.card_image_of_injOn hinj_z]
      have hM_pos : 1 ≤ 48 * n * n := by nlinarith
      have hB1 := hpos_bound (48 * n * n) (16 * m) hM_pos (by omega) hm_le Tz hTz
      have h48nn_rpow : ((48 * n * n : ℕ) : ℝ) ^ (ε / 2) = (48 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          mul_assoc, ← Real.rpow_add (by positivity), add_halves]
      rw [h_card_eq]
      calc (Tz.card : ℝ)
        _ ≤ C₁ * ((48 * n * n : ℕ) : ℝ) ^ (ε / 2) := hB1
        _ = C₁ * (48 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by rw [h48nn_rpow]; ring
        _ ≤ C * (n : ℝ) ^ ε := by
            dsimp [C]
            nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n : ℝ)) ε]
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, (C * (n : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **General Four-Squares Three-Difference Master Fiber Theorem**:
For any $\varepsilon > 0$, there exists $K > 0$ such that for any $n, M \ge 1$, any
$S \subseteq \text{Fin } 4 \to \text{Fin } (n + 1)$, and any map
$V = (V_0, V_1, V_2, V_3) : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}^4$ that is
injective on $S$ and satisfies $V_0(a)^2 + V_1(a)^2 + V_2(a)^2 + V_3(a)^2 = M$ for all $a \in S$,
the three-square-difference function
$f(a) = (V_1(a)^2 - V_2(a)^2)^2 + (V_2(a)^2 - V_3(a)^2)^2 + (V_3(a)^2 - V_1(a)^2)^2$
satisfies $(S.\text{card} : \mathbb{R}) \le K M^\varepsilon \cdot ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_le_mul_three_sq_diff_image_of_four_squares_injective (ε : ℝ) (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ (n M : ℕ) (_hM : 1 ≤ M)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (V₀ V₁ V₂ V₃ : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hV_inj : Set.InjOn (fun a ↦ (V₀ a, V₁ a, V₂ a, V₃ a)) (S : Set (Fin 4 → Fin (n + 1))))
      (_hV_eq : ∀ a ∈ S, V₀ a ^ 2 + V₁ a ^ 2 + V₂ a ^ 2 + V₃ a ^ 2 = (M : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (V₁ a ^ 2 - V₂ a ^ 2) ^ 2 + (V₂ a ^ 2 - V₃ a ^ 2) ^ 2 + (V₃ a ^ 2 - V₁ a ^ 2) ^ 2
      (S.card : ℝ) ≤ K * (M : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K₁, hK₁, hquad⟩ := card_binary_quad_int_le_rpow_of_le ε hε
  obtain ⟨C₁, hC₁, hpos_bound⟩ := card_three_sq_diff_pos_fiber_le_rpow (ε / 2) (by positivity)
  let K : ℝ := 4 * K₁ + 2 * C₁ * (3 : ℝ) ^ (ε / 2)
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun n M hM S V₀ V₁ V₂ V₃ hV_inj hV_eq ↦ ?_⟩
  intro f
  have h_abs_sign : ∀ x y : ℤ, x.natAbs = y.natAbs → decide (0 ≤ x) = decide (0 ≤ y) → x = y := by
    intro x y habs hsign
    have hx : x = (x.natAbs : ℤ) ∨ x = -(x.natAbs : ℤ) := Int.natAbs_eq x
    have hy : y = (y.natAbs : ℤ) ∨ y = -(y.natAbs : ℤ) := Int.natAbs_eq y
    by_cases h0 : 0 ≤ x
    · have hy0 : 0 ≤ y := of_decide_eq_true (hsign.symm.trans (decide_eq_true h0))
      omega
    · have hy0 : ¬ (0 ≤ y) := of_decide_eq_false (hsign.symm.trans (decide_eq_false h0))
      omega
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hf_nonneg : 0 ≤ f a₀ := by dsimp [f]; positivity
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg hf_nonneg
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have hf0 : f a₀ = 0 := by omega
      let pair0 : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦ (V₀ a, V₁ a)
      let signs0 : (Fin 4 → Fin (n + 1)) → Bool × Bool := fun a ↦
        (decide (0 ≤ V₂ a), decide (0 ≤ V₃ a))
      let enc0 : (Fin 4 → Fin (n + 1)) → (ℤ × ℤ) × (Bool × Bool) := fun a ↦ (pair0 a, signs0 a)
      let P0 := Fz.image pair0
      have h_eq_sq : ∀ a ∈ Fz, V₁ a ^ 2 = V₂ a ^ 2 ∧ V₂ a ^ 2 = V₃ a ^ 2 := by
        intro a ha
        have ha_eq := (Finset.mem_filter.mp ha).2
        have hfa0 : f a = 0 := by rw [ha_eq, hf0]
        dsimp [f] at hfa0
        have h12 : V₁ a ^ 2 - V₂ a ^ 2 = 0 := by
          nlinarith [sq_nonneg (V₁ a ^ 2 - V₂ a ^ 2), sq_nonneg (V₂ a ^ 2 - V₃ a ^ 2),
            sq_nonneg (V₃ a ^ 2 - V₁ a ^ 2)]
        have h23 : V₂ a ^ 2 - V₃ a ^ 2 = 0 := by
          nlinarith [sq_nonneg (V₁ a ^ 2 - V₂ a ^ 2), sq_nonneg (V₂ a ^ 2 - V₃ a ^ 2),
            sq_nonneg (V₃ a ^ 2 - V₁ a ^ 2)]
        exact ⟨by linarith, by linarith⟩
      have hP0_eq : ∀ p ∈ P0, p.1 ^ 2 + (3 : ℤ) * p.2 ^ 2 = (M : ℤ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have haS := (Finset.mem_filter.mp ha).1
        have hsum := hV_eq a haS
        have ⟨h12, h23⟩ := h_eq_sq a ha
        dsimp [pair0]
        linarith
      have h_inj0 : Set.InjOn enc0 (Fz : Set (Fin 4 → Fin (n + 1))) := by
        intro a ha b hb hab
        have haF : a ∈ Fz := Finset.mem_coe.mp ha
        have hbF : b ∈ Fz := Finset.mem_coe.mp hb
        have haS : a ∈ S := (Finset.mem_filter.mp haF).1
        have hbS : b ∈ S := (Finset.mem_filter.mp hbF).1
        have ⟨ha12, ha23⟩ := h_eq_sq a haF
        have ⟨hb12, hb23⟩ := h_eq_sq b hbF
        rcases Prod.ext_iff.mp hab with ⟨hpair, hsigns⟩
        rcases Prod.ext_iff.mp hpair with ⟨hv0, hv1⟩
        rcases Prod.ext_iff.mp hsigns with ⟨hs2, hs3⟩
        change V₀ a = V₀ b at hv0
        change V₁ a = V₁ b at hv1
        change decide (0 ≤ V₂ a) = decide (0 ≤ V₂ b) at hs2
        change decide (0 ≤ V₃ a) = decide (0 ≤ V₃ b) at hs3
        have hsq2 : ((V₂ a).natAbs : ℤ) ^ 2 = ((V₂ b).natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq, ← ha12, ← hb12, hv1]
        have hsq2_n : (V₂ a).natAbs ^ 2 = (V₂ b).natAbs ^ 2 := by exact_mod_cast hsq2
        have habs2 : (V₂ a).natAbs = (V₂ b).natAbs :=
          Nat.pow_left_injective (by decide) hsq2_n
        have hsq3 : ((V₃ a).natAbs : ℤ) ^ 2 = ((V₃ b).natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq, ← ha23, ← ha12, ← hb23, ← hb12, hv1]
        have hsq3_n : (V₃ a).natAbs ^ 2 = (V₃ b).natAbs ^ 2 := by exact_mod_cast hsq3
        have habs3 : (V₃ a).natAbs = (V₃ b).natAbs :=
          Nat.pow_left_injective (by decide) hsq3_n
        have hv2 : V₂ a = V₂ b := h_abs_sign (V₂ a) (V₂ b) habs2 hs2
        have hv3 : V₃ a = V₃ b := h_abs_sign (V₃ a) (V₃ b) habs3 hs3
        apply hV_inj haS hbS
        exact Prod.ext hv0 (Prod.ext hv1 (Prod.ext hv2 hv3))
      have h_sub0 : Fz.image enc0 ⊆ P0 ×ˢ (Finset.univ : Finset (Bool × Bool)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
      have h_card0_nat : Fz.card ≤ 4 * P0.card := by
        rw [← Finset.card_image_of_injOn h_inj0]
        calc (Fz.image enc0).card
          _ ≤ (P0 ×ˢ (Finset.univ : Finset (Bool × Bool))).card := Finset.card_le_card h_sub0
          _ = 4 * P0.card := by simp [Finset.card_product]; ring
      have h_card0_r : (Fz.card : ℝ) ≤ 4 * (P0.card : ℝ) := by exact_mod_cast h_card0_nat
      have hP0_bound := hquad 3 M M (Or.inr (Or.inr rfl)) hM (le_refl M) P0 hP0_eq
      have h_pos_term : 0 ≤ 2 * C₁ * (3 : ℝ) ^ (ε / 2) * (M : ℝ) ^ ε := by positivity
      calc (Fz.card : ℝ)
        _ ≤ 4 * (P0.card : ℝ) := h_card0_r
        _ ≤ 4 * (K₁ * (M : ℝ) ^ ε) := by linarith
        _ ≤ K * (M : ℝ) ^ ε := by dsimp [K]; linarith
    · have hm_le : m ≤ 3 * M * M := by
        have hsum := hV_eq a₀ ha₀S
        have h12_le : (V₁ a₀ ^ 2 - V₂ a₀ ^ 2) ^ 2 ≤ (M : ℤ) * (M : ℤ) := by
          nlinarith [sq_nonneg (V₀ a₀), sq_nonneg (V₁ a₀), sq_nonneg (V₂ a₀), sq_nonneg (V₃ a₀),
            mul_nonneg (sq_nonneg (V₁ a₀)) (sq_nonneg (V₂ a₀))]
        have h23_le : (V₂ a₀ ^ 2 - V₃ a₀ ^ 2) ^ 2 ≤ (M : ℤ) * (M : ℤ) := by
          nlinarith [sq_nonneg (V₀ a₀), sq_nonneg (V₁ a₀), sq_nonneg (V₂ a₀), sq_nonneg (V₃ a₀),
            mul_nonneg (sq_nonneg (V₂ a₀)) (sq_nonneg (V₃ a₀))]
        have h31_le : (V₃ a₀ ^ 2 - V₁ a₀ ^ 2) ^ 2 ≤ (M : ℤ) * (M : ℤ) := by
          nlinarith [sq_nonneg (V₀ a₀), sq_nonneg (V₁ a₀), sq_nonneg (V₂ a₀), sq_nonneg (V₃ a₀),
            mul_nonneg (sq_nonneg (V₃ a₀)) (sq_nonneg (V₁ a₀))]
        have hm_z : (m : ℤ) ≤ 3 * (M : ℤ) * (M : ℤ) := by
          rw [hm_eq]; dsimp [f]; linarith
        exact_mod_cast hm_z
      let wFn : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦ (V₁ a, V₂ a, V₃ a)
      let enc1 : (Fin 4 → Fin (n + 1)) → (ℤ × ℤ × ℤ) × Bool := fun a ↦
        (wFn a, decide (0 ≤ V₀ a))
      let Tz := Fz.image wFn
      have hTz : ∀ w ∈ Tz,
          (w.1 ^ 2 - w.2.1 ^ 2) ^ 2 + (w.2.1 ^ 2 - w.2.2 ^ 2) ^ 2 +
          (w.2.2 ^ 2 - w.1 ^ 2) ^ 2 = (m : ℤ) := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
        have ha_eq := (Finset.mem_filter.mp ha).2
        rw [hm_eq, ← ha_eq]
      have h_inj1 : Set.InjOn enc1 (Fz : Set (Fin 4 → Fin (n + 1))) := by
        intro a ha b hb hab
        have haF : a ∈ Fz := Finset.mem_coe.mp ha
        have hbF : b ∈ Fz := Finset.mem_coe.mp hb
        have haS : a ∈ S := (Finset.mem_filter.mp haF).1
        have hbS : b ∈ S := (Finset.mem_filter.mp hbF).1
        rcases Prod.ext_iff.mp hab with ⟨hw, hs0⟩
        rcases Prod.ext_iff.mp hw with ⟨hv1, hv23⟩
        rcases Prod.ext_iff.mp hv23 with ⟨hv2, hv3⟩
        change V₁ a = V₁ b at hv1
        change V₂ a = V₂ b at hv2
        change V₃ a = V₃ b at hv3
        change decide (0 ≤ V₀ a) = decide (0 ≤ V₀ b) at hs0
        have hsum_a := hV_eq a haS
        have hsum_b := hV_eq b hbS
        have hsq0 : ((V₀ a).natAbs : ℤ) ^ 2 = ((V₀ b).natAbs : ℤ) ^ 2 := by
          rw [Int.natAbs_sq, Int.natAbs_sq]
          linarith [congrArg (fun x : ℤ ↦ x ^ 2) hv1,
            congrArg (fun x : ℤ ↦ x ^ 2) hv2,
            congrArg (fun x : ℤ ↦ x ^ 2) hv3]
        have hsq0_n : (V₀ a).natAbs ^ 2 = (V₀ b).natAbs ^ 2 := by exact_mod_cast hsq0
        have habs0 : (V₀ a).natAbs = (V₀ b).natAbs :=
          Nat.pow_left_injective (by decide) hsq0_n
        have hv0 : V₀ a = V₀ b := h_abs_sign (V₀ a) (V₀ b) habs0 hs0
        apply hV_inj haS hbS
        exact Prod.ext hv0 (Prod.ext hv1 (Prod.ext hv2 hv3))
      have h_sub1 : Fz.image enc1 ⊆ Tz ×ˢ (Finset.univ : Finset Bool) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
      have h_card1_nat : Fz.card ≤ 2 * Tz.card := by
        rw [← Finset.card_image_of_injOn h_inj1]
        calc (Fz.image enc1).card
          _ ≤ (Tz ×ˢ (Finset.univ : Finset Bool)).card := Finset.card_le_card h_sub1
          _ = 2 * Tz.card := by simp [Finset.card_product]; ring
      have h_card1_r : (Fz.card : ℝ) ≤ 2 * (Tz.card : ℝ) := by exact_mod_cast h_card1_nat
      have h3MM_pos : 1 ≤ 3 * M * M := by nlinarith
      have hB1 := hpos_bound (3 * M * M) m h3MM_pos hm_pos hm_le Tz hTz
      have h3MM_rpow : ((3 * M * M : ℕ) : ℝ) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * (M : ℝ) ^ ε := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          mul_assoc, ← Real.rpow_add (by positivity), add_halves]
      have h_pos_term0 : 0 ≤ 4 * K₁ * (M : ℝ) ^ ε := by positivity
      calc (Fz.card : ℝ)
        _ ≤ 2 * (Tz.card : ℝ) := h_card1_r
        _ ≤ 2 * (C₁ * ((3 * M * M : ℕ) : ℝ) ^ (ε / 2)) := by linarith
        _ = 2 * C₁ * (3 : ℝ) ^ (ε / 2) * (M : ℝ) ^ ε := by rw [h3MM_rpow]; ring
        _ ≤ K * (M : ℝ) ^ ε := by dsimp [K]; linarith
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, (K * (M : ℝ) ^ ε) := Finset.sum_le_sum h_fiber
    _ = K * (M : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Three-Term Fourth-Power-Difference Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_1^4 - a_2^4)^2 + (a_2^4 - a_3^4)^2 + (a_3^4 - a_1^4)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_diff_fourth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4) ^ 2 +
        ((a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) ^ 2 +
        ((a 3 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_three_sq_diff_image_of_four_squares_injective ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let V₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2
  let V₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2
  let V₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2
  let V₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 2
  have hV_inj : Set.InjOn (fun a ↦ (V₀ a, V₁ a, V₂ a, V₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    rcases Prod.ext_iff.mp hab with ⟨h0, h123⟩
    rcases Prod.ext_iff.mp h123 with ⟨h1, h23⟩
    rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
    change (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 at h0
    change (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 at h1
    change (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 at h2
    change (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 at h3
    funext i
    have hi_z : (a i : ℤ) ^ 2 = (b i : ℤ) ^ 2 := by
      fin_cases i <;> (dsimp; assumption)
    have hi_n : (a i : ℕ) ^ 2 = (b i : ℕ) ^ 2 := by exact_mod_cast hi_z
    exact Fin.ext (Nat.pow_left_injective (by decide) hi_n)
  have hV_eq : ∀ a ∈ S, V₀ a ^ 2 + V₁ a ^ 2 + V₂ a ^ 2 + V₃ a ^ 2 = (n : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [V₀, V₁, V₂, V₃]
    rw [hn_z]; ring
  have h_bound := hmaster n n hn S V₀ V₁ V₂ V₃ hV_inj hV_eq
  have hf_eq : (fun a : Fin 4 → Fin (n + 1) ↦
      (V₁ a ^ 2 - V₂ a ^ 2) ^ 2 + (V₂ a ^ 2 - V₃ a ^ 2) ^ 2 + (V₃ a ^ 2 - V₁ a ^ 2) ^ 2) = f := by
    funext a
    dsimp [V₁, V₂, V₃, f]
    ring
  rw [hf_eq] at h_bound
  exact h_bound

/-- **Mixed Difference-Product Three-Square-Difference Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0^2 - a_1^2)^2 - (a_2^2 - a_3^2)^2)^2 +
  ((a_2^2 - a_3^2)^2 - (a_0 a_1 + a_2 a_3)^2)^2 +
  ((a_0 a_1 + a_2 a_3)^2 - (a_0^2 - a_1^2)^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_three_sq_diff_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2) ^ 2 +
        (((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 - ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2) ^ 2 +
        (((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 - ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_three_sq_diff_image_of_four_squares_injective ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let V₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  let V₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let V₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let V₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have hV_inj : Set.InjOn (fun a ↦ (V₀ a, V₁ a, V₂ a, V₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    rcases Prod.ext_iff.mp hab with ⟨h0, h123⟩
    rcases Prod.ext_iff.mp h123 with ⟨h1, h23⟩
    rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
    exact mixed_diff_prod_injective n (Prod.ext h1 (Prod.ext h3 (Prod.ext h2 h0)))
  have hV_eq : ∀ a ∈ S, V₀ a ^ 2 + V₁ a ^ 2 + V₂ a ^ 2 + V₃ a ^ 2 = (n : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [V₀, V₁, V₂, V₃]
    rw [hn_z]; ring
  exact hmaster n n hn S V₀ V₁ V₂ V₃ hV_inj hV_eq

/-- **Hadamard $(L_0, L_1, L_2)$ Three-Square-Difference Reduction for Four Fourth Powers**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0^2 + a_1^2)(a_2^2 + a_3^2))^2 + ((a_0^2 + a_2^2)(a_1^2 + a_3^2))^2 +
  ((a_0^2 - a_3^2)(a_1^2 - a_2^2))^2 = \frac{1}{16}((L_0^2 - L_1^2)^2 + (L_1^2 - L_2^2)^2 + (L_2^2 - L_0^2)^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_hadamard_L012_diff_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)) ^ 2 +
        (((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)) ^ 2 +
        (((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_three_sq_diff_image_of_four_squares_injective ε hε
  let C : ℝ := K * (4 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let V₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let V₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let V₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let V₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  have hV_inj : Set.InjOn (fun a ↦ (V₀ a, V₁ a, V₂ a, V₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    rcases Prod.ext_iff.mp hab with ⟨h0, h123⟩
    rcases Prod.ext_iff.mp h123 with ⟨_, h23⟩
    rcases Prod.ext_iff.mp h23 with ⟨h2, h3⟩
    apply hadamard_L123_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
    exact Prod.ext h2 (Prod.ext h3 h0)
  have hV_eq : ∀ a ∈ S, V₀ a ^ 2 + V₁ a ^ 2 + V₂ a ^ 2 + V₃ a ^ 2 = ((4 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    dsimp [V₀, V₁, V₂, V₃]
    rw [hn_z]; ring
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (V₁ a ^ 2 - V₂ a ^ 2) ^ 2 + (V₂ a ^ 2 - V₃ a ^ 2) ^ 2 + (V₃ a ^ 2 - V₁ a ^ 2) ^ 2
  have h_bound := hmaster n (4 * n) (by omega) S V₀ V₁ V₂ V₃ hV_inj hV_eq
  have hg_eq : g = (fun z : ℤ ↦ 16 * z) ∘ f := by
    funext a
    dsimp [g, V₁, V₂, V₃, f]
    ring
  have hinj16 : Function.Injective (fun z : ℤ ↦ 16 * z) := fun x y hxy ↦ by linarith
  have himg_card : (S.image g).card = (S.image f).card := by
    rw [hg_eq, ← Finset.image_image, Finset.card_image_of_injective _ hinj16]
  have h4n_rpow : ((4 * n : ℕ) : ℝ) ^ ε = (4 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((4 * n : ℕ) : ℝ) ^ ε * ((S.image g).card : ℝ) := h_bound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [himg_card, h4n_rpow]; dsimp [C]; ring

/-- **Ferrari Resolvent Identity for Four Fourth Powers**:
For $S_1 = a_0 a_3 + a_1 a_2$, $S_2 = a_0 a_1 + a_2 a_3$, $S_3 = a_0 a_2 + a_1 a_3$,
$\sigma_1 = S_1 + S_2 + S_3$, $\sigma_2 = S_1 S_2 + S_2 S_3 + S_3 S_1$, $\sigma_3 = S_1 S_2 S_3$,
$e_1 = a_0 + a_1 + a_2 + a_3$, and $s_4 = a_0^4 + a_1^4 + a_2^4 + a_3^4$, we have
$A = s_4 - \sigma_2 - e_1^4 + 4 e_1^2 \sigma_1 - 2 \sigma_1^2 = 3 e_1 e_3$,
$B = s_4 - 4 \sigma_2 - e_1^4 + 4 e_1^2 \sigma_1 - 2 \sigma_1^2 = 12 e_4$, and
$36 e_1^2 \sigma_3 = 3 e_1^2 (e_1^2 - 4 \sigma_1) B + 4 A^2$. -/
theorem ferrari_resolvent_fourth_power_identity (a₀ a₁ a₂ a₃ : ℤ) :
    let s₄ := a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4
    let e₁ := a₀ + a₁ + a₂ + a₃
    let e₃ := a₀ * a₁ * a₂ + a₀ * a₁ * a₃ + a₀ * a₂ * a₃ + a₁ * a₂ * a₃
    let e₄ := a₀ * a₁ * a₂ * a₃
    let S₁ := a₀ * a₃ + a₁ * a₂
    let S₂ := a₀ * a₁ + a₂ * a₃
    let S₃ := a₀ * a₂ + a₁ * a₃
    let σ₁ := S₁ + S₂ + S₃
    let σ₂ := S₁ * S₂ + S₂ * S₃ + S₃ * S₁
    let σ₃ := S₁ * S₂ * S₃
    let A := s₄ - σ₂ - e₁ ^ 4 + 4 * e₁ ^ 2 * σ₁ - 2 * σ₁ ^ 2
    let B := s₄ - 4 * σ₂ - e₁ ^ 4 + 4 * e₁ ^ 2 * σ₁ - 2 * σ₁ ^ 2
    A = 3 * e₁ * e₃ ∧
    B = 12 * e₄ ∧
    36 * e₁ ^ 2 * σ₃ = 3 * e₁ ^ 2 * (e₁ ^ 2 - 4 * σ₁) * B + 4 * A ^ 2 := by
  refine ⟨by ring, by ring, by ring⟩

/-- **Ferrari Depressed Quartic Identity for $s_2 = a_0^2 + a_1^2 + a_2^2 + a_3^2$**:
The sum of squares $s_2 = a_0^2 + a_1^2 + a_2^2 + a_3^2$ satisfies a monic depressed quartic
equation over $\mathbb{Z}[s_4, \sigma_1, \sigma_2, \sigma_3]$ where $\sigma_1, \sigma_2, \sigma_3$
are the elementary symmetric polynomials of $(a_0 a_3 + a_1 a_2, a_0 a_1 + a_2 a_3, a_0 a_2 + a_1 a_3)$. -/
theorem ferrari_depressed_quartic_s2_identity (a₀ a₁ a₂ a₃ : ℤ) :
    let s₂ := a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2
    let s₄ := a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4
    let S₁ := a₀ * a₃ + a₁ * a₂
    let S₂ := a₀ * a₁ + a₂ * a₃
    let S₃ := a₀ * a₂ + a₁ * a₃
    let σ₁ := S₁ + S₂ + S₃
    let σ₂ := S₁ * S₂ + S₂ * S₃ + S₃ * S₁
    let σ₃ := S₁ * S₂ * S₃
    s₂ ^ 4 - (5 * s₄ - 2 * σ₁ ^ 2 + 4 * σ₂) * s₂ ^ 2 - 36 * σ₃ * s₂ +
      4 * (s₄ ^ 2 + s₄ * σ₁ ^ 2 - 2 * s₄ * σ₂ - 2 * σ₁ ^ 4 +
        8 * σ₁ ^ 2 * σ₂ - 18 * σ₁ * σ₃ + σ₂ ^ 2) = 0 := by
  ring

/-- **Pair-Sum and Mixed Pair-Sum-Difference Fourth-Power Identities**:
1. $((a_0 - a_3)^2 + 3(a_0 + a_3)^2)^2 + ((a_1 - a_2)^2 + 3(a_1 + a_2)^2)^2
   = 8(a_0^4 + a_1^4 + a_2^4 + a_3^4) + 8((a_0 + a_3)^4 + (a_1 + a_2)^4)$.
2. $((a_0 - a_3)^2 + 3(a_0 + a_3)^2)^2 + ((a_1 + a_2)^2 + 3(a_1 - a_2)^2)^2
   = 8(a_0^4 + a_1^4 + a_2^4 + a_3^4) + 8((a_0 + a_3)^4 + (a_1 - a_2)^4)$.
3. $((a_0^2 + a_3^2)^2 + (a_1^2 + a_2^2)^2) + ((a_0^2 - a_3^2)^2 + (a_1^2 - a_2^2)^2)
   = 2(a_0^4 + a_1^4 + a_2^4 + a_3^4)$. -/
theorem pair_sum_diff_fourth_power_identities (a₀ a₁ a₂ a₃ : ℤ) :
    (((a₀ - a₃) ^ 2 + 3 * (a₀ + a₃) ^ 2) ^ 2 +
      ((a₁ - a₂) ^ 2 + 3 * (a₁ + a₂) ^ 2) ^ 2 =
      8 * (a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4) +
      8 * ((a₀ + a₃) ^ 4 + (a₁ + a₂) ^ 4)) ∧
    (((a₀ - a₃) ^ 2 + 3 * (a₀ + a₃) ^ 2) ^ 2 +
      ((a₁ + a₂) ^ 2 + 3 * (a₁ - a₂) ^ 2) ^ 2 =
      8 * (a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4) +
      8 * ((a₀ + a₃) ^ 4 + (a₁ - a₂) ^ 4)) ∧
    (((a₀ ^ 2 + a₃ ^ 2) ^ 2 + (a₁ ^ 2 + a₂ ^ 2) ^ 2) +
      ((a₀ ^ 2 - a₃ ^ 2) ^ 2 + (a₁ ^ 2 - a₂ ^ 2) ^ 2) =
      2 * (a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4)) := by
  refine ⟨by ring, by ring, by ring⟩

/-- **General Nested Binary-Quadratic Norm Master Fiber Theorem**:
Whenever an injective integer map $a \mapsto (U_0(a), U_1(a), U_2(a), U_3(a))$ on a finite set $S$
satisfies $(U_0(a)^2 + d_1 U_1(a)^2)^2 + d_3 (U_2(a)^2 + d_2 U_3(a)^2)^2 \le M$ with
$d_1, d_2, d_3 \in \{1, 2, 3\}$ and $M \ge 1$, the cardinality of $S$ is bounded by $K M^\varepsilon$
times the image cardinality of $f(a) = (U_0(a)^2 + d_1 U_1(a)^2)^2 + d_3 (U_2(a)^2 + d_2 U_3(a)^2)^2$. -/
theorem card_le_mul_nested_norm_image_of_injective (ε : ℝ) (hε : 0 < ε) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (d₁ d₂ d₃ M : ℕ)
      (_hd₁ : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3)
      (_hd₂ : d₂ = 1 ∨ d₂ = 2 ∨ d₂ = 3)
      (_hd₃ : d₃ = 1 ∨ d₃ = 2 ∨ d₃ = 3)
      (_hM : 1 ≤ M)
      (S : Finset α) (U₀ U₁ U₂ U₃ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set α))
      (_hle : ∀ a ∈ S,
        (U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2) ^ 2 +
        (d₃ : ℤ) * (U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2) ^ 2 ≤ (M : ℤ)),
      (S.card : ℝ) ≤ K * (M : ℝ) ^ ε *
        ((S.image (fun a ↦
          (U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2) ^ 2 +
          (d₃ : ℤ) * (U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2) ^ 2)).card : ℝ) := by
  obtain ⟨K₁, hK₁, hbound⟩ := card_binary_quad_int_le_rpow_of_le (ε / 3) (by positivity)
  let K : ℝ := K₁ * K₁ * K₁
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {α} _ d₁ d₂ d₃ M hd₁ hd₂ hd₃ hM S U₀ U₁ U₂ U₃ hinj hle ↦ ?_⟩
  have hd₁_pos : 1 ≤ d₁ := by rcases hd₁ with rfl | rfl | rfl <;> omega
  have hd₂_pos : 1 ≤ d₂ := by rcases hd₂ with rfl | rfl | rfl <;> omega
  have hd₃_pos : 1 ≤ d₃ := by rcases hd₃ with rfl | rfl | rfl <;> omega
  have hd₁_z : (1 : ℤ) ≤ (d₁ : ℤ) := by exact_mod_cast hd₁_pos
  have hd₂_z : (1 : ℤ) ≤ (d₂ : ℤ) := by exact_mod_cast hd₂_pos
  have hd₃_z : (1 : ℤ) ≤ (d₃ : ℤ) := by exact_mod_cast hd₃_pos
  let Q₁ : α → ℤ := fun a ↦ U₀ a ^ 2 + (d₁ : ℤ) * U₁ a ^ 2
  let Q₂ : α → ℤ := fun a ↦ U₂ a ^ 2 + (d₂ : ℤ) * U₃ a ^ 2
  let P : α → ℤ := fun a ↦ Q₁ a ^ 2 + (d₃ : ℤ) * Q₂ a ^ 2
  have hQ₁_nonneg : ∀ a, 0 ≤ Q₁ a := fun a ↦ by
    dsimp [Q₁]; nlinarith [sq_nonneg (U₀ a), sq_nonneg (U₁ a)]
  have hQ₂_nonneg : ∀ a, 0 ≤ Q₂ a := fun a ↦ by
    dsimp [Q₂]; nlinarith [sq_nonneg (U₂ a), sq_nonneg (U₃ a)]
  have hP_nonneg : ∀ a, 0 ≤ P a := fun a ↦ by
    dsimp [P]; nlinarith [sq_nonneg (Q₁ a), sq_nonneg (Q₂ a)]
  have h_fiber : ∀ z ∈ S.image P,
      ((S.filter (fun a ↦ P a = z)).card : ℝ) ≤ K * (M : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ P a = P a₀)
    have hP_nonneg₀ : 0 ≤ P a₀ := hP_nonneg a₀
    have hP_le₀ : P a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    let m : ℕ := (P a₀).toNat
    have hm_eq : (m : ℤ) = P a₀ := Int.toNat_of_nonneg hP_nonneg₀
    have hm_le : m ≤ M := by omega
    let q_pair : α → ℤ × ℤ := fun a ↦ (Q₁ a, Q₂ a)
    let T_outer := Fz.image q_pair
    have hT_outer : ∀ q ∈ T_outer, q.1 ^ 2 + (d₃ : ℤ) * q.2 ^ 2 = (m : ℤ) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      have haP := (Finset.mem_filter.mp ha).2
      rw [hm_eq, ← haP]
    have h_outer_bound : (T_outer.card : ℝ) ≤ K₁ * (M : ℝ) ^ (ε / 3) :=
      hbound d₃ M m hd₃ hM hm_le T_outer hT_outer
    have h_subfiber : ∀ q ∈ T_outer,
        ((Fz.filter (fun a ↦ q_pair a = q)).card : ℝ) ≤
          K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a₁, ha₁Fz, rfl⟩
      let Fq := Fz.filter (fun a ↦ q_pair a = q_pair a₁)
      obtain ⟨ha₁S, _⟩ := Finset.mem_filter.mp ha₁Fz
      have hP_a₁ : P a₁ ≤ (M : ℤ) := hle a₁ ha₁S
      have hQ₁_a₁_nonneg : 0 ≤ Q₁ a₁ := hQ₁_nonneg a₁
      have hQ₂_a₁_nonneg : 0 ≤ Q₂ a₁ := hQ₂_nonneg a₁
      have hQ₁_a₁_le : Q₁ a₁ ≤ (M : ℤ) := by
        have hsq : Q₁ a₁ ≤ Q₁ a₁ ^ 2 := by nlinarith
        dsimp [P] at hP_a₁
        nlinarith [sq_nonneg (Q₂ a₁)]
      have hQ₂_a₁_le : Q₂ a₁ ≤ (M : ℤ) := by
        have hsq : Q₂ a₁ ≤ Q₂ a₁ ^ 2 := by nlinarith
        dsimp [P] at hP_a₁
        nlinarith [sq_nonneg (Q₁ a₁), sq_nonneg (Q₂ a₁)]
      let m₁ : ℕ := (Q₁ a₁).toNat
      let m₂ : ℕ := (Q₂ a₁).toNat
      have hm₁_eq : (m₁ : ℤ) = Q₁ a₁ := Int.toNat_of_nonneg hQ₁_a₁_nonneg
      have hm₂_eq : (m₂ : ℤ) = Q₂ a₁ := Int.toNat_of_nonneg hQ₂_a₁_nonneg
      have hm₁_le : m₁ ≤ M := by omega
      have hm₂_le : m₂ ≤ M := by omega
      let p₁ : α → ℤ × ℤ := fun a ↦ (U₀ a, U₁ a)
      let p₂ : α → ℤ × ℤ := fun a ↦ (U₂ a, U₃ a)
      let T₁ := Fq.image p₁
      let T₂ := Fq.image p₂
      have hT₁ : ∀ p ∈ T₁, p.1 ^ 2 + (d₁ : ℤ) * p.2 ^ 2 = (m₁ : ℤ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have ha_q := (Finset.mem_filter.mp ha).2
        have h1 : Q₁ a = Q₁ a₁ := (Prod.ext_iff.mp ha_q).1
        rw [hm₁_eq, ← h1]
      have hT₂ : ∀ p ∈ T₂, p.1 ^ 2 + (d₂ : ℤ) * p.2 ^ 2 = (m₂ : ℤ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have ha_q := (Finset.mem_filter.mp ha).2
        have h2 : Q₂ a = Q₂ a₁ := (Prod.ext_iff.mp ha_q).2
        rw [hm₂_eq, ← h2]
      have h_sub_prod : Fq.image (fun a ↦ (p₁ a, p₂ a)) ⊆ T₁ ×ˢ T₂ := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha⟩
      have h_inj_pair : Set.InjOn (fun a ↦ (p₁ a, p₂ a)) (Fq : Set α) := by
        intro a ha b hb hab
        have haS : a ∈ (S : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        have hbS : b ∈ (S : Set α) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1
        rcases Prod.ext_iff.mp hab with ⟨h1, h2⟩
        rcases Prod.ext_iff.mp h1 with ⟨h1a, h1b⟩
        rcases Prod.ext_iff.mp h2 with ⟨h2a, h2b⟩
        exact hinj haS hbS (Prod.ext h1a (Prod.ext h1b (Prod.ext h2a h2b)))
      have h_card_prod : Fq.card ≤ T₁.card * T₂.card := by
        rw [← Finset.card_image_of_injOn h_inj_pair, ← Finset.card_product]
        exact Finset.card_le_card h_sub_prod
      have h_card_r : (Fq.card : ℝ) ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := by
        exact_mod_cast h_card_prod
      have hB₁ := hbound d₁ M m₁ hd₁ hM hm₁_le T₁ hT₁
      have hB₂ := hbound d₂ M m₂ hd₂ hM hm₂_le T₂ hT₂
      calc (Fq.card : ℝ)
        _ ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := h_card_r
        _ ≤ (K₁ * (M : ℝ) ^ (ε / 3)) * (K₁ * (M : ℝ) ^ (ε / 3)) :=
            mul_le_mul hB₁ hB₂ (Nat.cast_nonneg _) (by positivity)
        _ = K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) := by ring
    have h_Fz_sum : (Fz.card : ℝ) =
        ∑ q ∈ T_outer, ((Fz.filter (fun a ↦ q_pair a = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image q_pair Fz
    have hM_rpow : (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) = (M : ℝ) ^ ε := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
      have hexp : ε / 3 + ε / 3 + ε / 3 = ε := by ring
      rw [hexp]
    calc (Fz.card : ℝ)
      _ = ∑ q ∈ T_outer, ((Fz.filter (fun a ↦ q_pair a = q)).card : ℝ) := h_Fz_sum
      _ ≤ ∑ _q ∈ T_outer, (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) :=
          Finset.sum_le_sum h_subfiber
      _ = (T_outer.card : ℝ) *
          (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K₁ * (M : ℝ) ^ (ε / 3)) *
          (K₁ * K₁ * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) :=
          mul_le_mul_of_nonneg_right h_outer_bound (by positivity)
      _ = K * ((M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3) * (M : ℝ) ^ (ε / 3)) := by
          dsimp [K]; ring
      _ = K * (M : ℝ) ^ ε := by rw [hM_rpow]
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image P, ((S.filter (fun a ↦ P a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image P S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image P, ((S.filter (fun a ↦ P a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image P, K * (M : ℝ) ^ ε := Finset.sum_le_sum h_fiber
    _ = ((S.image P).card : ℝ) * (K * (M : ℝ) ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = K * (M : ℝ) ^ ε * ((S.image P).card : ℝ) := by ring

/-- **30th Unconditional Fiber Reduction (Sum of Squares of Pairwise Sums of Squares)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_3^2)^2 + (a_1^2 + a_2^2)^2 = \frac{1}{2}(L_0(a)^2 + L_1(a)^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_squares_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (2 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h3, h1, h2⟩
    funext i
    fin_cases i
    · exact Fin.ext (Int.ofNat.inj h0)
    · exact Fin.ext (Int.ofNat.inj h1)
    · exact Fin.ext (Int.ofNat.inj h2)
    · exact Fin.ext (Int.ofNat.inj h3)
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) ^ 2 +
      (1 : ℤ) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) ^ 2 ≤ ((2 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
      sq_nonneg ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2)]
  have hbound := hmaster 1 1 1 (2 * n) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (by omega)
    S U₀ U₁ U₂ U₃ hinj hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
      ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]; ring
  rw [hf_eq] at hbound
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ ε = (2 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((2 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h2n_rpow]; ring

/-- **31st Unconditional Fiber Reduction (Sum of Squares of Pairwise Differences of Squares)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_3^2)^2 + (a_1^2 - a_2^2)^2 = \frac{1}{2}(L_2(a)^2 + L_3(a)^2)$ achieved on $S$
(including the diagonal fiber $a_0 = a_3, a_1 = a_2$ where $f(a) = 0$). -/
theorem card_four_fourth_powers_le_mul_diff_two_squares_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h30⟩ := card_four_fourth_powers_le_mul_sum_two_squares_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₃₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2
  have hbound := h30 n hn S hS
  let inv : ℤ → ℤ := fun z ↦ 2 * (n : ℤ) - z
  have hinj_inv : Function.Injective inv := fun x y hxy ↦ by dsimp [inv] at hxy; linarith
  have h_img_eq : S.image f = (S.image f₃₀).image inv := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, f₃₀, inv]
    rw [hn_z]; ring
  have hcard : (S.image f₃₀).card = (S.image f).card := by
    rw [h_img_eq, Finset.card_image_of_injective _ hinj_inv]
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₃₀).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hcard]

/-- **32nd Unconditional Fiber Reduction (Sum of Two Fourth Powers of Pairwise Sums)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_3)^4 + (a_1 + a_2)^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_fourth_powers_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ)) ^ 4 + ((a 1 : ℤ) + (a 2 : ℤ)) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (72 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) - (a 2 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    have ha0 : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have ha1 : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have ha2 : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have ha3 : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
    funext i
    fin_cases i
    · exact Fin.ext (Int.ofNat.inj ha0)
    · exact Fin.ext (Int.ofNat.inj ha1)
    · exact Fin.ext (Int.ofNat.inj ha2)
    · exact Fin.ext (Int.ofNat.inj ha3)
  let P : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (U₀ a ^ 2 + ((3 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
    ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((3 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2
  have hle : ∀ a ∈ S, P a ≤ ((72 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    dsimp [P, U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg (((a 0 : ℤ) - (a 3 : ℤ)) ^ 2),
      sq_nonneg ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
      sq_nonneg (((a 1 : ℤ) - (a 2 : ℤ)) ^ 2),
      sq_nonneg ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2)]
  have hbound := hmaster 3 3 1 (72 * n) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    (by omega) S U₀ U₁ U₂ U₃ hinj hle
  let aff : ℤ → ℤ := fun z ↦ 8 * (n : ℤ) + 8 * z
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_eq : S.image P = (S.image f).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [P, U₀, U₁, U₂, U₃, f, aff]
    rw [hn_z]; ring
  have hcard : (S.image P).card = (S.image f).card := by
    rw [h_img_eq, Finset.card_image_of_injective _ hinj_aff]
  have h72n_rpow : ((72 * n : ℕ) : ℝ) ^ ε = (72 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((72 * n : ℕ) : ℝ) ^ ε * ((S.image P).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [hcard, h72n_rpow]; dsimp [C]; ring

/-- **33rd Unconditional Fiber Reduction (Mixed Sum-Difference Fourth Powers)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_3)^4 + (a_1 - a_2)^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_sum_diff_fourth_powers_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ)) ^ 4 + ((a 1 : ℤ) - (a 2 : ℤ)) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (72 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) - (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    have ha0 : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have ha1 : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have ha2 : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have ha3 : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
    funext i
    fin_cases i
    · exact Fin.ext (Int.ofNat.inj ha0)
    · exact Fin.ext (Int.ofNat.inj ha1)
    · exact Fin.ext (Int.ofNat.inj ha2)
    · exact Fin.ext (Int.ofNat.inj ha3)
  let P : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (U₀ a ^ 2 + ((3 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
    ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((3 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2
  have hle : ∀ a ∈ S, P a ≤ ((72 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    dsimp [P, U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg (((a 0 : ℤ) - (a 3 : ℤ)) ^ 2),
      sq_nonneg ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
      sq_nonneg (((a 1 : ℤ) + (a 2 : ℤ)) ^ 2),
      sq_nonneg ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2)]
  have hbound := hmaster 3 3 1 (72 * n) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    (by omega) S U₀ U₁ U₂ U₃ hinj hle
  let aff : ℤ → ℤ := fun z ↦ 8 * (n : ℤ) + 8 * z
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_eq : S.image P = (S.image f).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [P, U₀, U₁, U₂, U₃, f, aff]
    rw [hn_z]; ring
  have hcard : (S.image P).card = (S.image f).card := by
    rw [h_img_eq, Finset.card_image_of_injective _ hinj_aff]
  have h72n_rpow : ((72 * n : ℕ) : ℝ) ^ ε = (72 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((72 * n : ℕ) : ℝ) ^ ε * ((S.image P).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [hcard, h72n_rpow]; dsimp [C]; ring

/-- **34th Unconditional Fiber Reduction (Pairwise Sum Map $(a_0 + a_3, a_1 + a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct pairs $(a_0 + a_3, a_1 + a_2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_pair_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ), (a 1 : ℤ) + (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h32⟩ := card_four_fourth_powers_le_mul_sum_fourth_powers_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₃₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ)) ^ 4 + ((a 1 : ℤ) + (a 2 : ℤ)) ^ 4
  have hbound := h32 n hn S hS
  let g : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 4 + p.2 ^ 4
  have h_img : S.image f₃₂ = (S.image f).image g := by
    rw [Finset.image_image]; rfl
  have h_le : ((S.image f₃₂).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₃₂).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **35th Unconditional Fiber Reduction (Pairwise Difference Map $(a_0 - a_1, a_2 - a_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct pairs $(a_0 - a_1, a_2 - a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_pair_diff_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ), (a 2 : ℤ) - (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hdiff4⟩ := card_four_fourth_powers_le_mul_diff_fourth_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + ((a 2 : ℤ) - (a 3 : ℤ)) ^ 4
  have hbound := hdiff4 n hn S hS
  let g : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 4 + p.2 ^ 4
  have h_img : S.image f₄ = (S.image f).image g := by
    rw [Finset.image_image]; rfl
  have h_le : ((S.image f₄).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₄).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **36th Unconditional Fiber Reduction (Single Pairwise-Sum Product $(a_0 + a_3)(a_1 + a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_3)(a_1 + a_2) = a_0 a_1 + a_2 a_3 + a_0 a_2 + a_1 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h34⟩ := card_four_fourth_powers_le_mul_pair_sum_image (ε / 2) (by positivity)
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le (ε / 2) (by positivity)
  let C : ℝ := C₁ * C₀ * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let π : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ), (a 1 : ℤ) + (a 2 : ℤ))
  let T := S.image π
  let prod_fn : ℤ × ℤ → ℤ := fun p ↦ p.1 * p.2
  have hT_props : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ ((2 * n : ℕ) : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    push_cast
    dsimp [π]
    refine ⟨by omega, by omega, ?_⟩
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ)),
      sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ)),
      sq_nonneg (((a 0 : ℤ) + (a 3 : ℤ)) - ((a 1 : ℤ) + (a 2 : ℤ)))]
  have hT_fiber : ∀ z ∈ T.image prod_fn,
      ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) ≤
        C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p₀, hp₀T, rfl⟩
    let Tz := T.filter (fun p ↦ prod_fn p = prod_fn p₀)
    obtain ⟨hp₀1, hp₀2, hp₀_le⟩ := hT_props p₀ hp₀T
    have hp₀_pos : 1 ≤ prod_fn p₀ := by dsimp [prod_fn]; nlinarith
    let m : ℕ := (prod_fn p₀).toNat
    have hm_eq : (m : ℤ) = prod_fn p₀ := Int.toNat_of_nonneg (by omega)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ 2 * n := by dsimp [prod_fn] at hm_eq; omega
    let fst_nat : ℤ × ℤ → ℕ := fun p ↦ p.1.toNat
    have h_sub_div : Tz.image fst_nat ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      obtain ⟨hpT, hp_eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2, _⟩ := hT_props p hpT
      let u : ℕ := p.1.toNat
      let v : ℕ := p.2.toNat
      have hu_z : (u : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
      have hv_z : (v : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
      have hmul_z : (u : ℤ) * (v : ℤ) = (m : ℤ) := by
        rw [hu_z, hv_z, hm_eq, ← hp_eq]
      have hmul_n : u * v = m := by exact_mod_cast hmul_z
      exact Nat.mem_divisors.mpr ⟨⟨v, hmul_n.symm⟩, by omega⟩
    have h_inj_fst : Set.InjOn fst_nat (Tz : Set (ℤ × ℤ)) := by
      intro p hp q hq hpq
      obtain ⟨hpT, hp_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hqT, hq_eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hp1, _, _⟩ := hT_props p hpT
      obtain ⟨hq1, _, _⟩ := hT_props q hqT
      have h1 : p.1 = q.1 := by
        have hp_z : (fst_nat p : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
        have hq_z : (fst_nat q : ℤ) = q.1 := Int.toNat_of_nonneg (by omega)
        rw [← hp_z, ← hq_z, hpq]
      have h2 : p.2 = q.2 := by
        apply mul_left_cancel₀ (by omega : p.1 ≠ 0)
        calc p.1 * p.2 = prod_fn p₀ := hp_eq
          _ = q.1 * q.2 := hq_eq.symm
          _ = p.1 * q.2 := by rw [h1]
      exact Prod.ext h1 h2
    have h_card_nat : Tz.card ≤ m.divisors.card := by
      rw [← Finset.card_image_of_injOn h_inj_fst]
      exact Finset.card_le_card h_sub_div
    have h_card_r : (Tz.card : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast h_card_nat
    have h_d := hdiv m (2 * n) hm_pos hm_le
    linarith
  have hT_sum : (T.card : ℝ) =
      ∑ z ∈ T.image prod_fn, ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image prod_fn T
  have hT_bound : (T.card : ℝ) ≤
      C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
    have h_img_eq : T.image prod_fn = S.image f := by
      dsimp [T]; rw [Finset.image_image]; rfl
    calc (T.card : ℝ)
      _ = ∑ z ∈ T.image prod_fn, ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) := hT_sum
      _ ≤ ∑ _z ∈ T.image prod_fn, C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) :=
          Finset.sum_le_sum hT_fiber
      _ = ((T.image prod_fn).card : ℝ) * (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
          rw [h_img_eq]; ring
  have hS_bound : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := h34 n hn S hS
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := hS_bound
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) *
        (C₀ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_bound (by positivity)
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **37th Unconditional Fiber Reduction (Sum of Squares of Pairwise Sums $(a_0 + a_3)^2 + (a_1 + a_2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_3)^2 + (a_1 + a_2)^2 = a_0^2 + a_1^2 + a_2^2 + a_3^2 + 2(a_0 a_3 + a_1 a_2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_pair_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ)) ^ 2 + ((a 1 : ℤ) + (a 2 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h34⟩ := card_four_fourth_powers_le_mul_pair_sum_image (ε / 2) (by positivity)
  obtain ⟨K₁, hK₁, hbound⟩ := card_binary_quad_int_le_rpow_of_le (ε / 2) (by positivity)
  let C : ℝ := C₁ * K₁ * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let π : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ), (a 1 : ℤ) + (a 2 : ℤ))
  let T := S.image π
  let sq_fn : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  have hT_le : ∀ p ∈ T, 0 ≤ sq_fn p ∧ sq_fn p ≤ ((2 * n : ℕ) : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    push_cast
    dsimp [sq_fn, π]
    refine ⟨by positivity, ?_⟩
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ)), sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ))]
  have hT_fiber : ∀ z ∈ T.image sq_fn,
      ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) ≤
        K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p₀, hp₀T, rfl⟩
    let Tz := T.filter (fun p ↦ sq_fn p = sq_fn p₀)
    obtain ⟨hp₀_nonneg, hp₀_le⟩ := hT_le p₀ hp₀T
    let m : ℕ := (sq_fn p₀).toNat
    have hm_eq : (m : ℤ) = sq_fn p₀ := Int.toNat_of_nonneg hp₀_nonneg
    have hm_le : m ≤ 2 * n := by omega
    have hTz_eq : ∀ p ∈ Tz, p.1 ^ 2 + ((1 : ℕ) : ℤ) * p.2 ^ 2 = (m : ℤ) := by
      intro p hp
      have hp_eq := (Finset.mem_filter.mp hp).2
      dsimp [sq_fn] at hp_eq
      rw [hm_eq]; dsimp [sq_fn]; linarith
    exact hbound 1 (2 * n) m (Or.inl rfl) (by omega) hm_le Tz hTz_eq
  have hT_sum : (T.card : ℝ) =
      ∑ z ∈ T.image sq_fn, ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image sq_fn T
  have hT_bound : (T.card : ℝ) ≤
      K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
    have h_img_eq : T.image sq_fn = S.image f := by
      dsimp [T]; rw [Finset.image_image]; rfl
    calc (T.card : ℝ)
      _ = ∑ z ∈ T.image sq_fn, ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) := hT_sum
      _ ≤ ∑ _z ∈ T.image sq_fn, K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) :=
          Finset.sum_le_sum hT_fiber
      _ = ((T.image sq_fn).card : ℝ) * (K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
          rw [h_img_eq]; ring
  have hS_bound : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := h34 n hn S hS
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := hS_bound
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) *
        (K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_bound (by positivity)
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **38th Unconditional Fiber Reduction (Sum of Squares of Pairwise Differences $(a_0 - a_1)^2 + (a_2 - a_3)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^2 + (a_2 - a_3)^2 = a_0^2 + a_1^2 + a_2^2 + a_3^2 - 2(a_0 a_1 + a_2 a_3)$
achieved on $S$ (including the diagonal fiber $a_0 = a_1, a_2 = a_3$ where $f(a) = 0$). -/
theorem card_four_fourth_powers_le_mul_pair_diff_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 + ((a 2 : ℤ) - (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h35⟩ := card_four_fourth_powers_le_mul_pair_diff_image (ε / 2) (by positivity)
  obtain ⟨K₁, hK₁, hbound⟩ := card_binary_quad_int_le_rpow_of_le (ε / 2) (by positivity)
  let C : ℝ := C₁ * K₁ * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let π : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) - (a 1 : ℤ), (a 2 : ℤ) - (a 3 : ℤ))
  let T := S.image π
  let sq_fn : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 2 + p.2 ^ 2
  have hT_le : ∀ p ∈ T, 0 ≤ sq_fn p ∧ sq_fn p ≤ ((2 * n : ℕ) : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    push_cast
    dsimp [sq_fn, π]
    refine ⟨by positivity, ?_⟩
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) + (a 1 : ℤ)), sq_nonneg ((a 2 : ℤ) + (a 3 : ℤ))]
  have hT_fiber : ∀ z ∈ T.image sq_fn,
      ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) ≤
        K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p₀, hp₀T, rfl⟩
    let Tz := T.filter (fun p ↦ sq_fn p = sq_fn p₀)
    obtain ⟨hp₀_nonneg, hp₀_le⟩ := hT_le p₀ hp₀T
    let m : ℕ := (sq_fn p₀).toNat
    have hm_eq : (m : ℤ) = sq_fn p₀ := Int.toNat_of_nonneg hp₀_nonneg
    have hm_le : m ≤ 2 * n := by omega
    have hTz_eq : ∀ p ∈ Tz, p.1 ^ 2 + ((1 : ℕ) : ℤ) * p.2 ^ 2 = (m : ℤ) := by
      intro p hp
      have hp_eq := (Finset.mem_filter.mp hp).2
      dsimp [sq_fn] at hp_eq
      rw [hm_eq]; dsimp [sq_fn]; linarith
    exact hbound 1 (2 * n) m (Or.inl rfl) (by omega) hm_le Tz hTz_eq
  have hT_sum : (T.card : ℝ) =
      ∑ z ∈ T.image sq_fn, ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image sq_fn T
  have hT_bound : (T.card : ℝ) ≤
      K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
    have h_img_eq : T.image sq_fn = S.image f := by
      dsimp [T]; rw [Finset.image_image]; rfl
    calc (T.card : ℝ)
      _ = ∑ z ∈ T.image sq_fn, ((T.filter (fun p ↦ sq_fn p = z)).card : ℝ) := hT_sum
      _ ≤ ∑ _z ∈ T.image sq_fn, K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) :=
          Finset.sum_le_sum hT_fiber
      _ = ((T.image sq_fn).card : ℝ) * (K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := by
          rw [h_img_eq]; ring
  have hS_bound : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := h35 n hn S hS
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * (T.card : ℝ) := hS_bound
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) *
        (K₁ * ((2 * n : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_bound (by positivity)
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **39th Unconditional Fiber Reduction (Ferrari Resolvent Pair-Product Triple $(S_1, S_2, S_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct triples
$(a_0 a_3 + a_1 a_2, a_0 a_1 + a_2 a_3, a_0 a_2 + a_1 a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_ferrari_triple_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ),
         (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ),
         (a 0 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h36⟩ := card_four_fourth_powers_le_mul_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₃₆ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
  have hbound := h36 n hn S hS
  let g : ℤ × ℤ × ℤ → ℤ := fun t ↦ t.2.1 + t.2.2
  have h_img : S.image f₃₆ = (S.image f).image g := by
    rw [Finset.image_image]
    congr 1; funext a; dsimp [f₃₆, f, g]; ring
  have h_le : ((S.image f₃₆).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₃₆).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **40th Unconditional Fiber Reduction (Pairwise-Sum Product Triple $(P_1, P_2, P_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct triples
$((a_0 + a_3)(a_1 + a_2), (a_0 + a_1)(a_2 + a_3), (a_0 + a_2)(a_1 + a_3))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_pair_sum_prod_triple_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦
        (((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ)),
         ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ)),
         ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h36⟩ := card_four_fourth_powers_le_mul_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₃₆ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
  have hbound := h36 n hn S hS
  let g : ℤ × ℤ × ℤ → ℤ := fun t ↦ t.1
  have h_img : S.image f₃₆ = (S.image f).image g := by
    rw [Finset.image_image]; rfl
  have h_le : ((S.image f₃₆).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₃₆).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **Heron-Brahmagupta and Hurwitz Symmetric Product Identities**:
1. $H_+(a) = (a_0 + a_1 + a_2 + a_3)(a_0 - a_1 - a_2 + a_3)(a_0 + a_1 - a_2 - a_3)(a_0 - a_1 + a_2 - a_3)
   = 2 s_4 - s_2^2 + 8 e_4$.
2. $H_-(a) = (-a_0 + a_1 + a_2 + a_3)(a_0 - a_1 + a_2 + a_3)(a_0 + a_1 - a_2 + a_3)(a_0 + a_1 + a_2 - a_3)
   = s_2^2 - 2 s_4 + 8 e_4$.
3. $H_+(a)^2 + H_-(a)^2 = 2((s_2^2 - 2 s_4)^2 + 64 e_4^2)$.
4. $\prod_{0 \le i < j \le 3} (a_i + a_j) = e_1 e_2 e_3 - e_1^2 e_4 - e_3^2$. -/
theorem heron_brahmagupta_and_hurwitz_identities (a₀ a₁ a₂ a₃ : ℤ) :
    let s₂ := a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2
    let s₄ := a₀ ^ 4 + a₁ ^ 4 + a₂ ^ 4 + a₃ ^ 4
    let e₁ := a₀ + a₁ + a₂ + a₃
    let e₂ := a₀ * a₁ + a₀ * a₂ + a₀ * a₃ + a₁ * a₂ + a₁ * a₃ + a₂ * a₃
    let e₃ := a₀ * a₁ * a₂ + a₀ * a₁ * a₃ + a₀ * a₂ * a₃ + a₁ * a₂ * a₃
    let e₄ := a₀ * a₁ * a₂ * a₃
    let H_plus := (a₀ + a₁ + a₂ + a₃) * (a₀ - a₁ - a₂ + a₃) *
      (a₀ + a₁ - a₂ - a₃) * (a₀ - a₁ + a₂ - a₃)
    let H_minus := (-a₀ + a₁ + a₂ + a₃) * (a₀ - a₁ + a₂ + a₃) *
      (a₀ + a₁ - a₂ + a₃) * (a₀ + a₁ + a₂ - a₃)
    H_plus = 2 * s₄ - s₂ ^ 2 + 8 * e₄ ∧
    H_minus = s₂ ^ 2 - 2 * s₄ + 8 * e₄ ∧
    H_plus ^ 2 + H_minus ^ 2 = 2 * ((s₂ ^ 2 - 2 * s₄) ^ 2 + 64 * e₄ ^ 2) ∧
    (a₀ + a₁) * (a₀ + a₂) * (a₀ + a₃) * (a₁ + a₂) * (a₁ + a₃) * (a₂ + a₃) =
      e₁ * e₂ * e₃ - e₁ ^ 2 * e₄ - e₃ ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Meta-Theorem A (Binary-Quadratic Norm Absorption Principle)**:
Whenever a map $B : \alpha \to \mathbb{Z}$ satisfies a subset fiber bound
$\forall F \subseteq S, |F| \le C_B |F.\text{image } B|$, then for ANY function $A : \alpha \to \mathbb{Z}$
and any $d \in \{1, 2, 3\}$ with $A(a)^2 + d B(a)^2 \le M$ on $S$, the combined norm
$f(a) = A(a)^2 + d B(a)^2$ satisfies $|S| \le C_B K M^\delta |S.\text{image } f|$. -/
theorem card_le_mul_sq_add_norm_image_of_subset_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (d M : ℕ)
      (_hd : d = 1 ∨ d = 2 ∨ d = 3) (_hM : 1 ≤ M)
      (S : Finset α) (A B : α → ℤ) (C_B : ℝ) (_hCB : 0 ≤ C_B)
      (_hB : ∀ F ⊆ S, (F.card : ℝ) ≤ C_B * ((F.image B).card : ℝ))
      (_hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ A a ^ 2 + (d : ℤ) * B a ^ 2
      (S.card : ℝ) ≤ C_B * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := card_binary_quad_int_le_rpow_of_le δ hδ
  refine ⟨K, hK, fun {α} _ d M hd hM S A B C_B hCB hB hle ↦ ?_⟩
  intro f
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl | rfl <;> omega
  have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
  have hf_nonneg : ∀ a, 0 ≤ f a := fun a ↦ by
    dsimp [f]; nlinarith [sq_nonneg (A a), sq_nonneg (B a)]
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ C_B * K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hFz_sub : Fz ⊆ S := Finset.filter_subset _ _
    have hFz_B : (Fz.card : ℝ) ≤ C_B * ((Fz.image B).card : ℝ) := hB Fz hFz_sub
    have hf_a₀_nonneg : 0 ≤ f a₀ := hf_nonneg a₀
    have hf_a₀_le : f a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg hf_a₀_nonneg
    have hm_le : m ≤ M := by omega
    let pair_fn : α → ℤ × ℤ := fun a ↦ (A a, B a)
    let Tz := Fz.image pair_fn
    have hTz_eq : ∀ p ∈ Tz, p.1 ^ 2 + (d : ℤ) * p.2 ^ 2 = (m : ℤ) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      have ha_eq := (Finset.mem_filter.mp ha).2
      rw [hm_eq, ← ha_eq]
    have hTz_bound : (Tz.card : ℝ) ≤ K * (M : ℝ) ^ δ :=
      hbound d M m hd hM hm_le Tz hTz_eq
    have hB_le_Tz : ((Fz.image B).card : ℝ) ≤ (Tz.card : ℝ) := by
      have h_img : Fz.image B = Tz.image Prod.snd := by
        dsimp [Tz]; rw [Finset.image_image]; rfl
      rw [h_img]
      exact_mod_cast Finset.card_image_le
    calc (Fz.card : ℝ)
      _ ≤ C_B * ((Fz.image B).card : ℝ) := hFz_B
      _ ≤ C_B * (Tz.card : ℝ) := mul_le_mul_of_nonneg_left hB_le_Tz hCB
      _ ≤ C_B * (K * (M : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hTz_bound hCB
      _ = C_B * K * (M : ℝ) ^ δ := by ring
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, C_B * K * (M : ℝ) ^ δ := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (C_B * K * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_B * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **Meta-Theorem B (Positive Product Absorption Principle)**:
Whenever a map $B : \alpha \to \mathbb{Z}$ satisfies a subset fiber bound
$\forall F \subseteq S, |F| \le C_B |F.\text{image } B|$, then for ANY function $A : \alpha \to \mathbb{Z}$
with $1 \le A(a)$, $1 \le B(a)$, and $A(a) B(a) \le M$ on $S$, the product $f(a) = A(a) B(a)$
satisfies $|S| \le C_B K M^\delta |S.\text{image } f|$. -/
theorem card_le_mul_prod_image_of_subset_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M)
      (S : Finset α) (A B : α → ℤ) (C_B : ℝ) (_hCB : 0 ≤ C_B)
      (_hB : ∀ F ⊆ S, (F.card : ℝ) ≤ C_B * ((F.image B).card : ℝ))
      (_hpos : ∀ a ∈ S, 1 ≤ A a ∧ 1 ≤ B a)
      (_hle : ∀ a ∈ S, A a * B a ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ A a * B a
      (S.card : ℝ) ≤ C_B * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le δ hδ
  refine ⟨C₀, hC₀, fun {α} _ M hM S A B C_B hCB hB hpos hle ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ C_B * C₀ * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hFz_sub : Fz ⊆ S := Finset.filter_subset _ _
    have hFz_B : (Fz.card : ℝ) ≤ C_B * ((Fz.image B).card : ℝ) := hB Fz hFz_sub
    obtain ⟨hA₀, hB₀⟩ := hpos a₀ ha₀S
    have hf₀_pos : 1 ≤ f a₀ := by dsimp [f]; nlinarith
    have hf₀_le : f a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg (by omega)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ M := by omega
    let to_nat : ℤ → ℕ := Int.toNat
    have h_sub_div : (Fz.image B).image to_nat ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨a, haFz, rfl⟩
      obtain ⟨haS, ha_eq⟩ := Finset.mem_filter.mp haFz
      obtain ⟨hAa, hBa⟩ := hpos a haS
      let u : ℕ := (A a).toNat
      let v : ℕ := (B a).toNat
      have hu_z : (u : ℤ) = A a := Int.toNat_of_nonneg (by omega)
      have hv_z : (v : ℤ) = B a := Int.toNat_of_nonneg (by omega)
      have hmul_z : (v : ℤ) * (u : ℤ) = (m : ℤ) := by
        rw [hu_z, hv_z, mul_comm, hm_eq, ← ha_eq]
      have hmul_n : v * u = m := by exact_mod_cast hmul_z
      exact Nat.mem_divisors.mpr ⟨⟨u, hmul_n.symm⟩, by omega⟩
    have h_inj_nat : Set.InjOn to_nat (Fz.image B : Set ℤ) := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a₁, ha₁Fz, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨a₂, ha₂Fz, rfl⟩
      have h1 : 1 ≤ B a₁ := (hpos a₁ (Finset.mem_filter.mp ha₁Fz).1).2
      have h2 : 1 ≤ B a₂ := (hpos a₂ (Finset.mem_filter.mp ha₂Fz).1).2
      have hx_z : (to_nat (B a₁) : ℤ) = B a₁ := Int.toNat_of_nonneg (by omega)
      have hy_z : (to_nat (B a₂) : ℤ) = B a₂ := Int.toNat_of_nonneg (by omega)
      rw [← hx_z, ← hy_z, hxy]
    have hB_card_nat : (Fz.image B).card ≤ m.divisors.card := by
      rw [← Finset.card_image_of_injOn h_inj_nat]
      exact Finset.card_le_card h_sub_div
    have hB_card_r : ((Fz.image B).card : ℝ) ≤ C₀ * (M : ℝ) ^ δ := by
      have h_r : ((Fz.image B).card : ℝ) ≤ (m.divisors.card : ℝ) := by exact_mod_cast hB_card_nat
      have h_d := hdiv m M hm_pos hm_le
      linarith
    calc (Fz.card : ℝ)
      _ ≤ C_B * ((Fz.image B).card : ℝ) := hFz_B
      _ ≤ C_B * (C₀ * (M : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hB_card_r hCB
      _ = C_B * C₀ * (M : ℝ) ^ δ := by ring
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, C_B * C₀ * (M : ℝ) ^ δ := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (C_B * C₀ * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_B * C₀ * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **41st Unconditional Fiber Reduction (Four-Variable Product $e_4(a) = a_0 a_1 a_2 a_3$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of $e_4(a) = a_0 a_1 a_2 a_3$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_four_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hdiv4⟩ := card_four_linear_prod_fiber_le_rpow ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    funext i; fin_cases i
    · exact Fin.ext (Int.ofNat.inj h0)
    · exact Fin.ext (Int.ofNat.inj h1)
    · exact Fin.ext (Int.ofNat.inj h2)
    · exact Fin.ext (Int.ofNat.inj h3)
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ K * (n : ℝ) ^ ε := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    obtain ⟨hpos₀, hs₀⟩ := hS a₀ ha₀S
    rw [Fin.sum_univ_four] at hs₀
    have hn_z : (n : ℤ) = (a₀ 0 : ℤ) ^ 4 + (a₀ 1 : ℤ) ^ 4 + (a₀ 2 : ℤ) ^ 4 + (a₀ 3 : ℤ) ^ 4 := by
      exact_mod_cast hs₀.symm
    have h0 : (1 : ℤ) ≤ (a₀ 0 : ℤ) := by exact_mod_cast hpos₀ 0
    have h1 : (1 : ℤ) ≤ (a₀ 1 : ℤ) := by exact_mod_cast hpos₀ 1
    have h2 : (1 : ℤ) ≤ (a₀ 2 : ℤ) := by exact_mod_cast hpos₀ 2
    have h3 : (1 : ℤ) ≤ (a₀ 3 : ℤ) := by exact_mod_cast hpos₀ 3
    have hf₀_pos : 1 ≤ f a₀ := by
      dsimp [f]
      have h01 : 1 ≤ (a₀ 0 : ℤ) * (a₀ 1 : ℤ) := by nlinarith
      have h23 : 1 ≤ (a₀ 2 : ℤ) * (a₀ 3 : ℤ) := by nlinarith
      nlinarith
    have hf₀_le : f a₀ ≤ (n : ℤ) := by
      dsimp [f]; rw [hn_z]
      nlinarith [sq_nonneg ((a₀ 0 : ℤ) ^ 2 - (a₀ 1 : ℤ) ^ 2),
        sq_nonneg ((a₀ 2 : ℤ) ^ 2 - (a₀ 3 : ℤ) ^ 2),
        sq_nonneg ((a₀ 0 : ℤ) * (a₀ 1 : ℤ) - (a₀ 2 : ℤ) * (a₀ 3 : ℤ))]
    have hz_ne : f a₀ ≠ 0 := by omega
    have hz_abs_le : (f a₀).natAbs ≤ n := by omega
    have hinj_Fz : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a))
        (Fz : Set (Fin 4 → Fin (n + 1))) :=
      hinj_S.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    exact hdiv4 n hn (f a₀) hz_ne hz_abs_le Fz L₁ L₂ L₃ L₄ hinj_Fz
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, K * (n : ℝ) ^ ε := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (K * (n : ℝ) ^ ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = K * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by ring

/-- **42nd Unconditional Fiber Reduction (Heron-Brahmagupta Symmetric Norm $H_+(a)^2 + H_-(a)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0^2 + a_1^2 + a_2^2 + a_3^2)^2 - 2(a_0^4 + a_1^4 + a_2^4 + a_3^4))^2 + 64(a_0 a_1 a_2 a_3)^2
= \frac{1}{2}(H_+(a)^2 + H_-(a)^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_heron_brahmagupta_norm_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 -
          2 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)) ^ 2 +
        64 * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h41⟩ := card_four_fourth_powers_le_mul_prod_four_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 8) (by positivity)
  let C : ℝ := C₁ * K * (68 : ℝ) ^ (ε / 8)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 -
      2 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  let e₄_fn : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 8 * e₄_fn a
  have hB_sub : ∀ F ⊆ S, (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    have hF := h41 n hn F (fun a ha ↦ hS a (hFS ha))
    have hinj8 : Function.Injective (fun z : ℤ ↦ 8 * z) := fun x y hxy ↦ by linarith
    have h_img : F.image B = (F.image e₄_fn).image (fun z : ℤ ↦ 8 * z) := by
      rw [Finset.image_image]; rfl
    have hcard : (F.image B).card = (F.image e₄_fn).card := by
      rw [h_img, Finset.card_image_of_injective _ hinj8]
    rw [hcard]; exact hF
  have hle : ∀ a ∈ S, A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2 ≤ ((68 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have he4_nonneg : 0 ≤ e₄_fn a := by dsimp [e₄_fn]; positivity
    have he4_le : e₄_fn a ≤ (n : ℤ) := by
      dsimp [e₄_fn]; rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2),
        sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
        sq_nonneg ((a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ))]
    let s₂_a : ℤ := (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
    have hs₂_nonneg : 0 ≤ s₂_a := by dsimp [s₂_a]; positivity
    have hs₂_le : s₂_a ≤ (n : ℤ) := by dsimp [s₂_a]; linarith
    have hs₂_sq_nonneg : 0 ≤ s₂_a ^ 2 := sq_nonneg s₂_a
    have hs₂_sq_le : s₂_a ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    have hA_eq : A a = s₂_a ^ 2 - 2 * (n : ℤ) := by
      dsimp [A, s₂_a]; rw [← hn_z]
    have h_n_ge1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h_n_le_sq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
    have hA_lower : -2 * (n : ℤ) ^ 2 ≤ A a := by rw [hA_eq]; linarith
    have hA_upper : A a ≤ 2 * (n : ℤ) ^ 2 := by rw [hA_eq]; linarith
    have hA_sq_le : A a ^ 2 ≤ 4 * (n : ℤ) ^ 4 := by
      have h_prod : 0 ≤ (2 * (n : ℤ) ^ 2 - A a) * (A a + 2 * (n : ℤ) ^ 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h_n2_le_n4 : (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((n : ℤ) ^ 2 - 1)]
    have hB_sq_le : B a ^ 2 ≤ 64 * (n : ℤ) ^ 4 := by
      dsimp [B]; nlinarith
    push_cast
    linarith
  have hM_pos : 1 ≤ 68 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hbound := hmeta 1 (68 * n ^ 4) (Or.inl rfl) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  have hf_eq : (fun a ↦ A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2) = f := by
    funext a; dsimp [A, B, e₄_fn, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((68 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) =
      (68 : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 8) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((68 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **43rd Unconditional Fiber Reduction ($S_4$-Symmetric Hurwitz Determinant $\prod_{i<j}(a_i + a_j)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)(a_0 + a_2)(a_0 + a_3)(a_1 + a_2)(a_1 + a_3)(a_2 + a_3)
= e_1 e_2 e_3 - e_1^2 e_4 - e_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_hurwitz_unsquared_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 0 : ℤ) + (a 3 : ℤ)) *
        ((a 1 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h36⟩ := card_four_fourth_powers_le_mul_pair_sum_prod_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 6) (by positivity)
  let C : ℝ := C₁ * K * (8 : ℝ) ^ (ε / 6)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ))
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
  have hB_sub : ∀ F ⊆ S, (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
    fun F hFS ↦ h36 n hn F (fun a ha ↦ hS a (hFS ha))
  have hpos : ∀ a ∈ S, 1 ≤ A a ∧ 1 ≤ B a := by
    intro a ha
    have hpos_a := (hS a ha).1
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos_a 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos_a 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos_a 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos_a 3
    dsimp [A, B]
    refine ⟨?_, by nlinarith⟩
    have hp1 : 1 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ)) := by nlinarith
    have hp2 : 1 ≤ ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) := by nlinarith
    nlinarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((8 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos_a, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos_a 0
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos_a 1
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos_a 2
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos_a 3
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hp1_nonneg : 0 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ)) := by positivity
    have hp2_nonneg : 0 ≤ ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) := by positivity
    have hp3_nonneg : 0 ≤ ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ)) := by positivity
    have hp1_le : ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ)) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ)), sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ)),
        sq_nonneg (((a 0 : ℤ) + (a 1 : ℤ)) - ((a 2 : ℤ) + (a 3 : ℤ)))]
    have hp2_le : ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) - (a 2 : ℤ)), sq_nonneg ((a 1 : ℤ) - (a 3 : ℤ)),
        sq_nonneg (((a 0 : ℤ) + (a 2 : ℤ)) - ((a 1 : ℤ) + (a 3 : ℤ)))]
    have hp3_le : ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ)) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ)), sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ)),
        sq_nonneg (((a 0 : ℤ) + (a 3 : ℤ)) - ((a 1 : ℤ) + (a 2 : ℤ)))]
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 2 := by
      dsimp [A]
      have h_mul := mul_le_mul hp1_le hp2_le hp2_nonneg (by positivity)
      linarith
    have hA_nonneg : 0 ≤ A a := by dsimp [A]; positivity
    have hAB_le : A a * B a ≤ (4 * (n : ℤ) ^ 2) * (2 * (n : ℤ)) :=
      mul_le_mul hA_le hp3_le hp3_nonneg (by positivity)
    push_cast
    linarith
  have hM_pos : 1 ≤ 8 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    omega
  have hbound := hmeta (8 * n ^ 3) hM_pos S A B (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity)
    hB_sub hpos hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((8 * n ^ 3 : ℕ) : ℝ) ^ (ε / 6) =
      (8 : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 6) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((8 * n ^ 3 : ℕ) : ℝ) ^ (ε / 6) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **44th Unconditional Fiber Reduction ($S_4$-Symmetric Squared Hurwitz Determinant $\prod_{i<j}(a_i^2 + a_j^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \prod_{0 \le i < j \le 3} (a_i^2 + a_j^2) = E_1 E_2 E_3 - E_1^2 E_4 - E_3^2$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_hurwitz_squared_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h21⟩ := card_four_fourth_powers_le_mul_prod_two_squares_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 6) (by positivity)
  let C : ℝ := C₁ * K * (8 : ℝ) ^ (ε / 6)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  have hB_sub : ∀ F ⊆ S, (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
    fun F hFS ↦ h21 n hn F (fun a ha ↦ hS a (hFS ha))
  have hpos : ∀ a ∈ S, 1 ≤ A a ∧ 1 ≤ B a := by
    intro a ha
    have hpos_a := (hS a ha).1
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos_a 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos_a 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos_a 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos_a 3
    have h02 : 1 ≤ (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 := by nlinarith
    have h13 : 1 ≤ (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 := by nlinarith
    have h03 : 1 ≤ (a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 := by nlinarith
    have h12 : 1 ≤ (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 := by nlinarith
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 := by nlinarith
    have h23 : 1 ≤ (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 := by nlinarith
    dsimp [A, B]
    have hp1 : 1 ≤ ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) := by nlinarith
    have hp2 : 1 ≤ ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hle : ∀ a ∈ S, A a * B a ≤ ((8 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have hp1_nonneg : 0 ≤ ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) := by
      positivity
    have hp2_nonneg : 0 ≤ ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) := by
      positivity
    have hp3_nonneg : 0 ≤ ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) := by
      positivity
    have hp1_le : ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2),
        sq_nonneg ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
        sq_nonneg (((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) - ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2))]
    have hp2_le : ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
        sq_nonneg ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2),
        sq_nonneg (((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) - ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2))]
    have hp3_le : ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ≤ 2 * (n : ℤ) := by
      rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2),
        sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2),
        sq_nonneg (((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) - ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2))]
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 2 := by
      dsimp [A]
      have h_mul := mul_le_mul hp1_le hp2_le hp2_nonneg (by positivity)
      linarith
    have hAB_le : A a * B a ≤ (4 * (n : ℤ) ^ 2) * (2 * (n : ℤ)) :=
      mul_le_mul hA_le hp3_le hp3_nonneg (by positivity)
    push_cast
    linarith
  have hM_pos : 1 ≤ 8 * n ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
    omega
  have hbound := hmeta (8 * n ^ 3) hM_pos S A B (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity)
    hB_sub hpos hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((8 * n ^ 3 : ℕ) : ℝ) ^ (ε / 6) =
      (8 : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 6) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((8 * n ^ 3 : ℕ) : ℝ) ^ (ε / 6) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **45th Unconditional Fiber Reduction ($S_4$-Symmetric Product of All Six Biquadrate Sums $\prod_{i<j}(a_i^4 + a_j^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \prod_{0 \le i < j \le 3} (a_i^4 + a_j^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_all_biquadrate_sums_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h24⟩ := card_four_fourth_powers_le_mul_prod_biquadrate_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 12) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hB_sub : ∀ F ⊆ S, (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
    fun F hFS ↦ h24 n hn F (fun a ha ↦ hS a (hFS ha))
  have hpos : ∀ a ∈ S, 1 ≤ A a ∧ 1 ≤ B a := by
    intro a ha
    have hpos_a := (hS a ha).1
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hpos_a 0)
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hpos_a 1)
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hpos_a 2)
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hpos_a 3)
    dsimp [A, B]
    have hp1 : 1 ≤ ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by nlinarith
    have hp2 : 1 ≤ ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) := by nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 6 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨_, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have hp1_nonneg : 0 ≤ ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by
      positivity
    have hp2_nonneg : 0 ≤ ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) := by
      positivity
    have hp3_nonneg : 0 ≤ ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by
      positivity
    have hp1_le : ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ≤ (n : ℤ) ^ 2 := by
      rw [hn_z]
      nlinarith [sq_nonneg (((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) - ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4))]
    have hp2_le : ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ≤ (n : ℤ) ^ 2 := by
      rw [hn_z]
      nlinarith [sq_nonneg (((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) - ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4))]
    have hp3_le : ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ≤ (n : ℤ) ^ 2 := by
      rw [hn_z]
      nlinarith [sq_nonneg (((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) - ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4))]
    have hA_le : A a ≤ (n : ℤ) ^ 4 := by
      dsimp [A]
      have h_mul := mul_le_mul hp1_le hp2_le hp2_nonneg (by positivity)
      linarith
    have hAB_le : A a * B a ≤ (n : ℤ) ^ 4 * (n : ℤ) ^ 2 :=
      mul_le_mul hA_le hp3_le hp3_nonneg (by positivity)
    push_cast
    linarith
  have hM_pos : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
  have hbound := hmeta (n ^ 6) hM_pos S A B (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity)
    hB_sub hpos hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((n ^ 6 : ℕ) : ℝ) ^ (ε / 12) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 12) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 6 : ℕ) : ℝ) ^ (ε / 12) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **Meta-Theorem C (Three-Square-Difference Absorption Principle)**:
Whenever a map $B : \alpha \to \mathbb{Z}$ satisfies a subset fiber bound
$\forall F \subseteq S, |F| \le C_B |F.\text{image } B|$, then for ANY two functions
$A_1, A_2 : \alpha \to \mathbb{Z}$ such that
$1 \le (B(a)^2 - A_1(a)^2)^2 + (A_1(a)^2 - A_2(a)^2)^2 + (A_2(a)^2 - B(a)^2)^2 \le M$ on $S$,
the three-square-difference form
$f(a) = (B(a)^2 - A_1(a)^2)^2 + (A_1(a)^2 - A_2(a)^2)^2 + (A_2(a)^2 - B(a)^2)^2$
satisfies $|S| \le C_B K M^\delta |S.\text{image } f|$. -/
theorem card_le_mul_three_sq_diff_image_of_subset_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M)
      (S : Finset α) (B A₁ A₂ : α → ℤ) (C_B : ℝ) (_hCB : 0 ≤ C_B)
      (_hB : ∀ F ⊆ S, (F.card : ℝ) ≤ C_B * ((F.image B).card : ℝ))
      (_hpos : ∀ a ∈ S,
        1 ≤ (B a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B a ^ 2) ^ 2)
      (_hle : ∀ a ∈ S,
        (B a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B a ^ 2) ^ 2 ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦
        (B a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B a ^ 2) ^ 2
      (S.card : ℝ) ≤ C_B * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hbound⟩ := card_three_sq_diff_pos_fiber_le_rpow δ hδ
  refine ⟨K, hK, fun {α} _ M hM S B A₁ A₂ C_B hCB hB hpos hle ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ C_B * K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hFz_sub : Fz ⊆ S := Finset.filter_subset _ _
    have hFz_B : (Fz.card : ℝ) ≤ C_B * ((Fz.image B).card : ℝ) := hB Fz hFz_sub
    have hf₀_pos : 1 ≤ f a₀ := hpos a₀ ha₀S
    have hf₀_le : f a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    let m : ℕ := (f a₀).toNat
    have hm_eq : (m : ℤ) = f a₀ := Int.toNat_of_nonneg (by omega)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ M := by omega
    let triple_fn : α → ℤ × ℤ × ℤ := fun a ↦ (B a, A₁ a, A₂ a)
    let Tz := Fz.image triple_fn
    have hTz_eq : ∀ w ∈ Tz,
        (w.1 ^ 2 - w.2.1 ^ 2) ^ 2 + (w.2.1 ^ 2 - w.2.2 ^ 2) ^ 2 + (w.2.2 ^ 2 - w.1 ^ 2) ^ 2 = (m : ℤ) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      have ha_eq := (Finset.mem_filter.mp ha).2
      rw [hm_eq, ← ha_eq]
    have hTz_bound : (Tz.card : ℝ) ≤ K * (M : ℝ) ^ δ :=
      hbound M m hM hm_pos hm_le Tz hTz_eq
    have hB_le_Tz : ((Fz.image B).card : ℝ) ≤ (Tz.card : ℝ) := by
      have h_img : Fz.image B = Tz.image Prod.fst := by
        dsimp [Tz]; rw [Finset.image_image]; rfl
      rw [h_img]
      exact_mod_cast Finset.card_image_le
    calc (Fz.card : ℝ)
      _ ≤ C_B * ((Fz.image B).card : ℝ) := hFz_B
      _ ≤ C_B * (Tz.card : ℝ) := mul_le_mul_of_nonneg_left hB_le_Tz hCB
      _ ≤ C_B * (K * (M : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hTz_bound hCB
      _ = C_B * K * (M : ℝ) ^ δ := by ring
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, C_B * K * (M : ℝ) ^ δ := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (C_B * K * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_B * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **46th Unconditional Fiber Reduction (Ferrari Pair-Sum Three-Square-Difference Form)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (P_1(a)^2 - S_2(a)^2)^2 + (S_2(a)^2 - S_3(a)^2)^2 + (S_3(a)^2 - P_1(a)^2)^2$
where $P_1(a) = (a_0 + a_3)(a_1 + a_2)$, $S_2(a) = a_0 a_1 + a_2 a_3$, and
$S_3(a) = a_0 a_2 + a_1 a_3$. -/
theorem card_four_fourth_powers_le_mul_ferrari_pair_three_sq_diff_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
      let A₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
      let A₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ)
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (B a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B a ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h36⟩ := card_four_fourth_powers_le_mul_pair_sum_prod_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_three_sq_diff_image_of_subset_bound (ε / 8) (by positivity)
  let C : ℝ := C₁ * K * (48 : ℝ) ^ (ε / 8)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro B A₁ A₂ f
  have hB_sub : ∀ F ⊆ S, (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
    fun F hFS ↦ h36 n hn F (fun a ha ↦ hS a (hFS ha))
  have hpos : ∀ a ∈ S, 1 ≤ f a := by
    intro a ha
    have hpos_a := (hS a ha).1
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos_a 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos_a 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos_a 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos_a 3
    have hA₁_pos : 2 ≤ A₁ a := by
      dsimp [A₁]; nlinarith
    have hA₂_pos : 2 ≤ A₂ a := by
      dsimp [A₂]; nlinarith
    have hB_eq : B a = A₁ a + A₂ a := by dsimp [B, A₁, A₂]; ring
    have h_diff_pos : 1 ≤ B a ^ 2 - A₁ a ^ 2 := by
      rw [hB_eq]; nlinarith
    dsimp [f]
    nlinarith [sq_nonneg (A₁ a ^ 2 - A₂ a ^ 2), sq_nonneg (A₂ a ^ 2 - B a ^ 2)]
  have hle : ∀ a ∈ S, f a ≤ ((48 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos_a, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos_a 0
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos_a 1
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos_a 2
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos_a 3
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hA₁_nonneg : 0 ≤ A₁ a := by dsimp [A₁]; positivity
    have hA₂_nonneg : 0 ≤ A₂ a := by dsimp [A₂]; positivity
    have hB_nonneg : 0 ≤ B a := by dsimp [B]; positivity
    have hB_le : B a ≤ 2 * (n : ℤ) := by
      dsimp [B]; rw [hn_z]
      nlinarith [sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ)), sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ)),
        sq_nonneg (((a 0 : ℤ) + (a 3 : ℤ)) - ((a 1 : ℤ) + (a 2 : ℤ)))]
    have hB_eq : B a = A₁ a + A₂ a := by dsimp [B, A₁, A₂]; ring
    have hA₁_le : A₁ a ≤ 2 * (n : ℤ) := by linarith
    have hA₂_le : A₂ a ≤ 2 * (n : ℤ) := by linarith
    have hB2_nonneg : 0 ≤ B a ^ 2 := sq_nonneg (B a)
    have hA₁2_nonneg : 0 ≤ A₁ a ^ 2 := sq_nonneg (A₁ a)
    have hA₂2_nonneg : 0 ≤ A₂ a ^ 2 := sq_nonneg (A₂ a)
    have hB2_le : B a ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    have hA₁2_le : A₁ a ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    have hA₂2_le : A₂ a ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by nlinarith
    have h_sq_sub : ∀ x y K : ℤ, 0 ≤ x → x ≤ K → 0 ≤ y → y ≤ K → (x - y) ^ 2 ≤ K ^ 2 := by
      intro x y K hx0 hxK hy0 hyK
      have hp : 0 ≤ (K - (x - y)) * ((x - y) + K) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hd1 : (B a ^ 2 - A₁ a ^ 2) ^ 2 ≤ (4 * (n : ℤ) ^ 2) ^ 2 :=
      h_sq_sub (B a ^ 2) (A₁ a ^ 2) (4 * (n : ℤ) ^ 2) hB2_nonneg hB2_le hA₁2_nonneg hA₁2_le
    have hd2 : (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 ≤ (4 * (n : ℤ) ^ 2) ^ 2 :=
      h_sq_sub (A₁ a ^ 2) (A₂ a ^ 2) (4 * (n : ℤ) ^ 2) hA₁2_nonneg hA₁2_le hA₂2_nonneg hA₂2_le
    have hd3 : (A₂ a ^ 2 - B a ^ 2) ^ 2 ≤ (4 * (n : ℤ) ^ 2) ^ 2 :=
      h_sq_sub (A₂ a ^ 2) (B a ^ 2) (4 * (n : ℤ) ^ 2) hA₂2_nonneg hA₂2_le hB2_nonneg hB2_le
    have h4n2_sq : (4 * (n : ℤ) ^ 2) ^ 2 = 16 * (n : ℤ) ^ 4 := by ring
    rw [h4n2_sq] at hd1 hd2 hd3
    have hf_def : f a =
        (B a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B a ^ 2) ^ 2 := rfl
    rw [hf_def]
    push_cast
    linarith
  have hM_pos : 1 ≤ 48 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hbound := hmeta (48 * n ^ 4) hM_pos S B A₁ A₂
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hpos hle
  have hM_rpow : ((48 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) =
      (48 : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 8) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((48 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **Euler-Eisenstein Biquadrate Difference Identity (`-` branch)**:
`16 (x₃²)² + 2 ((2 x₀ - x₁)² + 3 x₁²)² = 16 (x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴) + 16 ((x₀ - x₁)⁴ - x₂⁴)`. -/
theorem euler_eisenstein_biquadrate_sub_identity (x₀ x₁ x₂ x₃ : ℤ) :
    ((2 * x₃) ^ 2 + 1 * (0 : ℤ) ^ 2) ^ 2 +
      2 * ((2 * x₀ - x₁) ^ 2 + 3 * x₁ ^ 2) ^ 2 =
    16 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) + 16 * ((x₀ - x₁) ^ 4 - x₂ ^ 4) := by
  ring

/-- **Euler-Eisenstein Biquadrate Difference Identity (`+` branch)**:
`16 (x₃²)² + 2 ((2 x₀ + x₁)² + 3 x₁²)² = 16 (x₀⁴ + x₁⁴ + x₂⁴ + x₃⁴) + 16 ((x₀ + x₁)⁴ - x₂⁴)`. -/
theorem euler_eisenstein_biquadrate_add_identity (x₀ x₁ x₂ x₃ : ℤ) :
    ((2 * x₃) ^ 2 + 1 * (0 : ℤ) ^ 2) ^ 2 +
      2 * ((2 * x₀ + x₁) ^ 2 + 3 * x₁ ^ 2) ^ 2 =
    16 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) + 16 * ((x₀ + x₁) ^ 4 - x₂ ^ 4) := by
  ring

/-- **47th Unconditional Fiber Reduction (3-Variable Fourth-Power Difference $(a_0 - a_1)^4 - a_2^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^4 - a_2^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_fourth_sub_fourth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - (a 2 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (144 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun _ ↦ 0
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 0 : ℤ) - (a 1 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, _h1, h2, h3⟩
    dsimp [U₀, U₂, U₃] at h0 h2 h3
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by omega
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by omega
    have hsa := (hS a ha).2
    have hsb := (hS b hb).2
    rw [Fin.sum_univ_four] at hsa hsb
    have ha2_pow : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by
      rw [ha0, ha1, ha3] at hsa
      omega
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_pow
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  let P : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
    ((2 : ℕ) : ℤ) * (U₂ a ^ 2 + ((3 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2
  have hle : ∀ a ∈ S, P a ≤ ((144 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h_diff4 : ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 ≤ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp : 0 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) ^ 2 *
          (7 * (a 0 : ℤ) ^ 2 - 10 * (a 0 : ℤ) * (a 1 : ℤ) + 7 * (a 1 : ℤ) ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))]
      nlinarith
    have hid := euler_eisenstein_biquadrate_sub_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [P, U₀, U₁, U₂, U₃]
    rw [hn_z]
    linarith
  have hbound := hmaster 1 3 2 (144 * n) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    (by omega) S U₀ U₁ U₂ U₃ hinj hle
  let aff : ℤ → ℤ := fun z ↦ 16 * (n : ℤ) + 16 * z
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_eq : S.image P = (S.image f).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [P, U₀, U₁, U₂, U₃, f, aff]
    rw [hn_z]; ring
  have hcard : (S.image P).card = (S.image f).card := by
    rw [h_img_eq, Finset.card_image_of_injective _ hinj_aff]
  have h144n_rpow : ((144 * n : ℕ) : ℝ) ^ ε = (144 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((144 * n : ℕ) : ℝ) ^ ε * ((S.image P).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [hcard, h144n_rpow]; dsimp [C]; ring

/-- **48th Unconditional Fiber Reduction (3-Variable Fourth-Power Sum-Difference $(a_0 + a_1)^4 - a_2^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)^4 - a_2^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_fourth_sub_fourth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 - (a 2 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (144 : ℝ) ^ ε
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun _ ↦ 0
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 0 : ℤ) + (a 1 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, _h1, h2, h3⟩
    dsimp [U₀, U₂, U₃] at h0 h2 h3
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by omega
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by omega
    have hsa := (hS a ha).2
    have hsb := (hS b hb).2
    rw [Fin.sum_univ_four] at hsa hsb
    have ha2_pow : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by
      rw [ha0, ha1, ha3] at hsa
      omega
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_pow
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  let P : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
    ((2 : ℕ) : ℤ) * (U₂ a ^ 2 + ((3 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2
  have hle : ∀ a ∈ S, P a ≤ ((144 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h_sum4 : ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 ≤ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp : 0 ≤ ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 *
          (7 * (a 0 : ℤ) ^ 2 + 10 * (a 0 : ℤ) * (a 1 : ℤ) + 7 * (a 1 : ℤ) ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        nlinarith [sq_nonneg ((a 0 : ℤ) + (a 1 : ℤ))]
      nlinarith
    have hid := euler_eisenstein_biquadrate_add_identity (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [P, U₀, U₁, U₂, U₃]
    rw [hn_z]
    linarith
  have hbound := hmaster 1 3 2 (144 * n) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))
    (by omega) S U₀ U₁ U₂ U₃ hinj hle
  let aff : ℤ → ℤ := fun z ↦ 16 * (n : ℤ) + 16 * z
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_eq : S.image P = (S.image f).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [P, U₀, U₁, U₂, U₃, f, aff]
    rw [hn_z]; ring
  have hcard : (S.image P).card = (S.image f).card := by
    rw [h_img_eq, Finset.card_image_of_injective _ hinj_aff]
  have h144n_rpow : ((144 * n : ℕ) : ℝ) ^ ε = (144 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((144 * n : ℕ) : ℝ) ^ ε * ((S.image P).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        rw [hcard, h144n_rpow]; dsimp [C]; ring

/-- **49th Unconditional Fiber Reduction (Difference-and-Third-Coordinate Pair $(a_0 - a_1, a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs $(a_0 - a_1, a_2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_and_third_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ), (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h47⟩ := card_four_fourth_powers_le_mul_diff_fourth_sub_fourth_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₄₇ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - (a 2 : ℤ) ^ 4
  have hbound := h47 n hn S hS
  let g : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 4 - p.2 ^ 4
  have h_img : S.image f₄₇ = (S.image f).image g := by
    rw [Finset.image_image]; rfl
  have h_le : ((S.image f₄₇).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₄₇).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **50th Unconditional Fiber Reduction (Sum-and-Third-Coordinate Pair $(a_0 + a_1, a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs $(a_0 + a_1, a_2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_and_third_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ), (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h48⟩ := card_four_fourth_powers_le_mul_sum_fourth_sub_fourth_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f₄₈ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 - (a 2 : ℤ) ^ 4
  have hbound := h48 n hn S hS
  let g : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 4 - p.2 ^ 4
  have h_img : S.image f₄₈ = (S.image f).image g := by
    rw [Finset.image_image]; rfl
  have h_le : ((S.image f₄₈).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f₄₈).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **Meta-Theorem D: Pair-to-Norm Collapse Principle**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S : \text{Finset } \alpha$,
any two integer-valued functions $A, B : \alpha \to \mathbb{Z}$, any $d \in \{1, 2, 3\}$, and any
$M \ge 1$:
if $(S.\text{card} : \mathbb{R}) \le C_{AB} \cdot ((S.\text{image } (\text{fun } a \mapsto (A a, B a))).\text{card} : \mathbb{R})$
and $A(a)^2 + d B(a)^2 \le M$ for all $a \in S$, then for $f(a) = A(a)^2 + d B(a)^2$,
$$(S.\text{card} : \mathbb{R}) \le C_{AB} \cdot K \cdot M^\delta \cdot ((S.\text{image } f).\text{card} : \mathbb{R}).$$ -/
theorem card_le_mul_sq_add_norm_image_of_pair_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (d M : ℕ)
      (_hd : d = 1 ∨ d = 2 ∨ d = 3) (_hM : 1 ≤ M)
      (S : Finset α) (A B : α → ℤ) (C_AB : ℝ) (_hCAB : 0 ≤ C_AB)
      (_hpair : (S.card : ℝ) ≤ C_AB * ((S.image (fun a ↦ (A a, B a))).card : ℝ))
      (_hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ A a ^ 2 + (d : ℤ) * B a ^ 2
      (S.card : ℝ) ≤ C_AB * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, hdiv⟩ := card_divisors_le_rpow_of_le (δ / 3) (by positivity)
  let K : ℝ := 16 * C₀ ^ 3 * (2 : ℝ) ^ δ + 1
  have hK_pos : 0 < K := by positivity
  refine ⟨K, hK_pos, fun {α} _ d M hd hM S A B C_AB hCAB hpair hle ↦ ?_⟩
  intro f
  have hd_pos : 1 ≤ d := by rcases hd with rfl | rfl | rfl <;> decide
  let pair_fn : α → ℤ × ℤ := fun a ↦ (A a, B a)
  let T : Finset (ℤ × ℤ) := S.image pair_fn
  let q : ℤ × ℤ → ℤ := fun p ↦ p.1 ^ 2 + (d : ℤ) * p.2 ^ 2
  have hT_props : ∀ p ∈ T, 0 ≤ q p ∧ q p ≤ (M : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    dsimp [pair_fn, q]
    refine ⟨by positivity, hle a ha⟩
  have h_fiber : ∀ z ∈ T.image q,
      ((T.filter (fun p ↦ q p = z)).card : ℝ) ≤ K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p₀, hp₀T, rfl⟩
    let Tz := T.filter (fun p ↦ q p = q p₀)
    obtain ⟨hq_nonneg, hq_le⟩ := hT_props p₀ hp₀T
    rcases eq_or_lt_of_le hq_nonneg with hq_zero | hq_pos
    · have hTz_sub : Tz ⊆ {(0, 0)} := by
        intro p hp
        obtain ⟨_hpT, hp_eq⟩ := Finset.mem_filter.mp hp
        have hp_zero : p.1 ^ 2 + (d : ℤ) * p.2 ^ 2 = 0 := by
          dsimp [q] at hp_eq ⊢; linarith
        have hd_z : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd_pos
        have hp1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        have hp2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
        rw [Finset.mem_singleton]
        exact Prod.ext hp1 hp2
      have hTz_card : Tz.card ≤ 1 := by
        calc Tz.card ≤ ({(0, 0)} : Finset (ℤ × ℤ)).card := Finset.card_le_card hTz_sub
          _ = 1 := Finset.card_singleton _
      have hM_rpow_ge : (1 : ℝ) ≤ (M : ℝ) ^ δ :=
        Real.one_le_rpow (by exact_mod_cast hM) (by positivity)
      have hK_ge : (1 : ℝ) ≤ K := by
        have : (0 : ℝ) < 16 * C₀ ^ 3 * (2 : ℝ) ^ δ := by positivity
        dsimp [K]; linarith
      calc (Tz.card : ℝ) ≤ 1 := by exact_mod_cast hTz_card
        _ ≤ K * (M : ℝ) ^ δ := by nlinarith
    · have hq_ge1 : 1 ≤ q p₀ := by omega
      let m : ℕ := (q p₀).toNat
      have hm_eq : (m : ℤ) = q p₀ := Int.toNat_of_nonneg (by omega)
      have hm_pos : 1 ≤ m := by omega
      have hm_le : m ≤ M := by omega
      have hTz_quad : ∀ p ∈ Tz, p.1 ^ 2 + (d : ℤ) * p.2 ^ 2 = (m : ℤ) := by
        intro p hp
        have hp_eq := (Finset.mem_filter.mp hp).2
        dsimp [q] at hp_eq hm_eq
        linarith
      have h_quad_card := card_binary_quad_int_le d m hd_pos hm_pos Tz hTz_quad
      have h_div := hdiv (2 * m) (2 * M) (by omega) (by omega)
      have h_2M_rpow : (((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 = (2 : ℝ) ^ δ * (M : ℝ) ^ δ := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
          mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (δ / 3)) 3,
          ← Real.rpow_natCast ((M : ℝ) ^ (δ / 3)) 3,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
        have hexp : δ / 3 * (3 : ℕ) = δ := by push_cast; ring
        rw [hexp]
      have h_pow3 : (((2 * m).divisors.card : ℝ)) ^ 3 ≤
          (C₀ * ((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h_div 3
      calc (Tz.card : ℝ)
        _ ≤ 16 * ((2 * m).divisors.card : ℝ) ^ 3 := by exact_mod_cast h_quad_card
        _ ≤ 16 * (C₀ * ((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 := by linarith
        _ = 16 * C₀ ^ 3 * (((2 * M : ℕ) : ℝ) ^ (δ / 3)) ^ 3 := by ring
        _ = 16 * C₀ ^ 3 * (2 : ℝ) ^ δ * (M : ℝ) ^ δ := by rw [h_2M_rpow]; ring
        _ ≤ K * (M : ℝ) ^ δ := by
            have : (0 : ℝ) ≤ (M : ℝ) ^ δ := by positivity
            dsimp [K]; nlinarith
  have hT_sum : (T.card : ℝ) =
      ∑ z ∈ T.image q, ((T.filter (fun p ↦ q p = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image q T
  have h_img_eq : T.image q = S.image f := by
    rw [Finset.image_image]; rfl
  have hT_le : (T.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
    calc (T.card : ℝ)
      _ = ∑ z ∈ T.image q, ((T.filter (fun p ↦ q p = z)).card : ℝ) := hT_sum
      _ ≤ ∑ _z ∈ T.image q, (K * (M : ℝ) ^ δ) := Finset.sum_le_sum h_fiber
      _ = K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
          rw [h_img_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc (S.card : ℝ)
    _ ≤ C_AB * (T.card : ℝ) := hpair
    _ ≤ C_AB * (K * (M : ℝ) ^ δ * ((S.image f).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_le hCAB
    _ = C_AB * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **Meta-Theorem E: Pair-to-Product Collapse Principle**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S : \text{Finset } \alpha$,
any two integer-valued functions $A, B : \alpha \to \mathbb{Z}$, and any $M \ge 1$:
if $(S.\text{card} : \mathbb{R}) \le C_{AB} \cdot ((S.\text{image } (\text{fun } a \mapsto (A a, B a))).\text{card} : \mathbb{R})$
and $1 \le A(a)$, $1 \le B(a)$, $A(a) B(a) \le M$ for all $a \in S$, then for $f(a) = A(a) B(a)$,
$$(S.\text{card} : \mathbb{R}) \le C_{AB} \cdot K \cdot M^\delta \cdot ((S.\text{image } f).\text{card} : \mathbb{R}).$$ -/
theorem card_le_mul_prod_image_of_pair_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M)
      (S : Finset α) (A B : α → ℤ) (C_AB : ℝ) (_hCAB : 0 ≤ C_AB)
      (_hpair : (S.card : ℝ) ≤ C_AB * ((S.image (fun a ↦ (A a, B a))).card : ℝ))
      (_hA_pos : ∀ a ∈ S, 1 ≤ A a)
      (_hB_pos : ∀ a ∈ S, 1 ≤ B a)
      (_hle : ∀ a ∈ S, A a * B a ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ A a * B a
      (S.card : ℝ) ≤ C_AB * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hdiv⟩ := card_divisors_le_rpow_of_le δ hδ
  refine ⟨K, hK, fun {α} _ M hM S A B C_AB hCAB hpair hA_pos hB_pos hle ↦ ?_⟩
  intro f
  let pair_fn : α → ℤ × ℤ := fun a ↦ (A a, B a)
  let T : Finset (ℤ × ℤ) := S.image pair_fn
  let prod_fn : ℤ × ℤ → ℤ := fun p ↦ p.1 * p.2
  have hT_props : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 ≤ (M : ℤ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    exact ⟨hA_pos a ha, hB_pos a ha, hle a ha⟩
  have h_fiber : ∀ z ∈ T.image prod_fn,
      ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) ≤ K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨p₀, hp₀T, rfl⟩
    let Tz := T.filter (fun p ↦ prod_fn p = prod_fn p₀)
    obtain ⟨hp₀1, hp₀2, hp₀_le⟩ := hT_props p₀ hp₀T
    have hp₀_pos : 1 ≤ prod_fn p₀ := by dsimp [prod_fn]; nlinarith
    let m : ℕ := (prod_fn p₀).toNat
    have hm_eq : (m : ℤ) = prod_fn p₀ := Int.toNat_of_nonneg (by omega)
    have hm_pos : 1 ≤ m := by omega
    have hm_le : m ≤ M := by dsimp [prod_fn] at hm_eq; omega
    let fst_nat : ℤ × ℤ → ℕ := fun p ↦ p.1.toNat
    have h_sub_div : Tz.image fst_nat ⊆ m.divisors := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
      obtain ⟨hpT, hp_eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2, _⟩ := hT_props p hpT
      let u : ℕ := p.1.toNat
      let v : ℕ := p.2.toNat
      have hu_z : (u : ℤ) = p.1 := Int.toNat_of_nonneg (by omega)
      have hv_z : (v : ℤ) = p.2 := Int.toNat_of_nonneg (by omega)
      have huv_z : ((u * v : ℕ) : ℤ) = (m : ℤ) := by
        push_cast
        rw [hu_z, hv_z, hm_eq]
        exact hp_eq
      have huv : u * v = m := Int.ofNat.inj huv_z
      exact Nat.mem_divisors.mpr ⟨⟨v, huv.symm⟩, by omega⟩
    have hinj_fst : Set.InjOn fst_nat (Tz : Set (ℤ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp₁T, hp₁_eq⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨hp₂T, hp₂_eq⟩ := Finset.mem_filter.mp hp₂
      obtain ⟨hp₁1, _, _⟩ := hT_props p₁ hp₁T
      obtain ⟨hp₂1, _, _⟩ := hT_props p₂ hp₂T
      have h1 : p₁.1 = p₂.1 := by
        have h_toNat : (p₁.1.toNat : ℤ) = (p₂.1.toNat : ℤ) := by exact_mod_cast heq
        rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at h_toNat
        exact h_toNat
      have h2 : p₁.2 = p₂.2 := by
        dsimp [prod_fn] at hp₁_eq hp₂_eq
        have hmul : p₁.1 * p₁.2 = p₁.1 * p₂.2 := by rw [← h1] at hp₂_eq; linarith
        exact mul_left_cancel₀ (by omega) hmul
      exact Prod.ext h1 h2
    have hTz_card : Tz.card ≤ m.divisors.card := by
      rw [← Finset.card_image_of_injOn hinj_fst]
      exact Finset.card_le_card h_sub_div
    calc (Tz.card : ℝ)
      _ ≤ (m.divisors.card : ℝ) := by exact_mod_cast hTz_card
      _ ≤ K * (M : ℝ) ^ δ := hdiv m M hm_pos hm_le
  have hT_sum : (T.card : ℝ) =
      ∑ z ∈ T.image prod_fn, ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image prod_fn T
  have h_img_eq : T.image prod_fn = S.image f := by
    rw [Finset.image_image]; rfl
  have hT_le : (T.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
    calc (T.card : ℝ)
      _ = ∑ z ∈ T.image prod_fn, ((T.filter (fun p ↦ prod_fn p = z)).card : ℝ) := hT_sum
      _ ≤ ∑ _z ∈ T.image prod_fn, (K * (M : ℝ) ^ δ) := Finset.sum_le_sum h_fiber
      _ = K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
          rw [h_img_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc (S.card : ℝ)
    _ ≤ C_AB * (T.card : ℝ) := hpair
    _ ≤ C_AB * (K * (M : ℝ) ^ δ * ((S.image f).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_le hCAB
    _ = C_AB * K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **51st Unconditional Fiber Reduction (Single Eisenstein Pair Norm $a_0^2 - a_0 a_1 + a_1^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^2 - a_0 a_1 + a_1^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_eisenstein_pair_sub_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ := card_four_fourth_powers_le_mul_pair_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (8 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 0 : ℤ) - (a 1 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let π01 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let inv_fn : ℤ × ℤ → ℕ × ℕ := fun p ↦ (((p.1 + p.2) / 2).toNat, p.2.toNat)
  have h_img_π : S.image π01 = (S.image (fun a ↦ (A a, B a))).image inv_fn := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [π01, A, B, inv_fn]
    have h1 : (2 * (a 0 : ℤ) - (a 1 : ℤ) + (a 1 : ℤ)) / 2 = (a 0 : ℤ) := by omega
    rw [h1, Int.toNat_natCast]
  have h_card_π : ((S.image π01).card : ℝ) ≤ ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    rw [h_img_π]
    exact_mod_cast Finset.card_image_le
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    calc (S.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image π01).card : ℝ) := hpair n hn S hS
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card_π (by positivity)
  have hle : ∀ a ∈ S, A a ^ 2 + ((3 : ℕ) : ℤ) * B a ^ 2 ≤ ((8 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [A, B]
    rw [hn_z]
    nlinarith
  have hbound := hmeta 3 (8 * n) (Or.inr (Or.inr rfl)) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((3 : ℕ) : ℤ) * B a ^ 2
  let mul4 : ℤ → ℤ := fun z ↦ 4 * z
  have hinj_mul4 : Function.Injective mul4 := fun x y hxy ↦ by dsimp [mul4] at hxy; linarith
  have h_img_q : S.image q = (S.image f).image mul4 := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [q, A, B, f, mul4]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_q, Finset.card_image_of_injective _ hinj_mul4]
  have h8n_rpow : ((8 * n : ℕ) : ℝ) ^ (ε / 2) = (8 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((8 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h8n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **52nd Unconditional Fiber Reduction (Single Eisenstein Pair Norm $a_0^2 + a_0 a_1 + a_1^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^2 + a_0 a_1 + a_1^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_eisenstein_pair_add_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 2 + (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ := card_four_fourth_powers_le_mul_pair_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (8 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * (a 0 : ℤ) + (a 1 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let π01 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ := fun a ↦ ((a 0 : ℕ), (a 1 : ℕ))
  let inv_fn : ℤ × ℤ → ℕ × ℕ := fun p ↦ (((p.1 - p.2) / 2).toNat, p.2.toNat)
  have h_img_π : S.image π01 = (S.image (fun a ↦ (A a, B a))).image inv_fn := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [π01, A, B, inv_fn]
    have h1 : (2 * (a 0 : ℤ) + (a 1 : ℤ) - (a 1 : ℤ)) / 2 = (a 0 : ℤ) := by omega
    rw [h1, Int.toNat_natCast]
  have h_card_π : ((S.image π01).card : ℝ) ≤ ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    rw [h_img_π]
    exact_mod_cast Finset.card_image_le
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    calc (S.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image π01).card : ℝ) := hpair n hn S hS
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card_π (by positivity)
  have hle : ∀ a ∈ S, A a ^ 2 + ((3 : ℕ) : ℤ) * B a ^ 2 ≤ ((8 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [A, B]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))]
  have hbound := hmeta 3 (8 * n) (Or.inr (Or.inr rfl)) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((3 : ℕ) : ℤ) * B a ^ 2
  let mul4 : ℤ → ℤ := fun z ↦ 4 * z
  have hinj_mul4 : Function.Injective mul4 := fun x y hxy ↦ by dsimp [mul4] at hxy; linarith
  have h_img_q : S.image q = (S.image f).image mul4 := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [q, A, B, f, mul4]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_q, Finset.card_image_of_injective _ hinj_mul4]
  have h8n_rpow : ((8 * n : ℕ) : ℝ) ^ (ε / 2) = (8 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((8 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h8n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **53rd Unconditional Fiber Reduction (Degree-3 $S_4$-Symmetric Product $s_1(a) s_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the degree-3 $S_4$-symmetric polynomial
$f(a) = (a_0 + a_1 + a_2 + a_3)(a_0^2 + a_1^2 + a_2^2 + a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_mul_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h5⟩ := card_four_fourth_powers_le_mul_sum_sq_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K * (4 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let fs12 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ (∑ i : Fin 4, (a i : ℕ), ∑ i : Fin 4, (a i : ℕ) ^ 2)
  let to_nat_pair : ℤ × ℤ → ℕ × ℕ := fun p ↦ (p.1.toNat, p.2.toNat)
  have h_img_fs12 : S.image fs12 = (S.image (fun a ↦ (A a, B a))).image to_nat_pair := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [fs12, A, B, to_nat_pair]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    ext
    · exact (Int.toNat_natCast _).symm
    · exact (Int.toNat_natCast _).symm
  have h_card_fs12 : ((S.image fs12).card : ℝ) ≤
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    rw [h_img_fs12]
    exact_mod_cast Finset.card_image_le
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    calc (S.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image fs12).card : ℝ) := h5 n hn S hS
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card_fs12 (by positivity)
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [A]; omega
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) ^ 2 := sq_nonneg _
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 2 := sq_nonneg _
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 2 := sq_nonneg _
    dsimp [B]; nlinarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((4 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hpos 2).le
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hpos 3).le
    have h0_le : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 0).isLt
    have h1_le : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 1).isLt
    have h2_le : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 2).isLt
    have h3_le : (a 3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 3).isLt
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hA_le : A a ≤ 4 * (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ (n : ℤ) := by dsimp [B]; linarith
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    push_cast
    nlinarith
  have hM_pos : 1 ≤ 4 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmeta (4 * n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) =
      (4 : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **54th Unconditional Fiber Reduction (First Two Elementary Symmetric Polynomials $(e_1(a), e_2(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs $(e_1(a), e_2(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_e1_e2_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
         (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h5⟩ := card_four_fourth_powers_le_mul_sum_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let fs12 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ (∑ i : Fin 4, (a i : ℕ), ∑ i : Fin 4, (a i : ℕ) ^ 2)
  let g : ℤ × ℤ → ℕ × ℕ := fun p ↦ (p.1.toNat, (p.1 ^ 2 - 2 * p.2).toNat)
  have h_img : S.image fs12 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [fs12, f, g]
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    have h_s2 : ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 -
        2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
             (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) =
        (((a 0 : ℕ) ^ 2 + (a 1 : ℕ) ^ 2 + (a 2 : ℕ) ^ 2 + (a 3 : ℕ) ^ 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h_s2]
    ext
    · exact (Int.toNat_natCast _).symm
    · exact (Int.toNat_natCast _).symm
  have h_le : ((S.image fs12).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image fs12).card : ℝ) := h5 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **55th Unconditional Fiber Reduction (Degree-3 $S_4$-Symmetric Product $e_1(a) e_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the degree-3 $S_4$-symmetric polynomial
$f(a) = e_1(a) e_2(a) = (\sum_{i=0}^3 a_i)(\sum_{0 \le i < j \le 3} a_i a_j)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_e1_mul_e2_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h54⟩ := card_four_fourth_powers_le_mul_e1_e2_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K * (8 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
    (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := h54 n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [A]; omega
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [B]; nlinarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((8 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hpos 2).le
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hpos 3).le
    have h0_le : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 0).isLt
    have h1_le : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 1).isLt
    have h2_le : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 2).isLt
    have h3_le : (a 3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 3).isLt
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hA_le : A a ≤ 4 * (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ 2 * (n : ℤ) := by
      dsimp [B]
      nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ)), sq_nonneg ((a 0 : ℤ) - (a 2 : ℤ)),
        sq_nonneg ((a 0 : ℤ) - (a 3 : ℤ)), sq_nonneg ((a 1 : ℤ) - (a 2 : ℤ)),
        sq_nonneg ((a 1 : ℤ) - (a 3 : ℤ)), sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))]
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    push_cast
    nlinarith
  have hM_pos : 1 ≤ 8 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmeta (8 * n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((8 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) =
      (8 : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((8 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **56th Unconditional Fiber Reduction (First Coordinate Times Sum of Squares $a_0 \sum_{i=0}^3 a_i^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 (a_0^2 + a_1^2 + a_2^2 + a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_first_mul_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h12⟩ := card_four_fourth_powers_le_mul_first_and_sum_sq_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let f12 : (Fin 4 → Fin (n + 1)) → ℕ × ℕ :=
    fun a ↦ ((a 0 : ℕ), ∑ i : Fin 4, (a i : ℕ) ^ 2)
  let to_nat_pair : ℤ × ℤ → ℕ × ℕ := fun p ↦ (p.1.toNat, p.2.toNat)
  have h_img_f12 : S.image f12 = (S.image (fun a ↦ (A a, B a))).image to_nat_pair := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f12, A, B, to_nat_pair]
    rw [Fin.sum_univ_four]
    ext
    · exact (Int.toNat_natCast _).symm
    · exact (Int.toNat_natCast _).symm
  have h_card_f12 : ((S.image f12).card : ℝ) ≤
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    rw [h_img_f12]
    exact_mod_cast Finset.card_image_le
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := by
    calc (S.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image f12).card : ℝ) := h12 n hn S hS
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card_f12 (by positivity)
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    dsimp [A]
    exact_mod_cast (hS a ha).1 0
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) ^ 2 := sq_nonneg _
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 2 := sq_nonneg _
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 2 := sq_nonneg _
    dsimp [B]; nlinarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_le : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 0).isLt
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hB_le : B a ≤ (n : ℤ) := by dsimp [B]; linarith
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    push_cast
    dsimp [A]
    nlinarith
  have hM_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hbound := hmeta (n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **57th Unconditional Fiber Reduction (Sum-Pair Times Third Coordinate $(a_0 + a_1) a_2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1) a_2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_pair_mul_third_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) * (a 2 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h50⟩ := card_four_fourth_powers_le_mul_sum_and_third_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K * (2 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := h50 n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    dsimp [A]; omega
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    dsimp [B]
    exact_mod_cast (hS a ha).1 2
  have hle : ∀ a ∈ S, A a * B a ≤ ((2 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have h0_le : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 0).isLt
    have h1_le : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 1).isLt
    have h2_le : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp (a 2).isLt
    have h2_pos : (0 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast ((hS a ha).1 2).le
    push_cast
    dsimp [A, B]
    nlinarith
  have hM_pos : 1 ≤ 2 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmeta (2 * n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) =
      (2 : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **58th Unconditional Fiber Reduction (Squared Difference Plus Third Square $(a_0 - a_1)^2 + a_2^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^2 + a_2^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_pair_sq_add_third_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 + (a 2 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h49⟩ := card_four_fourth_powers_le_mul_diff_and_third_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := h49 n hn S hS
  have hle : ∀ a ∈ S, A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2 ≤ ((2 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [A, B]
    rw [hn_z]
    nlinarith
  have hbound := hmeta 1 (2 * n) (Or.inl rfl) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  have hf_eq : (fun a ↦ A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((2 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **59th Unconditional Fiber Reduction (Mixed Fourth-Power Difference Minus Squared Square-Difference $(a_0 - a_1)^4 - (a_2^2 - a_3^2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^4 - (a_2^2 - a_3^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_fourth_sub_sq_diff_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h51⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_sub_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) * (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h51 n hn F (fun a ha ↦ hS a (hFS ha))
  have hle : ∀ a ∈ S, A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2 ≤ ((2 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have hid : 2 * (A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2) =
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 := by
      dsimp [A, B]; ring
    have h_diff4 : ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 ≤ 2 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp1 : 0 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) := by positivity
      have hp2 : 0 ≤ (a 0 : ℤ) * (a 1 : ℤ) * ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 := by positivity
      nlinarith
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    have h_sq_diff : 0 ≤ ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 := sq_nonneg _
    push_cast
    linarith
  have hbound := hmeta 1 (2 * n) (Or.inl rfl) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2
  let aff : ℤ → ℤ := fun z ↦ 2 * z - (n : ℤ)
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_f : S.image f = (S.image q).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [q, A, B, f, aff]
    rw [hn_z]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_f, Finset.card_image_of_injective _ hinj_aff]
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((2 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **60th Unconditional Fiber Reduction (Mixed Fourth-Power Sum Minus Squared Square-Difference $(a_0 + a_1)^4 - (a_2^2 - a_3^2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)^4 - (a_2^2 - a_3^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_fourth_sub_sq_diff_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h52⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_add_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (5 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) * (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h52 n hn F (fun a ha ↦ hS a (hFS ha))
  have hle : ∀ a ∈ S, A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2 ≤ ((5 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have hid : 2 * (A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2) =
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
        ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 := by
      dsimp [A, B]; ring
    have h_sum4 : ((a 0 : ℤ) + (a 1 : ℤ)) ^ 4 ≤ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp : 0 ≤ ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 *
          (7 * (a 0 : ℤ) ^ 2 + 10 * (a 0 : ℤ) * (a 1 : ℤ) + 7 * (a 1 : ℤ) ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        nlinarith [sq_nonneg ((a 0 : ℤ) + (a 1 : ℤ))]
      nlinarith
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    have h_sq_diff : 0 ≤ ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 := sq_nonneg _
    push_cast
    linarith
  have hbound := hmeta 1 (5 * n) (Or.inl rfl) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2
  let aff : ℤ → ℤ := fun z ↦ 2 * z - (n : ℤ)
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_f : S.image f = (S.image q).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [q, A, B, f, aff]
    rw [hn_z]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_f, Finset.card_image_of_injective _ hinj_aff]
  have h5n_rpow : ((5 * n : ℕ) : ℝ) ^ (ε / 2) = (5 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((5 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h5n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **61st Unconditional Fiber Reduction (Fourth-Power Difference Plus Twice Squared Product $(a_0 - a_1)^4 + 2 a_2^2 a_3^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^4 + 2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_fourth_add_two_prod_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h51⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_sub_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (3 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h51 n hn F (fun a ha ↦ hS a (hFS ha))
  have hle : ∀ a ∈ S, A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2 ≤ ((3 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have hid : A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2 =
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 + 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by
      dsimp [A, B]; ring
    have h_diff4 : ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 ≤ 2 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp1 : 0 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) := by positivity
      have hp2 : 0 ≤ (a 0 : ℤ) * (a 1 : ℤ) * ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 := by positivity
      nlinarith
    have h_23 : 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)]
    have h0_4 : (0 : ℤ) ≤ (a 0 : ℤ) ^ 4 := by positivity
    have h1_4 : (0 : ℤ) ≤ (a 1 : ℤ) ^ 4 := by positivity
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    linarith
  have hbound := hmeta 2 (3 * n) (Or.inr (Or.inl rfl)) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2
  let aff : ℤ → ℤ := fun z ↦ z - (n : ℤ)
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_f : S.image f = (S.image q).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [q, A, B, f, aff]
    rw [hn_z]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_f, Finset.card_image_of_injective _ hinj_aff]
  have h3n_rpow : ((3 * n : ℕ) : ℝ) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((3 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h3n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **62nd Unconditional Fiber Reduction (Fourth-Power Difference Minus Twice Squared Product $(a_0 - a_1)^4 - 2 a_2^2 a_3^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)^4 - 2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_fourth_sub_two_prod_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h51⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_sub_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (3 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h51 n hn F (fun a ha ↦ hS a (hFS ha))
  have hle : ∀ a ∈ S, A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2 ≤ ((3 * n : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hpos 0).le
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hpos 1).le
    have hid : A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2 =
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 - 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by
      dsimp [A, B]; ring
    have h_diff4 : ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 ≤ 2 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) := by
      have hp1 : 0 ≤ ((a 0 : ℤ) + (a 1 : ℤ)) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) := by positivity
      have hp2 : 0 ≤ (a 0 : ℤ) * (a 1 : ℤ) * ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 := by positivity
      nlinarith
    have h_23 : (0 : ℤ) ≤ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    linarith
  have hbound := hmeta 2 (3 * n) (Or.inr (Or.inl rfl)) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  let q : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2
  let aff : ℤ → ℤ := fun z ↦ z - (n : ℤ)
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img_f : S.image f = (S.image q).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [q, A, B, f, aff]
    rw [hn_z]; ring
  have hcard_q : (S.image q).card = (S.image f).card := by
    rw [h_img_f, Finset.card_image_of_injective _ hinj_aff]
  have h3n_rpow : ((3 * n : ℕ) : ℝ) ^ (ε / 2) = (3 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((3 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image q).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hcard_q, h3n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **63rd Unconditional Fiber Reduction (Biquadratic Eisenstein Norm $a_0^4 + a_0^2 a_1^2 + a_1^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 + a_0^2 a_1^2 + a_1^4 = (a_0^2 + a_0 a_1 + a_1^2)(a_0^2 - a_0 a_1 + a_1^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_eisenstein_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 + (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 1 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h51⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_sub_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h51 n hn F (fun a ha ↦ hS a (hFS ha))
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    dsimp [A]; nlinarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h_eq : 4 * B a = (2 * (a 0 : ℤ) - (a 1 : ℤ)) ^ 2 + 3 * (a 1 : ℤ) ^ 2 := by
      dsimp [B]; ring
    nlinarith [sq_nonneg (2 * (a 0 : ℤ) - (a 1 : ℤ))]
  have hle : ∀ a ∈ S, A a * B a ≤ ((2 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [A, B]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)]
  have hbound := hmeta (2 * n) (by omega) S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub (fun a ha ↦ ⟨hA_pos a ha, hB_pos a ha⟩) hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have h2n_rpow : ((2 * n : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((2 * n : ℕ) : ℝ) ^ (ε / 2) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [h2n_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **64th Unconditional Fiber Reduction (Product of Positive Eisenstein Pair Norms $(a_0^2 + a_0 a_1 + a_1^2)(a_2^2 + a_2 a_3 + a_3^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_0 a_1 + a_1^2)(a_2^2 + a_2 a_3 + a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_prod_eisenstein_add_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2) *
        ((a 2 : ℤ) ^ 2 + (a 2 : ℤ) * (a 3 : ℤ) + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h52⟩ := card_four_fourth_powers_le_mul_eisenstein_pair_add_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K * (4 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 2 : ℤ) ^ 2 + (a 2 : ℤ) * (a 3 : ℤ) + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 0 : ℤ) * (a 1 : ℤ) + (a 1 : ℤ) ^ 2
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h52 n hn F (fun a ha ↦ hS a (hFS ha))
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [A]; nlinarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    dsimp [B]; nlinarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((4 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hA_le : A a ≤ 2 * (n : ℤ) := by
      dsimp [A]; nlinarith [sq_nonneg ((a 2 : ℤ) - (a 3 : ℤ))]
    have hB_le : B a ≤ 2 * (n : ℤ) := by
      dsimp [B]; nlinarith [sq_nonneg ((a 0 : ℤ) - (a 1 : ℤ))]
    have hA_nn : 0 ≤ A a := by linarith [hA_pos a ha]
    have hB_nn : 0 ≤ B a := by linarith [hB_pos a ha]
    push_cast
    nlinarith
  have hM_pos : 1 ≤ 4 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmeta (4 * n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub (fun a ha ↦ ⟨hA_pos a ha, hB_pos a ha⟩) hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) =
      (4 : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- Helper arithmetic bound: four integers in $[1, K]$ have product in $[1, K^4]$. -/
lemma four_pos_factors_prod_bounds {x1 x2 x3 x4 K : ℤ}
    (hx1 : 1 ≤ x1) (hK1 : x1 ≤ K)
    (hx2 : 1 ≤ x2) (hK2 : x2 ≤ K)
    (hx3 : 1 ≤ x3) (hK3 : x3 ≤ K)
    (hx4 : 1 ≤ x4) (hK4 : x4 ≤ K) :
    1 ≤ x1 * x2 * x3 * x4 ∧ x1 * x2 * x3 * x4 ≤ K ^ 4 := by
  have h12 : 1 ≤ x1 * x2 := by nlinarith
  have h34 : 1 ≤ x3 * x4 := by nlinarith
  have h12K : x1 * x2 ≤ K ^ 2 := by nlinarith
  have h34K : x3 * x4 ≤ K ^ 2 := by nlinarith
  have hK2_nn : 0 ≤ K ^ 2 := by positivity
  have hK4_eq : K ^ 2 * K ^ 2 = K ^ 4 := by ring
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Meta-Theorem F (Positive Four-Factor Product Collapse Principle)**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S : \text{Finset } \alpha$,
any $M \ge 1$, and any four maps $L_1, L_2, L_3, L_4 : \alpha \to \mathbb{Z}$, if:
1. $a \mapsto (L_1(a), L_2(a), L_3(a), L_4(a))$ is injective on $S$, and
2. for every $a \in S$, $1 \le L_1(a) L_2(a) L_3(a) L_4(a) \le M$,
then for $f(a) = L_1(a) L_2(a) L_3(a) L_4(a)$:
$$|S| \le K M^\delta |S.\text{image } f|.$$ -/
theorem card_le_mul_four_prod_image_of_injective
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α]
      (M : ℕ) (_hM : 1 ≤ M) (S : Finset α)
      (L₁ L₂ L₃ L₄ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set α))
      (_hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a)
      (_hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a
      (S.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hdiv4⟩ := card_four_linear_prod_fiber_le_rpow δ hδ
  refine ⟨K, hK, fun {α} _ M hM S L₁ L₂ L₃ L₄ hinj hpos hle ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hf₀_pos : 1 ≤ f a₀ := hpos a₀ ha₀S
    have hf₀_le : f a₀ ≤ (M : ℤ) := hle a₀ ha₀S
    have hz_ne : f a₀ ≠ 0 := by omega
    have hz_abs_le : (f a₀).natAbs ≤ M := by omega
    have hinj_Fz : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (Fz : Set α) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    exact hdiv4 M hM (f a₀) hz_ne hz_abs_le Fz L₁ L₂ L₃ L₄ hinj_Fz
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, K * (M : ℝ) ^ δ := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (K * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **65th Unconditional Fiber Reduction ($S_4$-Symmetric 3-Square-Sum Product $\prod_{i<j<k}(a_i^2 + a_j^2 + a_k^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2 + a_2^2)(a_0^2 + a_1^2 + a_3^2)(a_0^2 + a_2^2 + a_3^2)(a_1^2 + a_2^2 + a_3^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_sq_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_sq : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by
      have : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha1_sq : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by
      have : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha2_sq : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by
      have : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha3_sq : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by
      have : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq)
  have h_sq_le_fourth : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_pos, h0_sq⟩ := h_sq_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_pos, h1_sq⟩ := h_sq_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_pos, h2_sq⟩ := h_sq_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_pos, h3_sq⟩ := h_sq_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    exact ⟨hp, by push_cast; exact hle⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  rw [hM_rpow] at hcard
  exact hcard

/-- **66th Unconditional Fiber Reduction (Even Power-Sum Pair $(s_2(a), s_8(a)) = (\sum a_i^2, \sum a_i^8)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs of even power sums
$f(a) = (\sum_{i=0}^3 a_i^2, \sum_{i=0}^3 a_i^8)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_and_sum_eighth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h65⟩ := card_four_fourth_powers_le_mul_three_sq_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f65 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  let f8 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 8 * f65 a
  let mul8 : ℤ → ℤ := fun z ↦ 8 * z
  have hinj_mul8 : Function.Injective mul8 := fun x y hxy ↦ by dsimp [mul8] at hxy; linarith
  have h_img_f8 : S.image f8 = (S.image f65).image mul8 := by
    rw [Finset.image_image]; rfl
  have hcard_f8 : (S.image f65).card = (S.image f8).card := by
    rw [h_img_f8, Finset.card_image_of_injective _ hinj_mul8]
  let g : ℤ × ℤ → ℤ := fun p ↦ ((n : ℤ) - p.1 ^ 2) ^ 2 + 2 * p.1 ^ 4 - 2 * p.2
  have h_img_g : S.image f8 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f8, f65, f, g]
    rw [hn_z]; ring
  have h_le : ((S.image f65).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [hcard_f8, h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f65).card : ℝ) := h65 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **67th Unconditional Fiber Reduction ($S_4$-Symmetric Even Power-Sum Product $s_2(a) s_8(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the single $S_4$-symmetric polynomial
$f(a) = (\sum_{i=0}^3 a_i^2)(\sum_{i=0}^3 a_i^8)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_mul_sum_eighth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h66⟩ := card_four_fourth_powers_le_mul_sum_sq_and_sum_eighth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 6) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  have h_pair_AB : (S.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := h66 n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (0 : ℤ) ≤ (a 1 : ℤ) ^ 2 := sq_nonneg _
    have h2 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 2 := sq_nonneg _
    have h3 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 2 := sq_nonneg _
    dsimp [A]; nlinarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h0_8 : (1 : ℤ) ≤ (a 0 : ℤ) ^ 8 := one_le_pow₀ h0
    have h1_8 : (0 : ℤ) ≤ (a 1 : ℤ) ^ 8 := by positivity
    have h2_8 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 8 := by positivity
    have h3_8 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 8 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_sq : (a 2 : ℤ) ^ 2 ≤ (a 2 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 2 : ℤ) ^ 2 - 1), sq_nonneg (a 2 : ℤ)]
    have h3_sq : (a 3 : ℤ) ^ 2 ≤ (a 3 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 3 : ℤ) ^ 2 - 1), sq_nonneg (a 3 : ℤ)]
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ (n : ℤ) ^ 2 := by
      dsimp [B]; rw [hn_z]
      have h01 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by positivity
      have h02 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h03 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h12 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h13 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h23 : 0 ≤ (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      linarith [show ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 =
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) +
        2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
             (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
             (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) by ring]
    have hA_nn : 0 ≤ A a := by linarith [hA_pos a ha]
    have hB_nn : 0 ≤ B a := by linarith [hB_pos a ha]
    push_cast
    have hpow3 : (n : ℤ) * (n : ℤ) ^ 2 = (n : ℤ) ^ 3 := by ring
    nlinarith
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hbound := hmeta (n ^ 3) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 6) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 6) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 3 : ℕ) : ℝ) ^ (ε / 6) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **68th Unconditional Fiber Reduction (Antipodal Cyclotomic Biquadrate Norm $a_0^4 - a_0^2 a_1^2 + a_1^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 - a_0^2 a_1^2 + a_1^4 = (a_0^2 - a_1^2)^2 + (a_0 a_1)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_antipodal_norm_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 - (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 1 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h2⟩ := card_four_fourth_powers_le_mul_prod_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 2) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ)
  let f2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) * (a 1 : ℕ)
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    have h_img : F.image f2 = (F.image B).image Int.toNat := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro a _ha
      dsimp [f2, B]
      exact (Int.toNat_natCast _).symm
    have h_card : ((F.image f2).card : ℝ) ≤ ((F.image B).card : ℝ) := by
      rw [h_img]
      exact_mod_cast Finset.card_image_le
    calc (F.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image f2).card : ℝ) :=
          h2 n hn F (fun a ha ↦ hS a (hFS ha))
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card (by positivity)
  have hle : ∀ a ∈ S, A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2 ≤ (n : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    dsimp [A, B]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) * (a 1 : ℤ))]
  have hbound := hmeta 1 n (Or.inl rfl) hn S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  have hf_eq : (fun a ↦ A a ^ 2 + ((1 : ℕ) : ℤ) * B a ^ 2) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * (n : ℝ) ^ (ε / 2) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **69th Unconditional Fiber Reduction (Sum of Two Sixth Powers $a_0^6 + a_1^6$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^6 + a_1^6 = (a_0^2 + a_1^2)(a_0^4 - a_0^2 a_1^2 + a_1^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_sixth_powers_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h68⟩ := card_four_fourth_powers_le_mul_biquadrate_antipodal_norm_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_subset_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 - (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 1 : ℤ) ^ 4
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    exact h68 n hn F (fun a ha ↦ hS a (hFS ha))
  have hAB_pos : ∀ a ∈ S, 1 ≤ A a ∧ 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have hA : 1 ≤ A a := by dsimp [A]; nlinarith
    have hB : 1 ≤ B a := by
      have h_eq : B a = ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 + ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 := by
        dsimp [B]; ring
      have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2)]
    exact ⟨hA, hB⟩
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq : (a 0 : ℤ) ^ 2 ≤ (a 0 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - 1), sq_nonneg (a 0 : ℤ)]
    have h1_sq : (a 1 : ℤ) ^ 2 ≤ (a 1 : ℤ) ^ 4 := by
      nlinarith [sq_nonneg ((a 1 : ℤ) ^ 2 - 1), sq_nonneg (a 1 : ℤ)]
    have h2_4 : (0 : ℤ) ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_4 : (0 : ℤ) ≤ (a 3 : ℤ) ^ 4 := by positivity
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ (n : ℤ) := by
      dsimp [B]; rw [hn_z]; nlinarith [sq_nonneg ((a 0 : ℤ) * (a 1 : ℤ))]
    have hA_nn : 0 ≤ A a := by linarith [(hAB_pos a ha).1]
    have hB_nn : 0 ≤ B a := by linarith [(hAB_pos a ha).2]
    push_cast
    nlinarith
  have hM_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hbound := hmeta (n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hAB_pos hle
  have hf_eq : (fun a ↦ A a * B a) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **70th Unconditional Fiber Reduction (Sum of Two Eighth Powers $a_0^8 + a_1^8$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^8 + a_1^8 = (a_0^4 - a_1^4)^2 + 2(a_0^2 a_1^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_eighth_powers_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h2⟩ := card_four_fourth_powers_le_mul_prod_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_subset_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2
  let f2 : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦ (a 0 : ℕ) * (a 1 : ℕ)
  have hB_sub : ∀ F : Finset (Fin 4 → Fin (n + 1)), F ⊆ S →
      (F.card : ℝ) ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) := by
    intro F hFS
    let sqrt_nat : ℤ → ℕ := fun z ↦ Nat.sqrt z.toNat
    have h_img : F.image f2 = (F.image B).image sqrt_nat := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro a _ha
      dsimp [f2, B, sqrt_nat]
      have h_cast : (((a 0 : ℤ) * (a 1 : ℤ)) ^ 2).toNat = ((a 0 : ℕ) * (a 1 : ℕ)) ^ 2 := by
        have : ((a 0 : ℤ) * (a 1 : ℤ)) ^ 2 = ((((a 0 : ℕ) * (a 1 : ℕ)) ^ 2 : ℕ) : ℤ) := by
          push_cast; ring
        rw [this, Int.toNat_natCast]
      rw [h_cast, pow_two, Nat.sqrt_eq]
    have h_card : ((F.image f2).card : ℝ) ≤ ((F.image B).card : ℝ) := by
      rw [h_img]
      exact_mod_cast Finset.card_image_le
    calc (F.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image f2).card : ℝ) :=
          h2 n hn F (fun a ha ↦ hS a (hFS ha))
      _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * ((F.image B).card : ℝ) :=
          mul_le_mul_of_nonneg_left h_card (by positivity)
  have hle : ∀ a ∈ S, A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h01 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by positivity
    have h23 : 0 ≤ (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by positivity
    have h01_sum : 0 ≤ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 := by positivity
    push_cast
    dsimp [A, B]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)]
  have hM_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hbound := hmeta 2 (n ^ 2) (Or.inr (Or.inl rfl)) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hle
  have hf_eq : (fun a ↦ A a ^ 2 + ((2 : ℕ) : ℤ) * B a ^ 2) = f := by
    funext a; dsimp [A, B, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **71st Unconditional Fiber Reduction ($S_4$-Symmetric 3-Linear-Sum Product $\prod_{i<j<k}(a_i + a_j + a_k)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1 + a_2)(a_0 + a_1 + a_3)(a_0 + a_2 + a_3)(a_1 + a_2 + a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_linear_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 3 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by omega
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by omega
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := by omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by omega
    funext i; fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have h_le_fourth : ∀ x : ℤ, 1 ≤ x → x ≤ x ^ 4 := by
    intro x hx
    have hsq : x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have h4 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
    linarith
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_pos : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
    have h1_pos : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
    have h2_pos : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
    have h3_pos : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
    have h0_4 := h_le_fourth (a 0 : ℤ) h0_pos
    have h1_4 := h_le_fourth (a 1 : ℤ) h1_pos
    have h2_4 := h_le_fourth (a 2 : ℤ) h2_pos
    have h3_4 := h_le_fourth (a 3 : ℤ) h3_pos
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    exact ⟨hp, by push_cast; exact hle⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  rw [hM_rpow] at hcard
  exact hcard

/-- **72nd Unconditional Fiber Reduction (First Two Power Sums $(s_1(a), s_2(a)) = (\sum a_i, \sum a_i^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs of power sums
$f(a) = (\sum_{i=0}^3 a_i, \sum_{i=0}^3 a_i^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_first_and_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
         (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h71⟩ := card_four_fourth_powers_le_mul_three_linear_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f71 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) *
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
  let f8 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 8 * f71 a
  let mul8 : ℤ → ℤ := fun z ↦ 8 * z
  have hinj_mul8 : Function.Injective mul8 := fun x y hxy ↦ by dsimp [mul8] at hxy; linarith
  have h_img_f8 : S.image f8 = (S.image f71).image mul8 := by
    rw [Finset.image_image]; rfl
  have hcard_f8 : (S.image f71).card = (S.image f8).card := by
    rw [h_img_f8, Finset.card_image_of_injective _ hinj_mul8]
  let g : ℤ × ℤ → ℤ := fun p ↦ 3 * p.1 ^ 4 - 2 * p.1 ^ 2 * p.2 + p.2 ^ 2 - 2 * (n : ℤ)
  have h_img_g : S.image f8 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f8, f71, f, g]
    rw [hn_z]; ring
  have h_le : ((S.image f71).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [hcard_f8, h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f71).card : ℝ) := h71 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **73rd Unconditional Fiber Reduction ($S_4$-Symmetric Power-Sum Product $s_1(a) s_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the single cubic $S_4$-symmetric
polynomial $f(a) = (\sum_{i=0}^3 a_i)(\sum_{i=0}^3 a_i^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_first_mul_sum_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h72⟩ := card_four_fourth_powers_le_mul_sum_first_and_sum_sq_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have h_pair_AB : (S.card : ℝ) ≤
      C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
    h72 n hn S hS
  have h_le_fourth : ∀ x : ℤ, 1 ≤ x → x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    obtain ⟨h0_s, _⟩ := h_le_fourth (a 0 : ℤ) h0
    obtain ⟨h1_s, _⟩ := h_le_fourth (a 1 : ℤ) h1
    obtain ⟨h2_s, _⟩ := h_le_fourth (a 2 : ℤ) h2
    obtain ⟨h3_s, _⟩ := h_le_fourth (a 3 : ℤ) h3
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_s, h0_4⟩ := h_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_s, h1_4⟩ := h_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_s, h2_4⟩ := h_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_s, h3_4⟩ := h_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ (n : ℤ) := by dsimp [B]; linarith
    have hA_nn : 0 ≤ A a := by linarith [hA_pos a ha]
    have hB_nn : 0 ≤ B a := by linarith [hB_pos a ha]
    push_cast
    nlinarith
  have hM_pos : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
  have hbound := hmeta (n ^ 2) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **74th Unconditional Fiber Reduction (First Two Elementary Symmetric Polynomials $(e_1(a), e_2(a))$ Simulation)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (a_0 + a_1 + a_2 + a_3, a_0 a_1 + a_0 a_2 + a_0 a_3 + a_1 a_2 + a_1 a_3 + a_2 a_3)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_first_and_elem_symm_two_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
         (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h72⟩ := card_four_fourth_powers_le_mul_sum_first_and_sum_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f72 : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
     (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  let g : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.1, p.1 ^ 2 - 2 * p.2)
  have h_img_g : S.image f72 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f72, f, g]
    ext <;> ring
  have h_le : ((S.image f72).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f72).card : ℝ) := h72 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **75th Unconditional Fiber Reduction ($S_4$-Symmetric Elementary Symmetric Product $e_1(a) e_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i=0}^3 a_i)(\sum_{0 \le i < j \le 3} a_i a_j)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_one_mul_two_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h74⟩ := card_four_fourth_powers_le_mul_sum_first_and_elem_symm_two_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 6) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
    (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have h_pair_AB : (S.card : ℝ) ≤
      C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
    h74 n hn S hS
  have h_le_fourth : ∀ x : ℤ, 1 ≤ x → x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h02 : 0 ≤ (a 0 : ℤ) * (a 2 : ℤ) := by positivity
    have h03 : 0 ≤ (a 0 : ℤ) * (a 3 : ℤ) := by positivity
    have h12 : 0 ≤ (a 1 : ℤ) * (a 2 : ℤ) := by positivity
    have h13 : 0 ≤ (a 1 : ℤ) * (a 3 : ℤ) := by positivity
    have h23 : 0 ≤ (a 2 : ℤ) * (a 3 : ℤ) := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_s, h0_4⟩ := h_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_s, h1_4⟩ := h_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_s, h2_4⟩ := h_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_s, h3_4⟩ := h_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hB_le_sq : B a ≤ A a ^ 2 := by
      dsimp [A, B]
      nlinarith [sq_nonneg (a 0 : ℤ), sq_nonneg (a 1 : ℤ), sq_nonneg (a 2 : ℤ), sq_nonneg (a 3 : ℤ),
        hB_pos a ha]
    have hA_nn : 0 ≤ A a := by linarith [hA_pos a ha]
    have hB_le : B a ≤ (n : ℤ) ^ 2 := by nlinarith
    have hB_nn : 0 ≤ B a := by linarith [hB_pos a ha]
    have hn2_nn : (0 : ℤ) ≤ (n : ℤ) ^ 2 := by positivity
    have hn3_eq : (n : ℤ) * (n : ℤ) ^ 2 = (n : ℤ) ^ 3 := by ring
    push_cast
    nlinarith
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hbound := hmeta (n ^ 3) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 6) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 6) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 3 : ℕ) : ℝ) ^ (ε / 6) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **76th Unconditional Fiber Reduction ($S_4$-Symmetric Power-Sum Norm $s_1(a)^2 + d s_2(a)^2$)**:
For any $\varepsilon > 0$ and any $d \in \{1, 2, 3\}$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i=0}^3 a_i)^2 + d(\sum_{i=0}^3 a_i^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_first_sq_add_norm_sum_sq_image
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 +
        (d : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h72⟩ := card_four_fourth_powers_le_mul_sum_first_and_sum_sq_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 4) (by positivity)
  let C : ℝ := C₁ * K * (4 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have h_pair_AB : (S.card : ℝ) ≤
      C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
    h72 n hn S hS
  have h_le_fourth : ∀ x : ℤ, 1 ≤ x → x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ ((4 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_s, h0_4⟩ := h_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_s, h1_4⟩ := h_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_s, h2_4⟩ := h_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_s, h3_4⟩ := h_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hA_nn : 0 ≤ A a := by
      have : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
      have : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
      have : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
      have : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
      dsimp [A]; linarith
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hB_le : B a ≤ (n : ℤ) := by dsimp [B]; linarith
    have hd_le : (d : ℤ) ≤ 3 := by rcases hd with rfl | rfl | rfl <;> norm_num
    push_cast
    nlinarith [sq_nonneg (B a)]
  have hM_pos : 1 ≤ 4 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmeta d (4 * n ^ 2) hd hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  have hM_rpow : ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) = (4 : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 4) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((4 * n ^ 2 : ℕ) : ℝ) ^ (ε / 4) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **77th Unconditional Fiber Reduction ($S_4$-Symmetric Weighted 4-Square-Sum Product $\prod_{i=0}^3 (s_2(a) + a_i^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2a_0^2 + a_1^2 + a_2^2 + a_3^2)(a_0^2 + 2a_1^2 + a_2^2 + a_3^2)(a_0^2 + a_1^2 + 2a_2^2 + a_3^2)(a_0^2 + a_1^2 + a_2^2 + 2a_3^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_four_sq_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + 2 * (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + 2 * (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (16 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + 2 * (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + 2 * (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + 2 * (a 3 : ℤ) ^ 2
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_sq : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by
      have : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha1_sq : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by
      have : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha2_sq : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by
      have : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha3_sq : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by
      have : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq)
  have h_sq_le_fourth : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((16 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_pos, h0_sq⟩ := h_sq_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_pos, h1_sq⟩ := h_sq_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_pos, h2_sq⟩ := h_sq_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_pos, h3_sq⟩ := h_sq_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ 2 * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h16_eq : (2 * (n : ℤ)) ^ 4 = ((16 * n ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h16_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ 16 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hM_rpow : ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (16 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **78th Unconditional Fiber Reduction ($S_4$-Symmetric Weighted 4-Linear-Sum Product $\prod_{i=0}^3 (s_1(a) + a_i)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2a_0 + a_1 + a_2 + a_3)(a_0 + 2a_1 + a_2 + a_3)(a_0 + a_1 + 2a_2 + a_3)(a_0 + a_1 + a_2 + 2a_3)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_four_linear_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + 2 * (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + (a 1 : ℤ) + 2 * (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + 2 * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (16 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + 2 * (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + 2 * (a 2 : ℤ) + (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + 2 * (a 3 : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by omega
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by omega
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := by omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by omega
    funext i; fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have h_le_fourth : ∀ x : ℤ, 1 ≤ x → x ≤ x ^ 4 := by
    intro x hx
    have hsq : x ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have h4 : x ^ 2 ≤ x ^ 4 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
    linarith
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((16 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_pos : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
    have h1_pos : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
    have h2_pos : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
    have h3_pos : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
    have h0_4 := h_le_fourth (a 0 : ℤ) h0_pos
    have h1_4 := h_le_fourth (a 1 : ℤ) h1_pos
    have h2_4 := h_le_fourth (a 2 : ℤ) h2_pos
    have h3_4 := h_le_fourth (a 3 : ℤ) h3_pos
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ 2 * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h16_eq : (2 * (n : ℤ)) ^ 4 = ((16 * n ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h16_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ 16 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hM_rpow : ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (16 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **79th Unconditional Fiber Reduction ($S_4$-Symmetric Quartic Power-Sum Form $3 s_1(a)^4 - 2 s_1(a)^2 s_2(a) + s_2(a)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the single $S_4$-symmetric polynomial
$f(a) = 3(\sum_{i=0}^3 a_i)^4 - 2(\sum_{i=0}^3 a_i)^2(\sum_{i=0}^3 a_i^2) + (\sum_{i=0}^3 a_i^2)^2$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_quartic_power_sum_form_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        3 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 -
        2 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h71⟩ := card_four_fourth_powers_le_mul_three_linear_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f71 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) *
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
  let aff : ℤ → ℤ := fun z ↦ 8 * z + 2 * (n : ℤ)
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img : S.image f = (S.image f71).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, f71, aff]
    rw [hn_z]; ring
  have hcard : (S.image f71).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injective _ hinj_aff]
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f71).card : ℝ) := h71 n hn S hS
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hcard]

/-- **80th Unconditional Fiber Reduction ($S_4$-Symmetric Even Power-Sum Norm $s_2(a)^2 + d s_8(a)^2$)**:
For any $\varepsilon > 0$ and any $d \in \{1, 2, 3\}$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i=0}^3 a_i^2)^2 + d(\sum_{i=0}^3 a_i^8)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_sq_add_norm_sum_eighth_image
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
        (d : ℤ) * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h66⟩ := card_four_fourth_powers_le_mul_sum_sq_and_sum_eighth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 8) (by positivity)
  let C : ℝ := C₁ * K * (4 : ℝ) ^ (ε / 8)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  have h_pair_AB : (S.card : ℝ) ≤
      C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
    h66 n hn S hS
  have h_sq_le_fourth : ∀ x : ℤ, 1 ≤ x → x ^ 2 ≤ x ^ 4 := by
    intro x _hx
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]
  have hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ ((4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_sq := h_sq_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    have h1_sq := h_sq_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    have h2_sq := h_sq_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    have h3_sq := h_sq_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hA_nn : 0 ≤ A a := by dsimp [A]; positivity
    have hA_le : A a ≤ (n : ℤ) := by dsimp [A]; linarith
    have hA_sq_le : A a ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    have hn2_le_n4 : (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 :=
      h_sq_le_fourth (n : ℤ) (by exact_mod_cast hn)
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    have hB_le : B a ≤ (n : ℤ) ^ 2 := by
      dsimp [B]
      rw [hn_z]
      have h01 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by positivity
      have h02 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h03 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h12 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h13 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h23 : 0 ≤ (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      nlinarith
    have hB_sq_le : B a ^ 2 ≤ (n : ℤ) ^ 4 := by
      have : ((n : ℤ) ^ 2) ^ 2 = (n : ℤ) ^ 4 := by ring
      nlinarith
    have hd_le : (d : ℤ) ≤ 3 := by rcases hd with rfl | rfl | rfl <;> norm_num
    push_cast
    nlinarith [sq_nonneg (B a)]
  have hM_pos : 1 ≤ 4 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hbound := hmeta d (4 * n ^ 4) hd hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  have hM_rpow : ((4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) = (4 : ℝ) ^ (ε / 8) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 8) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 8) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **81st Unconditional Fiber Reduction ($S_4$-Symmetric 3-Cube-Sum Product $\prod_{i<j<k}(a_i^3 + a_j^3 + a_k^3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^3 + a_1^3 + a_2^3)(a_0^3 + a_1^3 + a_3^3)(a_0^3 + a_2^3 + a_3^3)(a_1^3 + a_2^3 + a_3^3)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_cube_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3) *
        ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3) *
        ((a 0 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3) *
        ((a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_cb : (a 0 : ℕ) ^ 3 = (b 0 : ℕ) ^ 3 := by
      have : (a 0 : ℤ) ^ 3 = (b 0 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha1_cb : (a 1 : ℕ) ^ 3 = (b 1 : ℕ) ^ 3 := by
      have : (a 1 : ℤ) ^ 3 = (b 1 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha2_cb : (a 2 : ℕ) ^ 3 = (b 2 : ℕ) ^ 3 := by
      have : (a 2 : ℤ) ^ 3 = (b 2 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha3_cb : (a 3 : ℕ) ^ 3 = (b 3 : ℕ) ^ 3 := by
      have : (a 3 : ℤ) ^ 3 = (b 3 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha0_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha1_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha2_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha3_cb)
  have h_cb_le_fourth : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 3 ∧ x ^ 3 ≤ x ^ 4 := by
    intro x hx
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : 1 ≤ x ^ 3 := by nlinarith
    have h4 : x ^ 3 * x = x ^ 4 := by ring
    exact ⟨h3, by nlinarith⟩
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_pos, h0_cb⟩ := h_cb_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_pos, h1_cb⟩ := h_cb_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_pos, h2_cb⟩ := h_cb_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_pos, h3_cb⟩ := h_cb_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    exact ⟨hp, by push_cast; exact hle⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  rw [hM_rpow] at hcard
  exact hcard

/-- **82nd Unconditional Fiber Reduction ($S_4$-Symmetric Weighted 4-Cube-Sum Product $\prod_{i=0}^3 (s_3(a) + a_i^3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2a_0^3 + a_1^3 + a_2^3 + a_3^3)(a_0^3 + 2a_1^3 + a_2^3 + a_3^3)(a_0^3 + a_1^3 + 2a_2^3 + a_3^3)(a_0^3 + a_1^3 + a_2^3 + 2a_3^3)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_four_cube_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3) *
        ((a 0 : ℤ) ^ 3 + 2 * (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3) *
        ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + 2 * (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3) *
        ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + 2 * (a 3 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (16 : ℝ) ^ (ε / 4)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 3 + 2 * (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + 2 * (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + 2 * (a 3 : ℤ) ^ 3
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_cb : (a 0 : ℕ) ^ 3 = (b 0 : ℕ) ^ 3 := by
      have : (a 0 : ℤ) ^ 3 = (b 0 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha1_cb : (a 1 : ℕ) ^ 3 = (b 1 : ℕ) ^ 3 := by
      have : (a 1 : ℤ) ^ 3 = (b 1 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha2_cb : (a 2 : ℕ) ^ 3 = (b 2 : ℕ) ^ 3 := by
      have : (a 2 : ℤ) ^ 3 = (b 2 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    have ha3_cb : (a 3 : ℕ) ^ 3 = (b 3 : ℕ) ^ 3 := by
      have : (a 3 : ℤ) ^ 3 = (b 3 : ℤ) ^ 3 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha0_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha1_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha2_cb)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 3 ≠ 0) ha3_cb)
  have h_cb_le_fourth : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 3 ∧ x ^ 3 ≤ x ^ 4 := by
    intro x hx
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : 1 ≤ x ^ 3 := by nlinarith
    have h4 : x ^ 3 * x = x ^ 4 := by ring
    exact ⟨h3, by nlinarith⟩
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((16 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_pos, h0_cb⟩ := h_cb_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_pos, h1_cb⟩ := h_cb_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_pos, h2_cb⟩ := h_cb_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_pos, h3_cb⟩ := h_cb_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ 2 * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h16_eq : (2 * (n : ℤ)) ^ 4 = ((16 * n ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h16_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ 16 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hM_rpow : ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (16 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **83rd Unconditional Fiber Reduction ($S_4$-Symmetric 3-Biquadrate-Sum Product $\prod_{i<j<k}(a_i^4 + a_j^4 + a_k^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4 + a_2^4)(a_0^4 + a_1^4 + a_3^4)(a_0^4 + a_2^4 + a_3^4)(a_1^4 + a_2^4 + a_3^4)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_4 : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by
      have : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha1_4 : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by
      have : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha2_4 : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by
      have : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha3_4 : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      have : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_4)
  have h_fourth_pos : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 4 := by
    intro x hx
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧ L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_pos := h_fourth_pos (a 0 : ℤ) (by exact_mod_cast hpos 0)
    have h1_pos := h_fourth_pos (a 1 : ℤ) (by exact_mod_cast hpos 1)
    have h2_pos := h_fourth_pos (a 2 : ℤ) (by exact_mod_cast hpos 2)
    have h3_pos := h_fourth_pos (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    exact ⟨hp, by push_cast; exact hle⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  rw [hM_rpow] at hcard
  exact hcard

/-- **84th Unconditional Fiber Reduction (Higher Biquadrate Power Sums $(s_8(a), s_{16}(a)) = (\sum a_i^8, \sum a_i^{16})$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs of power sums
$f(a) = (\sum_{i=0}^3 a_i^8, \sum_{i=0}^3 a_i^{16})$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_eighth_and_sum_sixteenth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8,
         (a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h83⟩ := card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f83 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  let f8 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 8 * f83 a
  let mul8 : ℤ → ℤ := fun z ↦ 8 * z
  have hinj_mul8 : Function.Injective mul8 := fun x y hxy ↦ by dsimp [mul8] at hxy; linarith
  have h_img_f8 : S.image f8 = (S.image f83).image mul8 := by
    rw [Finset.image_image]; rfl
  have hcard_f8 : (S.image f83).card = (S.image f8).card := by
    rw [h_img_f8, Finset.card_image_of_injective _ hinj_mul8]
  let g : ℤ × ℤ → ℤ := fun p ↦ 3 * (n : ℤ) ^ 4 - 2 * (n : ℤ) ^ 2 * p.1 + p.1 ^ 2 - 2 * p.2
  have h_img_g : S.image f8 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f8, f83, f, g]
    rw [hn_z]; ring
  have h_le : ((S.image f83).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [hcard_f8, h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f83).card : ℝ) := h83 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **85th Unconditional Fiber Reduction ($S_4$-Symmetric Biquadrate Power-Sum Product $s_8(a) s_{16}(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i=0}^3 a_i^8)(\sum_{i=0}^3 a_i^{16})$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_eighth_mul_sum_sixteenth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) *
        ((a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, h84⟩ := card_four_fourth_powers_le_mul_sum_eighth_and_sum_sixteenth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 12) (by positivity)
  let C : ℝ := C₁ * K
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16
  have h_pair_AB : (S.card : ℝ) ≤
      C₁ * (n : ℝ) ^ (ε / 2) * ((S.image (fun a ↦ (A a, B a))).card : ℝ) :=
    h84 n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h0_2 : 1 ≤ (a 0 : ℤ) ^ 2 := by nlinarith
    have h0_4 : 1 ≤ (a 0 : ℤ) ^ 4 := by nlinarith
    have h0_8 : 1 ≤ (a 0 : ℤ) ^ 8 := by nlinarith
    have h1_8 : 0 ≤ (a 1 : ℤ) ^ 8 := by positivity
    have h2_8 : 0 ≤ (a 2 : ℤ) ^ 8 := by positivity
    have h3_8 : 0 ≤ (a 3 : ℤ) ^ 8 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h0_2 : 1 ≤ (a 0 : ℤ) ^ 2 := by nlinarith
    have h0_4 : 1 ≤ (a 0 : ℤ) ^ 4 := by nlinarith
    have h0_8 : 1 ≤ (a 0 : ℤ) ^ 8 := by nlinarith
    have h0_16 : 1 ≤ (a 0 : ℤ) ^ 16 := by nlinarith
    have h1_16 : 0 ≤ (a 1 : ℤ) ^ 16 := by positivity
    have h2_16 : 0 ≤ (a 2 : ℤ) ^ 16 := by positivity
    have h3_16 : 0 ≤ (a 3 : ℤ) ^ 16 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 6 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have hA_le : A a ≤ (n : ℤ) ^ 2 := by
      dsimp [A]; rw [hn_z]
      have h01 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by positivity
      have h02 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h03 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h12 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
      have h13 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      have h23 : 0 ≤ (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
      nlinarith
    have hB_le_A2 : B a ≤ A a ^ 2 := by
      dsimp [A, B]
      have h01 : 0 ≤ (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 := by positivity
      have h02 : 0 ≤ (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 := by positivity
      have h03 : 0 ≤ (a 0 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 := by positivity
      have h12 : 0 ≤ (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 := by positivity
      have h13 : 0 ≤ (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 := by positivity
      have h23 : 0 ≤ (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 := by positivity
      nlinarith
    have hA_nn : 0 ≤ A a := by linarith [hA_pos a ha]
    have hB_nn : 0 ≤ B a := by linarith [hB_pos a ha]
    have hB_le : B a ≤ (n : ℤ) ^ 4 := by
      have : ((n : ℤ) ^ 2) ^ 2 = (n : ℤ) ^ 4 := by ring
      nlinarith
    have hn4_nn : (0 : ℤ) ≤ (n : ℤ) ^ 4 := by positivity
    have hn6_eq : (n : ℤ) ^ 2 * (n : ℤ) ^ 4 = (n : ℤ) ^ 6 := by ring
    push_cast
    nlinarith
  have hM_pos : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
  have hbound := hmeta (n ^ 6) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 6 : ℕ) : ℝ) ^ (ε / 12) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 12) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 6 : ℕ) : ℝ) ^ (ε / 12) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **86th Unconditional Fiber Reduction ($S_4$-Symmetric Biquadrate Power-Sum Form $(s_8(a) - n^2)^2 - 2 s_{16}(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of the single $S_4$-symmetric polynomial
$f(a) = (\sum_{i=0}^3 a_i^8 - n^2)^2 - 2 \sum_{i=0}^3 a_i^{16}$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_power_sum_form_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8 - (n : ℤ) ^ 2) ^ 2 -
        2 * ((a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h83⟩ := card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f83 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  let aff : ℤ → ℤ := fun z ↦ 8 * z - 2 * (n : ℤ) ^ 4
  have hinj_aff : Function.Injective aff := fun x y hxy ↦ by dsimp [aff] at hxy; linarith
  have h_img : S.image f = (S.image f83).image aff := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, f83, aff]
    rw [hn_z]; ring
  have hcard : (S.image f83).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injective _ hinj_aff]
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f83).card : ℝ) := h83 n hn S hS
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hcard]

/-- **87th Unconditional Fiber Reduction ($S_4$-Symmetric Shifted Linear Product $\prod_{i=0}^3 (a_i + r)$)**:
For any $r \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + r)(a_1 + r)(a_2 + r)(a_3 + r) = r^4 + r^3 e_1(a) + r^2 e_2(a) + r e_3(a) + e_4(a)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_linear_prod_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (r : ℤ)) * ((a 1 : ℤ) + (r : ℤ)) *
        ((a 2 : ℤ) + (r : ℤ)) * ((a 3 : ℤ) + (r : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4)
  have h_r1_pos : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow 4 (r + 1) (by omega)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (r : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (r : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) + (r : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) + (r : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by omega
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by omega
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := by omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by omega
    funext i; fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, _hs⟩ := hS a ha
    have h0_pos : (1 : ℤ) ≤ (a 0 : ℤ) := by exact_mod_cast hpos 0
    have h1_pos : (1 : ℤ) ≤ (a 1 : ℤ) := by exact_mod_cast hpos 1
    have h2_pos : (1 : ℤ) ≤ (a 2 : ℤ) := by exact_mod_cast hpos 2
    have h3_pos : (1 : ℤ) ≤ (a 3 : ℤ) := by exact_mod_cast hpos 3
    have h0_le : (a 0 : ℤ) ≤ (n : ℤ) := by have := (a 0).isLt; omega
    have h1_le : (a 1 : ℤ) ≤ (n : ℤ) := by have := (a 1).isLt; omega
    have h2_le : (a 2 : ℤ) ≤ (n : ℤ) := by have := (a 2).isLt; omega
    have h3_le : (a 3 : ℤ) ≤ (n : ℤ) := by have := (a 3).isLt; omega
    have hr_n : (r : ℤ) ≤ (r : ℤ) * (n : ℤ) := by
      have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; omega
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; omega
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; omega
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have hL1_le : L₁ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h_eq : (((r : ℤ) + 1) * (n : ℤ)) ^ 4 = (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ (r + 1) ^ 4 * n ^ 4 := Nat.mul_pos h_r1_pos (Nat.one_le_pow 4 n hn)
  have hM_rpow : (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) =
      (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_pow n, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta ((r + 1) ^ 4 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **88th Unconditional Fiber Reduction ($S_4$-Symmetric Shifted Square Product $\prod_{i=0}^3 (a_i^2 + r)$)**:
For any $r \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + r)(a_1^2 + r)(a_2^2 + r)(a_3^2 + r) = r^4 + r^3 E_1(a) + r^2 E_2(a) + r E_3(a) + E_4(a)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_sq_prod_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (r : ℤ)) * ((a 1 : ℤ) ^ 2 + (r : ℤ)) *
        ((a 2 : ℤ) ^ 2 + (r : ℤ)) * ((a 3 : ℤ) ^ 2 + (r : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4)
  have h_r1_pos : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow 4 (r + 1) (by omega)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (r : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2 + (r : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 + (r : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 2 + (r : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_sq : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by
      have : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha1_sq : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by
      have : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha2_sq : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by
      have : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have ha3_sq : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by
      have : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq)
  have h_sq_le_fourth : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 := by
    intro x hx
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x]⟩
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    obtain ⟨h0_pos, h0_sq⟩ := h_sq_le_fourth (a 0 : ℤ) (by exact_mod_cast hpos 0)
    obtain ⟨h1_pos, h1_sq⟩ := h_sq_le_fourth (a 1 : ℤ) (by exact_mod_cast hpos 1)
    obtain ⟨h2_pos, h2_sq⟩ := h_sq_le_fourth (a 2 : ℤ) (by exact_mod_cast hpos 2)
    obtain ⟨h3_pos, h3_sq⟩ := h_sq_le_fourth (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hr_n : (r : ℤ) ≤ (r : ℤ) * (n : ℤ) := by
      have hn_z1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h_eq : (((r : ℤ) + 1) * (n : ℤ)) ^ 4 = (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ (r + 1) ^ 4 * n ^ 4 := Nat.mul_pos h_r1_pos (Nat.one_le_pow 4 n hn)
  have hM_rpow : (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) =
      (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_pow n, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta ((r + 1) ^ 4 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **89th Unconditional Fiber Reduction ($S_4$-Symmetric Shifted Biquadrate Product $\prod_{i=0}^3 (a_i^4 + r)$)**:
For any $r \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + r)(a_1^4 + r)(a_2^4 + r)(a_3^4 + r) = r^4 + n r^3 + r^2 \mathcal{E}_2(a) + r \mathcal{E}_3(a) + \mathcal{E}_4(a)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_biquadrate_prod_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (r : ℤ)) * ((a 1 : ℤ) ^ 4 + (r : ℤ)) *
        ((a 2 : ℤ) ^ 4 + (r : ℤ)) * ((a 3 : ℤ) ^ 4 + (r : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4)
  have h_r1_pos : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow 4 (r + 1) (by omega)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (r : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 4 + (r : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 4 + (r : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 4 + (r : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_4 : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by
      have : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha1_4 : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by
      have : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha2_4 : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by
      have : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    have ha3_4 : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      have : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_4)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_4)
  have h_fourth_pos : ∀ x : ℤ, 1 ≤ x → 1 ≤ x ^ 4 := by
    intro x hx
    have h2 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h0_pos := h_fourth_pos (a 0 : ℤ) (by exact_mod_cast hpos 0)
    have h1_pos := h_fourth_pos (a 1 : ℤ) (by exact_mod_cast hpos 1)
    have h2_pos := h_fourth_pos (a 2 : ℤ) (by exact_mod_cast hpos 2)
    have h3_pos := h_fourth_pos (a 3 : ℤ) (by exact_mod_cast hpos 3)
    have hr_n : (r : ℤ) ≤ (r : ℤ) * (n : ℤ) := by
      have hn_z1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ ((r : ℤ) + 1) * (n : ℤ) := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h_eq : (((r : ℤ) + 1) * (n : ℤ)) ^ 4 = (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ (r + 1) ^ 4 * n ^ 4 := Nat.mul_pos h_r1_pos (Nat.one_le_pow 4 n hn)
  have hM_rpow : (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) =
      (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_pow n, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta ((r + 1) ^ 4 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * (((r + 1) ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **90th Unconditional Fiber Reduction (Alternating Elementary Symmetric Pair $(e_4(a) - e_2(a), e_3(a) - e_1(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (e_4(a) - e_2(a), e_3(a) - e_1(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_alternating_pair_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) -
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)),
         ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
          (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) -
          ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h88⟩ := card_four_fourth_powers_le_mul_shifted_sq_prod_image 1 (le_refl 1) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f88 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + ((1 : ℕ) : ℤ)) * ((a 1 : ℤ) ^ 2 + ((1 : ℕ) : ℤ)) *
    ((a 2 : ℤ) ^ 2 + ((1 : ℕ) : ℤ)) * ((a 3 : ℤ) ^ 2 + ((1 : ℕ) : ℤ))
  let g : ℤ × ℤ → ℤ := fun p ↦ (p.1 + 1) ^ 2 + p.2 ^ 2
  have h_img_g : S.image f88 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f88, f, g]
    ring
  have h_le : ((S.image f88).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f88).card : ℝ) := h88 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **91st Unconditional Fiber Reduction ($S_4$-Symmetric Fourth-Power Resolvent Invariant $D_1(a)^4 + D_2(a)^4 + D_3(a)^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_3^2)^4(a_1^2 - a_2^2)^4 + (a_0^2 - a_1^2)^4(a_2^2 - a_3^2)^4 + (a_0^2 - a_2^2)^4(a_3^2 - a_1^2)^4$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_quartic_I_fourth_power_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 4 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 4 +
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 4 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 4 +
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 4 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h25⟩ := card_four_fourth_powers_le_mul_quartic_I_invariant_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f25 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 +
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
    ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2
  let f2 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * f a
  let mul2 : ℤ → ℤ := fun z ↦ 2 * z
  have hinj_mul2 : Function.Injective mul2 := fun x y hxy ↦ by dsimp [mul2] at hxy; linarith
  have h_img_f2 : S.image f2 = (S.image f).image mul2 := by
    rw [Finset.image_image]; rfl
  have hcard_f2 : (S.image f).card = (S.image f2).card := by
    rw [h_img_f2, Finset.card_image_of_injective _ hinj_mul2]
  let isqrt_z : ℤ → ℤ := fun z ↦ (Nat.sqrt z.toNat : ℤ)
  have h_img_isqrt : S.image f25 = (S.image f2).image isqrt_z := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    have h_id : f2 a = (f25 a) ^ 2 := by dsimp [f2, f, f25]; ring
    have h_nn : 0 ≤ f25 a := by dsimp [f25]; positivity
    dsimp [isqrt_z]
    rw [h_id]
    have h_cast : ((f25 a) ^ 2).toNat = (f25 a).toNat ^ 2 := by
      have h_eq : f25 a = ((f25 a).toNat : ℤ) := (Int.toNat_of_nonneg h_nn).symm
      conv_lhs => rw [h_eq]
      exact_mod_cast Int.toNat_natCast ((f25 a).toNat ^ 2)
    rw [h_cast, pow_two, Nat.sqrt_eq, Int.toNat_of_nonneg h_nn]
  have h_le : ((S.image f25).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [hcard_f2, h_img_isqrt]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f25).card : ℝ) := h25 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **92nd Unconditional Fiber Reduction ($S_4$-Symmetric Unsquared Fourth-Power Resolvent Invariant $d_1(a)^4 + d_2(a)^4 + d_3(a)^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_3)^4(a_1 - a_2)^4 + (a_0 - a_1)^4(a_2 - a_3)^4 + (a_0 - a_2)^4(a_3 - a_1)^4$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_unsquared_quartic_I_fourth_power_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 3 : ℤ)) ^ 4 * ((a 1 : ℤ) - (a 2 : ℤ)) ^ 4 +
        ((a 0 : ℤ) - (a 1 : ℤ)) ^ 4 * ((a 2 : ℤ) - (a 3 : ℤ)) ^ 4 +
        ((a 0 : ℤ) - (a 2 : ℤ)) ^ 4 * ((a 3 : ℤ) - (a 1 : ℤ)) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h26⟩ := card_four_fourth_powers_le_mul_unsquared_quartic_I_invariant_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f26 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) - (a 3 : ℤ)) ^ 2 * ((a 1 : ℤ) - (a 2 : ℤ)) ^ 2 +
    ((a 0 : ℤ) - (a 1 : ℤ)) ^ 2 * ((a 2 : ℤ) - (a 3 : ℤ)) ^ 2 +
    ((a 0 : ℤ) - (a 2 : ℤ)) ^ 2 * ((a 3 : ℤ) - (a 1 : ℤ)) ^ 2
  let f2 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ 2 * f a
  let mul2 : ℤ → ℤ := fun z ↦ 2 * z
  have hinj_mul2 : Function.Injective mul2 := fun x y hxy ↦ by dsimp [mul2] at hxy; linarith
  have h_img_f2 : S.image f2 = (S.image f).image mul2 := by
    rw [Finset.image_image]; rfl
  have hcard_f2 : (S.image f).card = (S.image f2).card := by
    rw [h_img_f2, Finset.card_image_of_injective _ hinj_mul2]
  let isqrt_z : ℤ → ℤ := fun z ↦ (Nat.sqrt z.toNat : ℤ)
  have h_img_isqrt : S.image f26 = (S.image f2).image isqrt_z := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    have h_id : f2 a = (f26 a) ^ 2 := by dsimp [f2, f, f26]; ring
    have h_nn : 0 ≤ f26 a := by dsimp [f26]; positivity
    dsimp [isqrt_z]
    rw [h_id]
    have h_cast : ((f26 a) ^ 2).toNat = (f26 a).toNat ^ 2 := by
      have h_eq : f26 a = ((f26 a).toNat : ℤ) := (Int.toNat_of_nonneg h_nn).symm
      conv_lhs => rw [h_eq]
      exact_mod_cast Int.toNat_natCast ((f26 a).toNat ^ 2)
    rw [h_cast, pow_two, Nat.sqrt_eq, Int.toNat_of_nonneg h_nn]
  have h_le : ((S.image f26).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [hcard_f2, h_img_isqrt]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f26).card : ℝ) := h26 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **93rd Unconditional Fiber Reduction (Squared-Variable Alternating Elementary Symmetric Pair $(E_4(a) - E_2(a), E_3(a) - E_1(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (E_4(a) - E_2(a), E_3(a) - E_1(a))$ achieved on $S$, where $E_m$ are the elementary
symmetric polynomials of $(a_0^2, a_1^2, a_2^2, a_3^2)$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_alternating_pair_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 -
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2),
         ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
          (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
          (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
          (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h89⟩ := card_four_fourth_powers_le_mul_shifted_biquadrate_prod_image 1 (le_refl 1) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f89 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + ((1 : ℕ) : ℤ)) * ((a 1 : ℤ) ^ 4 + ((1 : ℕ) : ℤ)) *
    ((a 2 : ℤ) ^ 4 + ((1 : ℕ) : ℤ)) * ((a 3 : ℤ) ^ 4 + ((1 : ℕ) : ℤ))
  let g : ℤ × ℤ → ℤ := fun p ↦ (p.1 + 1) ^ 2 + p.2 ^ 2
  have h_img_g : S.image f89 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f89, f, g]
    ring
  have h_le : ((S.image f89).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f89).card : ℝ) := h89 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **94th Unconditional Fiber Reduction ($S_4$-Symmetric Shifted Eighth-Power Product $\prod_{i=0}^3 (a_i^8 + r)$)**:
For any $r \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^8 + r)(a_1^8 + r)(a_2^8 + r)(a_3^8 + r)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_eighth_prod_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (r : ℤ)) * ((a 1 : ℤ) ^ 8 + (r : ℤ)) *
        ((a 2 : ℤ) ^ 8 + (r : ℤ)) * ((a 3 : ℤ) ^ 8 + (r : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  let C : ℝ := K * (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 8)
  have h_r1_pos : 1 ≤ (r + 1) ^ 4 := Nat.one_le_pow 4 (r + 1) (by omega)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 8 + (r : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 8 + (r : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 8 + (r : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 8 + (r : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_8 : (a 0 : ℕ) ^ 8 = (b 0 : ℕ) ^ 8 := by
      have : (a 0 : ℤ) ^ 8 = (b 0 : ℤ) ^ 8 := by linarith
      exact_mod_cast this
    have ha1_8 : (a 1 : ℕ) ^ 8 = (b 1 : ℕ) ^ 8 := by
      have : (a 1 : ℤ) ^ 8 = (b 1 : ℤ) ^ 8 := by linarith
      exact_mod_cast this
    have ha2_8 : (a 2 : ℕ) ^ 8 = (b 2 : ℕ) ^ 8 := by
      have : (a 2 : ℤ) ^ 8 = (b 2 : ℤ) ^ 8 := by linarith
      exact_mod_cast this
    have ha3_8 : (a 3 : ℕ) ^ 8 = (b 3 : ℕ) ^ 8 := by
      have : (a 3 : ℤ) ^ 8 = (b 3 : ℤ) ^ 8 := by linarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 8 ≠ 0) ha0_8)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 8 ≠ 0) ha1_8)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 8 ≠ 0) ha2_8)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 8 ≠ 0) ha3_8)
  have h_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((r + 1) ^ 4 * n ^ 8 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hs⟩ := hS a ha
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h_eighth : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 8 ∧ (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi1 : (1 : ℤ) ≤ (a i : ℤ) := by exact_mod_cast hpos i
      have hi2 : 1 ≤ (a i : ℤ) ^ 2 := by nlinarith
      have hi4 : 1 ≤ (a i : ℤ) ^ 4 := by nlinarith
      have hi8 : 1 ≤ (a i : ℤ) ^ 8 := by nlinarith
      have h0_4 : 0 ≤ (a 0 : ℤ) ^ 4 := by positivity
      have h1_4 : 0 ≤ (a 1 : ℤ) ^ 4 := by positivity
      have h2_4 : 0 ≤ (a 2 : ℤ) ^ 4 := by positivity
      have h3_4 : 0 ≤ (a 3 : ℤ) ^ 4 := by positivity
      have hi_le_n : (a i : ℤ) ^ 4 ≤ (n : ℤ) := by fin_cases i <;> dsimp <;> linarith
      have hi8_le : (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 2 := by
        have : ((a i : ℤ) ^ 4) ^ 2 = (a i : ℤ) ^ 8 := by ring
        nlinarith
      exact ⟨hi8, hi8_le⟩
    obtain ⟨h0_pos, h0_8⟩ := h_eighth 0
    obtain ⟨h1_pos, h1_8⟩ := h_eighth 1
    obtain ⟨h2_pos, h2_8⟩ := h_eighth 2
    obtain ⟨h3_pos, h3_8⟩ := h_eighth 3
    have hr_n2 : (r : ℤ) ≤ (r : ℤ) * (n : ℤ) ^ 2 := by
      have hn_z1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      have hn_z2 : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by nlinarith
      have hr_z : (0 : ℤ) ≤ (r : ℤ) := by positivity
      nlinarith
    have hL1_pos : 1 ≤ L₁ a := by dsimp [L₁]; linarith
    have hL2_pos : 1 ≤ L₂ a := by dsimp [L₂]; linarith
    have hL3_pos : 1 ≤ L₃ a := by dsimp [L₃]; linarith
    have hL4_pos : 1 ≤ L₄ a := by dsimp [L₄]; linarith
    have hL1_le : L₁ a ≤ ((r : ℤ) + 1) * (n : ℤ) ^ 2 := by dsimp [L₁]; linarith
    have hL2_le : L₂ a ≤ ((r : ℤ) + 1) * (n : ℤ) ^ 2 := by dsimp [L₂]; linarith
    have hL3_le : L₃ a ≤ ((r : ℤ) + 1) * (n : ℤ) ^ 2 := by dsimp [L₃]; linarith
    have hL4_le : L₄ a ≤ ((r : ℤ) + 1) * (n : ℤ) ^ 2 := by dsimp [L₄]; linarith
    obtain ⟨hp, hle⟩ := four_pos_factors_prod_bounds
      hL1_pos hL1_le hL2_pos hL2_le hL3_pos hL3_le hL4_pos hL4_le
    have h_eq : (((r : ℤ) + 1) * (n : ℤ) ^ 2) ^ 4 = (((r + 1) ^ 4 * n ^ 8 : ℕ) : ℤ) := by
      push_cast; ring
    rw [h_eq] at hle
    exact ⟨hp, hle⟩
  have hM_pos : 1 ≤ (r + 1) ^ 4 * n ^ 8 := Nat.mul_pos h_r1_pos (Nat.one_le_pow 8 n hn)
  have hM_rpow : (((r + 1) ^ 4 * n ^ 8 : ℕ) : ℝ) ^ (ε / 8) =
      (((r + 1) ^ 4 : ℕ) : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Nat.cast_pow n, ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 8) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hcard := hmeta ((r + 1) ^ 4 * n ^ 8) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (h_bounds a ha).1) (fun a ha ↦ (h_bounds a ha).2)
  calc (S.card : ℝ)
    _ ≤ K * (((r + 1) ^ 4 * n ^ 8 : ℕ) : ℝ) ^ (ε / 8) * ((S.image f).card : ℝ) := hcard
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **95th Unconditional Fiber Reduction (Biquadrate Alternating Elementary Symmetric Pair $(\mathcal{E}_4(a) - \mathcal{E}_2(a), \mathcal{E}_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$ is
at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (\mathcal{E}_4(a) - \mathcal{E}_2(a), \mathcal{E}_3(a))$ achieved on $S$, where
$\mathcal{E}_m$ are the elementary symmetric polynomials of $(a_0^4, a_1^4, a_2^4, a_3^4)$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_alternating_pair_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 -
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4),
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h94⟩ := card_four_fourth_powers_le_mul_shifted_eighth_prod_image 1 (le_refl 1) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let f94 : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 8 + ((1 : ℕ) : ℤ)) * ((a 1 : ℤ) ^ 8 + ((1 : ℕ) : ℤ)) *
    ((a 2 : ℤ) ^ 8 + ((1 : ℕ) : ℤ)) * ((a 3 : ℤ) ^ 8 + ((1 : ℕ) : ℤ))
  let g : ℤ × ℤ → ℤ := fun p ↦ (p.1 + 1) ^ 2 + (p.2 - (n : ℤ)) ^ 2
  have h_img_g : S.image f94 = (S.image f).image g := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f94, f, g]
    rw [hn_z]; ring
  have h_le : ((S.image f94).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img_g]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f94).card : ℝ) := h94 n hn S hS
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) :=
        mul_le_mul_of_nonneg_left h_le (by positivity)

/-- **Meta-Theorem G (Non-Zero Four-Factor Product Collapse Principle)**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S : \text{Finset } \alpha$,
any $M \ge 1$, and any four maps $L_1, L_2, L_3, L_4 : \alpha \to \mathbb{Z}$, if:
1. $a \mapsto (L_1(a), L_2(a), L_3(a), L_4(a))$ is injective on $S$,
2. for every $a \in S$, $L_1(a) L_2(a) L_3(a) L_4(a) \ne 0$, and
3. for every $a \in S$, $|L_1(a) L_2(a) L_3(a) L_4(a)| \le M$,
then for $f(a) = L_1(a) L_2(a) L_3(a) L_4(a)$:
$$|S| \le K M^\delta |S.\text{image } f|.$$ -/
theorem card_le_mul_four_prod_image_of_inj_ne_zero
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α]
      (M : ℕ) (_hM : 1 ≤ M) (S : Finset α)
      (L₁ L₂ L₃ L₄ : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set α))
      (_hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0)
      (_hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ M),
      let f : α → ℤ := fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a
      (S.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hdiv4⟩ := card_four_linear_prod_fiber_le_rpow δ hδ
  refine ⟨K, hK, fun {α} _ M hM S L₁ L₂ L₃ L₄ hinj hne hle ↦ ?_⟩
  intro f
  have h_fiber : ∀ z ∈ S.image f,
      ((S.filter (fun a ↦ f a = z)).card : ℝ) ≤ K * (M : ℝ) ^ δ := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a₀, ha₀S, rfl⟩
    let Fz := S.filter (fun a ↦ f a = f a₀)
    have hz_ne : f a₀ ≠ 0 := hne a₀ ha₀S
    have hz_abs_le : (f a₀).natAbs ≤ M := hle a₀ ha₀S
    have hinj_Fz : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (Fz : Set α) :=
      hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    exact hdiv4 M hM (f a₀) hz_ne hz_abs_le Fz L₁ L₂ L₃ L₄ hinj_Fz
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
  have h_sum_eq : (S.card : ℝ) =
      ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  calc (S.card : ℝ)
    _ = ∑ z ∈ S.image f, ((S.filter (fun a ↦ f a = z)).card : ℝ) := h_sum_eq
    _ ≤ ∑ _z ∈ S.image f, K * (M : ℝ) ^ δ := Finset.sum_le_sum h_fiber
    _ = ((S.image f).card : ℝ) * (K * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by ring

/-- **96th Fiber Reduction (Vandermonde Difference Product $\prod_{0 \le i < j \le 3} (a_i - a_j)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of the Vandermonde product
$f(a) = (a_0 - a_1)(a_0 - a_2)(a_0 - a_3)(a_1 - a_2)(a_1 - a_3)(a_2 - a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_vandermonde_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) * ((a 0 : ℤ) - (a 2 : ℤ)) * ((a 0 : ℤ) - (a 3 : ℤ)) *
        ((a 1 : ℤ) - (a 2 : ℤ)) * ((a 1 : ℤ) - (a 3 : ℤ)) * ((a 2 : ℤ) - (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 6) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 1 : ℤ) - (a 2 : ℤ)) * ((a 1 : ℤ) - (a 3 : ℤ)) * ((a 2 : ℤ) - (a 3 : ℤ))
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_eq_zero, sub_eq_zero] at hz
    rcases hz with (((h01 | h02) | h03) | ((h12 | h13) | h23))
    · exact hdist a ha 0 1 (by decide) (Fin.ext (by exact_mod_cast h01))
    · exact hdist a ha 0 2 (by decide) (Fin.ext (by exact_mod_cast h02))
    · exact hdist a ha 0 3 (by decide) (Fin.ext (by exact_mod_cast h03))
    · exact hdist a ha 1 2 (by decide) (Fin.ext (by exact_mod_cast h12))
    · exact hdist a ha 1 3 (by decide) (Fin.ext (by exact_mod_cast h13))
    · exact hdist a ha 2 3 (by decide) (Fin.ext (by exact_mod_cast h23))
  have h_diff_abs : ∀ x y : Fin (n + 1), ((x : ℤ) - (y : ℤ)).natAbs ≤ n := by
    intro x y
    have hx := x.isLt
    have hy := y.isLt
    omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 6 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [Int.natAbs_mul]
    have h01 := h_diff_abs (a 0) (a 1)
    have h02 := h_diff_abs (a 0) (a 2)
    have h03 := h_diff_abs (a 0) (a 3)
    have h12 := h_diff_abs (a 1) (a 2)
    have h13 := h_diff_abs (a 1) (a 3)
    have h23 := h_diff_abs (a 2) (a 3)
    calc ((a 0 : ℤ) - (a 1 : ℤ)).natAbs * ((a 0 : ℤ) - (a 2 : ℤ)).natAbs *
          ((a 0 : ℤ) - (a 3 : ℤ)).natAbs *
          (((a 1 : ℤ) - (a 2 : ℤ)).natAbs * ((a 1 : ℤ) - (a 3 : ℤ)).natAbs *
            ((a 2 : ℤ) - (a 3 : ℤ)).natAbs)
      _ ≤ n * n * n * (n * n * n) := by gcongr
      _ = n ^ 6 := by ring
  have hM_pos : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
  have hM_rpow : ((n ^ 6 : ℕ) : ℝ) ^ (ε / 6) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 6) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **97th Fiber Reduction (Squared-Variable Vandermonde Product $\prod_{0 \le i < j \le 3} (a_i^2 - a_j^2)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_1^2)(a_0^2 - a_2^2)(a_0^2 - a_3^2)(a_1^2 - a_2^2)(a_1^2 - a_3^2)(a_2^2 - a_3^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_vandermonde_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 12) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
    ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact sq_diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_eq_zero, sub_eq_zero] at hz
    have h_sq_inj : ∀ i j : Fin 4, (a i : ℤ) ^ 2 = (a j : ℤ) ^ 2 → a i = a j := by
      intro i j hij
      have hnat : (a i : ℕ) ^ 2 = (a j : ℕ) ^ 2 := by exact_mod_cast hij
      exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hnat)
    rcases hz with (((h01 | h02) | h03) | ((h12 | h13) | h23))
    · exact hdist a ha 0 1 (by decide) (h_sq_inj 0 1 h01)
    · exact hdist a ha 0 2 (by decide) (h_sq_inj 0 2 h02)
    · exact hdist a ha 0 3 (by decide) (h_sq_inj 0 3 h03)
    · exact hdist a ha 1 2 (by decide) (h_sq_inj 1 2 h12)
    · exact hdist a ha 1 3 (by decide) (h_sq_inj 1 3 h13)
    · exact hdist a ha 2 3 (by decide) (h_sq_inj 2 3 h23)
  have h_sq_diff_abs : ∀ x y : Fin (n + 1), ((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs ≤ n ^ 2 := by
    intro x y
    have hx : (x : ℤ) ≤ (n : ℤ) := by have := x.isLt; omega
    have hy : (y : ℤ) ≤ (n : ℤ) := by have := y.isLt; omega
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := by positivity
    have hy0 : (0 : ℤ) ≤ (y : ℤ) := by positivity
    have hxp : (x : ℤ) ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    have hyp : (y : ℤ) ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    have hx_nn : 0 ≤ (x : ℤ) ^ 2 := by positivity
    have hy_nn : 0 ≤ (y : ℤ) ^ 2 := by positivity
    omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 12 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [Int.natAbs_mul]
    have h01 := h_sq_diff_abs (a 0) (a 1)
    have h02 := h_sq_diff_abs (a 0) (a 2)
    have h03 := h_sq_diff_abs (a 0) (a 3)
    have h12 := h_sq_diff_abs (a 1) (a 2)
    have h13 := h_sq_diff_abs (a 1) (a 3)
    have h23 := h_sq_diff_abs (a 2) (a 3)
    calc ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2).natAbs * ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2).natAbs *
          ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs *
          (((a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2).natAbs * ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs *
            ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs)
      _ ≤ n ^ 2 * n ^ 2 * n ^ 2 * (n ^ 2 * n ^ 2 * n ^ 2) := by gcongr
      _ = n ^ 12 := by ring
  have hM_pos : 1 ≤ n ^ 12 := Nat.one_le_pow 12 n hn
  have hM_rpow : ((n ^ 12 : ℕ) : ℝ) ^ (ε / 12) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_mul (by positivity)]
    have hexp : (12 : ℝ) * (ε / 12) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 12) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **98th Fiber Reduction (Three-Variable Pairwise Linear Sum Product $(a_0 + a_1)(a_0 + a_2)(a_1 + a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)(a_0 + a_2)(a_1 + a_2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_linear_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 4), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have ha0_z : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have ha1_z : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have ha2_z : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by exact_mod_cast ha0_z
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by exact_mod_cast ha1_z
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := by exact_mod_cast ha2_z
    have hsum_a := (hS a ha).2
    have hsum_b := (hS b hb).2
    rw [Fin.sum_univ_four] at hsum_a hsum_b
    have ha3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [ha0, ha1, ha2] at hsum_a
      omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_pow
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := by
      intro i; exact_mod_cast (hS a ha).1 i
    have hle : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) := by
      intro i; have := (a i).isLt; omega
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 1, hpos 2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ (2 * (n : ℤ)) := by dsimp [L₁]; linarith [hle 0, hle 1]
    have h2_le : L₂ a ≤ (2 * (n : ℤ)) := by dsimp [L₂]; linarith [hle 0, hle 2]
    have h3_le : L₃ a ≤ (2 * (n : ℤ)) := by dsimp [L₃]; linarith [hle 1, hle 2]
    have h4_le : L₄ a ≤ (2 * (n : ℤ)) := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ)) ^ 4 = (((2 * n) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n) ^ 4 := by
    have : 1 ≤ 2 * n := by omega
    exact Nat.one_le_pow 4 (2 * n) this
  have hM_rpow : (((2 * n) ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n) ^ 4 : ℕ) = 16 * n ^ 4 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **99th Fiber Reduction (Three-Variable Pairwise Biquadrate Sum Product $(a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_1^4 + a_2^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_1^4 + a_2^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_biquadrate_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have ha0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have ha0_pow : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast ha0_z
    have ha1_pow : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast ha1_z
    have ha2_pow : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast ha2_z
    have hsum_a := (hS a ha).2
    have hsum_b := (hS b hb).2
    rw [Fin.sum_univ_four] at hsum_a hsum_b
    have ha3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [ha0_pow, ha1_pow, ha2_pow] at hsum_a
      omega
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_pow
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_pow
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_pow
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_pow
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 := by
      intro i
      have hi : 1 ≤ (a i : ℕ) ^ 4 := Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
      exact_mod_cast hi
    have hsum_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hsum := (hS a ha).2
      rw [Fin.sum_univ_four] at hsum
      exact_mod_cast hsum
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 1, hpos 2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith [hpos 2, hpos 3, hsum_z]
    have h2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith [hpos 1, hpos 3, hsum_z]
    have h3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith [hpos 0, hpos 3, hsum_z]
    have h4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; exact_mod_cast hn
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (n : ℤ) ^ 4 = ((n ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **100th Fiber Reduction (Reduced Twelfth-Power Sum $s_{12}(a) + 3 n^2 a_3^4 - 3 n a_3^8$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^{12} + a_1^{12} + a_2^{12} + a_3^{12} + 3 n^2 a_3^4 - 3 n a_3^8$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_twelfth_power_sum_reduced_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12 +
        3 * (n : ℤ) ^ 2 * (a 3 : ℤ) ^ 4 - 3 * (n : ℤ) * (a 3 : ℤ) ^ 8
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_three_biquadrate_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4)
  have hbound := hprod n hn S hS
  have h_ident : ∀ a ∈ S, 3 * g a = (n : ℤ) ^ 3 - f a := by
    intro a ha
    have hsum_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hsum := (hS a ha).2
      rw [Fin.sum_univ_four] at hsum
      exact_mod_cast hsum
    dsimp [g, f]
    rw [← hsum_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ (n : ℤ) ^ 3 - 3 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      linarith [h_ident a ha]
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **101st Fiber Reduction (Sum of Squares of Pairwise Biquadrate Sums $(a_0^4 + a_1^4)^2 + (a_2^4 + a_3^4)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)^2 + (a_2^4 + a_3^4)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_biquadrates_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) ^ 2 + ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective (ε / 2) (by positivity)
  let C : ℝ := K * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 2
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    have h0_n : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast h0
    have h1_n : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast h1
    have h2_n : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast h2
    have h3_n : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by exact_mod_cast h3
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h0_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h1_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h2_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h3_n)
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) ^ 2 +
      (1 : ℤ) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) ^ 2 ≤ ((2 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    dsimp [U₀, U₁, U₂, U₃]
    rw [hn_z]
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4)]
  have hM_pos : 1 ≤ 2 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmaster 1 1 1 (2 * n ^ 2) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hM_pos
    S U₀ U₁ U₂ U₃ hinj hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
      ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 2) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **102nd Fiber Reduction (Squared Biquadrate Hadamard Form $(a_0^4 + a_1^4 - a_2^4 - a_3^4)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4 - a_2^4 - a_3^4)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h101⟩ := card_four_fourth_powers_le_mul_sum_two_biquadrates_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) ^ 2 + ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2
  have hbound := h101 n hn S hS
  have h_ident : ∀ a ∈ S, 2 * g a = (n : ℤ) ^ 2 + f a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 2 * z - (n : ℤ) ^ 2)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      linarith [h_ident a ha]
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **103rd Fiber Reduction (Biquadrate Hadamard Linear Form $a_0^4 + a_1^4 - a_2^4 - a_3^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 + a_1^4 - a_2^4 - a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_linear_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h102⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) ^ 2
  have hbound := h102 n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image (fun z ↦ z ^ 2) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have h_card : (S.image g).card ≤ (S.image f).card := by
    calc (S.image g).card
      _ ≤ ((S.image f).image (fun z ↦ z ^ 2)).card := Finset.card_le_card h_sub
      _ ≤ (S.image f).card := Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **104th Fiber Reduction (Sum of Squares of Mixed Gaussian Norms)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = ((a_0^2 - a_1^2)^2 + (a_0 a_1 + a_2 a_3)^2)^2 + ((a_2^2 - a_3^2)^2 + (a_0 a_1 - a_2 a_3)^2)^2$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_mixed_gaussian_norms_sq_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2) ^ 2 +
        (((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective (ε / 2) (by positivity)
  let C : ℝ := K * (2 : ℝ) ^ (ε / 2)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) - (a 2 : ℤ) * (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) :=
    (mixed_diff_prod_injective n).injOn
  have hle : ∀ a ∈ S,
      (U₀ a ^ 2 + (1 : ℤ) * U₁ a ^ 2) ^ 2 +
      (1 : ℤ) * (U₂ a ^ 2 + (1 : ℤ) * U₃ a ^ 2) ^ 2 ≤ ((2 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have hsum : (U₀ a ^ 2 + U₁ a ^ 2) + (U₂ a ^ 2 + U₃ a ^ 2) = (n : ℤ) := by
      rw [hn_z]; dsimp [U₀, U₁, U₂, U₃]; ring
    push_cast
    nlinarith [sq_nonneg ((U₀ a ^ 2 + U₁ a ^ 2) - (U₂ a ^ 2 + U₃ a ^ 2))]
  have hM_pos : 1 ≤ 2 * n ^ 2 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    omega
  have hbound := hmaster 1 1 1 (2 * n ^ 2) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hM_pos
    S U₀ U₁ U₂ U₃ hinj hle
  have hf_eq : (fun a ↦
      (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) ^ 2 +
      ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2) ^ 2) = f := by
    funext a; dsimp [U₀, U₁, U₂, U₃, f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (by positivity)]
    have hexp : (2 : ℝ) * (ε / 2) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((2 * n ^ 2 : ℕ) : ℝ) ^ (ε / 2) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **105th Fiber Reduction (Mixed Square-Difference Plus Four-Product Form $(a_0^2 - a_1^2)^2 - (a_2^2 - a_3^2)^2 + 4 a_0 a_1 a_2 a_3$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_1^2)^2 - (a_2^2 - a_3^2)^2 + 4 a_0 a_1 a_2 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_diff_plus_four_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 - ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
        4 * (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h15⟩ := card_four_fourth_powers_le_mul_mixed_gaussian_plus_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 +
    ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
  have hbound := h15 n hn S hS
  have h_ident : ∀ a ∈ S, 2 * g a = (n : ℤ) + f a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 2 * z - (n : ℤ))
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      linarith [h_ident a ha]
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **106th Fiber Reduction (Hadamard Cross-Difference Plus Two-Product Form $(a_0^2 - a_1^2)(a_2^2 - a_3^2) + 2 a_0 a_1 a_2 a_3$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_1^2)(a_2^2 - a_3^2) + 2 a_0 a_1 a_2 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_diff_prod_plus_two_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) +
        2 * (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h17⟩ := card_four_fourth_powers_le_mul_hadamard_zsqrt2_plus_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 +
    2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
  have hbound := h17 n hn S hS
  have h_ident : ∀ a ∈ S, g a = (n : ℤ) + 2 * f a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_sub : S.image g ⊆ (S.image f).image (fun z ↦ (n : ℤ) + 2 * z) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
    linarith [h_ident a ha]
  have h_card : (S.image g).card ≤ (S.image f).card := by
    calc (S.image g).card
      _ ≤ ((S.image f).image (fun z ↦ (n : ℤ) + 2 * z)).card := Finset.card_le_card h_sub
      _ ≤ (S.image f).card := Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- Helper lemma: the map $a \mapsto (a_0^2 - a_2^2, a_0 a_2, a_1^2 - a_3^2, a_1 a_3)$ is injective
on $\text{Fin } 4 \to \text{Fin } (n + 1)$. -/
lemma sq_diff_and_prod_pair_injective (n : ℕ) :
    Function.Injective (fun a : Fin 4 → Fin (n + 1) ↦
      ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2,
       (a 0 : ℤ) * (a 2 : ℤ),
       (a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2,
       (a 1 : ℤ) * (a 3 : ℤ))) := by
  intro a b hab
  simp only [Prod.mk.injEq] at hab
  rcases hab with ⟨hd02, hp02, hd13, hp13⟩
  have hsum02_sq : ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2 =
      ((b 0 : ℤ) ^ 2 + (b 2 : ℤ) ^ 2) ^ 2 := by
    calc ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2
      _ = ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) ^ 2 + 4 * ((a 0 : ℤ) * (a 2 : ℤ)) ^ 2 := by ring
      _ = ((b 0 : ℤ) ^ 2 - (b 2 : ℤ) ^ 2) ^ 2 + 4 * ((b 0 : ℤ) * (b 2 : ℤ)) ^ 2 := by
          rw [hd02, hp02]
      _ = ((b 0 : ℤ) ^ 2 + (b 2 : ℤ) ^ 2) ^ 2 := by ring
  have hsum13_sq : ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 =
      ((b 1 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2) ^ 2 := by
    calc ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      _ = ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) ^ 2 + 4 * ((a 1 : ℤ) * (a 3 : ℤ)) ^ 2 := by ring
      _ = ((b 1 : ℤ) ^ 2 - (b 3 : ℤ) ^ 2) ^ 2 + 4 * ((b 1 : ℤ) * (b 3 : ℤ)) ^ 2 := by
          rw [hd13, hp13]
      _ = ((b 1 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2) ^ 2 := by ring
  have hsum02 : (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 + (b 2 : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (a 0 : ℤ), sq_nonneg (a 2 : ℤ), sq_nonneg (b 0 : ℤ), sq_nonneg (b 2 : ℤ)]
  have hsum13 : (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 + (b 3 : ℤ) ^ 2 := by
    nlinarith [sq_nonneg (a 1 : ℤ), sq_nonneg (a 3 : ℤ), sq_nonneg (b 1 : ℤ), sq_nonneg (b 3 : ℤ)]
  have ha0_sq : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
  have ha1_sq : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
  have ha2_sq : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
  have ha3_sq : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
  have h0_nat : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast ha0_sq
  have h1_nat : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast ha1_sq
  have h2_nat : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast ha2_sq
  have h3_nat : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by exact_mod_cast ha3_sq
  funext i
  fin_cases i
  · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h0_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h1_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h2_nat)
  · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) h3_nat)

/-- **107th Fiber Reduction (Cyclotomic $\mathbb{Z}[\zeta_8]$ Norm $N_{\mathbb{Q}(\zeta_8)/\mathbb{Q}}(a_0 + a_1 \zeta_8 + a_2 \zeta_8^2 + a_3 \zeta_8^3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of the cyclotomic field norm
$f(a) = (a_0^2 - a_2^2 + 2 a_1 a_3)^2 + (a_1^2 - a_3^2 - 2 a_0 a_2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_cyclotomic_zeta8_norm_plus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + 2 * (a 1 : ℤ) * (a 3 : ℤ)) ^ 2 +
        ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 - 2 * (a 0 : ℤ) * (a 2 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (3 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + 2 * (a 1 : ℤ) * (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 - 2 * (a 0 : ℤ) * (a 2 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 1 : ℤ) * (a 3 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 + (a 0 : ℤ) * (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    apply sq_diff_and_prod_pair_injective n
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsum : ∀ a ∈ S,
      ((1 : ℕ) : ℤ) * (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) +
      ((2 : ℕ) : ℤ) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2) = ((3 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    rw [hn_z]
    dsimp [U₀, U₁, U₂, U₃]
    ring
  have hbound := hmaster 1 1 1 2 (3 * n) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]; ring
  rw [hf_eq] at hbound
  have h3n_rpow : ((3 * n : ℕ) : ℝ) ^ ε = (3 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((3 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h3n_rpow]; ring

/-- **108th Fiber Reduction (Complementary Cyclotomic $\mathbb{Z}[\zeta_8]$ Norm $(a_0^2 - a_2^2 - a_1 a_3)^2 + (a_1^2 - a_3^2 + a_0 a_2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_2^2 - a_1 a_3)^2 + (a_1^2 - a_3^2 + a_0 a_2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_cyclotomic_zeta8_complementary_norm_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 1 : ℤ) * (a 3 : ℤ)) ^ 2 +
        ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 + (a 0 : ℤ) * (a 2 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h107⟩ := card_four_fourth_powers_le_mul_cyclotomic_zeta8_norm_plus_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + 2 * (a 1 : ℤ) * (a 3 : ℤ)) ^ 2 +
    ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 - 2 * (a 0 : ℤ) * (a 2 : ℤ)) ^ 2
  have hbound := h107 n hn S hS
  have h_ident : ∀ a ∈ S, g a + 2 * f a = 3 * (n : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_sub : S.image g ⊆ (S.image f).image (fun z ↦ 3 * (n : ℤ) - 2 * z) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
    linarith [h_ident a ha]
  have h_card : (S.image g).card ≤ (S.image f).card := by
    calc (S.image g).card
      _ ≤ ((S.image f).image (fun z ↦ 3 * (n : ℤ) - 2 * z)).card := Finset.card_le_card h_sub
      _ ≤ (S.image f).card := Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **109th Fiber Reduction (Conjugate Cyclotomic $\mathbb{Z}[\zeta_8]$ Norm $N_{\mathbb{Q}(\zeta_8)/\mathbb{Q}}(a_0 + a_1 \zeta_8 - a_2 \zeta_8^2 - a_3 \zeta_8^3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_2^2 - 2 a_1 a_3)^2 + (a_1^2 - a_3^2 + 2 a_0 a_2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_cyclotomic_zeta8_norm_minus_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - 2 * (a 1 : ℤ) * (a 3 : ℤ)) ^ 2 +
        ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 + 2 * (a 0 : ℤ) * (a 2 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  let C : ℝ := K * (3 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - 2 * (a 1 : ℤ) * (a 3 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 + 2 * (a 0 : ℤ) * (a 2 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 1 : ℤ) * (a 3 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2 - (a 0 : ℤ) * (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    apply sq_diff_and_prod_pair_injective n
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsum : ∀ a ∈ S,
      ((1 : ℕ) : ℤ) * (U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) +
      ((2 : ℕ) : ℤ) * (U₂ a ^ 2 + ((1 : ℕ) : ℤ) * U₃ a ^ 2) = ((3 * n : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    rw [hn_z]
    dsimp [U₀, U₁, U₂, U₃]
    ring
  have hbound := hmaster 1 1 1 2 (3 * n) (Or.inl rfl) (Or.inl rfl) (by omega) (by omega) (by omega)
    S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((1 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]; ring
  rw [hf_eq] at hbound
  have h3n_rpow : ((3 * n : ℕ) : ℝ) ^ ε = (3 : ℝ) ^ ε * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity)]
  calc (S.card : ℝ)
    _ ≤ K * ((3 * n : ℕ) : ℝ) ^ ε * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [h3n_rpow]; ring

/-- **110th Fiber Reduction (Single Swapped $\mathbb{Z}[\sqrt{-2}]$ Norm $(a_0^2 - a_1^2)^2 + 2 a_2^2 a_3^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_1^2)^2 + 2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_swapped_zsqrt2_norm_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) ^ 2 + 2 * ((a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_two_norm_image_of_injective ε hε
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) * (a 3 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [U₀, U₁, U₂, U₃] at h0 h1 h2 h3
    apply mixed_diff_prod_injective n
    simp only [Prod.mk.injEq]
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsum : ∀ a ∈ S,
      ((1 : ℕ) : ℤ) * (U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) +
      ((1 : ℕ) : ℤ) * (U₂ a ^ 2 + ((2 : ℕ) : ℤ) * U₃ a ^ 2) = (n : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    push_cast
    rw [hn_z]
    dsimp [U₀, U₁, U₂, U₃]
    ring
  have hbound := hmaster 2 2 1 1 n (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
    (by omega) (by omega) hn S U₀ U₁ U₂ U₃ hinj hsum
  have hf_eq : (fun a ↦ U₀ a ^ 2 + ((2 : ℕ) : ℤ) * U₁ a ^ 2) = f := by
    funext a; dsimp [U₀, U₁, f]
  rw [hf_eq] at hbound
  exact hbound

/-- **111th Fiber Reduction (Three-Variable Pairwise Square Sum Product $(a_0^2 + a_1^2)(a_0^2 + a_2^2)(a_1^2 + a_2^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2)(a_0^2 + a_2^2)(a_1^2 + a_2^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_sq_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 8), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have ha0_z : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
    have ha0_sq : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast ha0_z
    have ha1_sq : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast ha1_z
    have ha2_sq : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast ha2_z
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq
    have hsum_a := (hS a ha).2
    have hsum_b := (hS b hb).2
    rw [Fin.sum_univ_four] at hsum_a hsum_b
    have ha3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [ha0, ha1, ha2] at hsum_a
      omega
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_pow
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 := by
      intro i
      have hi : 1 ≤ (a i : ℕ) ^ 2 := Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
      exact_mod_cast hi
    have hle : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℤ) ≤ (n : ℤ) := by have := (a i).isLt; omega
      have hi0 : (0 : ℤ) ≤ (a i : ℤ) := by positivity
      nlinarith
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 1, hpos 2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₁]; linarith [hle 0, hle 1]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₂]; linarith [hle 0, hle 2]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₃]; linarith [hle 1, hle 2]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) ^ 2 := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ) ^ 2) ^ 4 = (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n ^ 2) ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2 : 1 ≤ 2 * n ^ 2 := by omega
    exact Nat.one_le_pow 4 (2 * n ^ 2) h2
  have hM_rpow : (((2 * n ^ 2) ^ 4 : ℕ) : ℝ) ^ (ε / 8) = (16 : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n ^ 2) ^ 4 : ℕ) = 16 * n ^ 8 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 8) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n ^ 2) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **112th Fiber Reduction (Three-Variable Cube Sum Difference $(a_0 + a_1 + a_2)^3 - (a_0^3 + a_1^3 + a_2^3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1 + a_2)^3 - (a_0^3 + a_1^3 + a_2^3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_cube_diff_from_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) ^ 3 -
        ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h98⟩ := card_four_fourth_powers_le_mul_three_linear_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 2 : ℤ))
  have hbound := h98 n hn S hS
  have h_ident : ∀ a ∈ S, f a = 3 * g a := by
    intro a _ha; dsimp [f, g]; ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 3 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, h_ident a ha⟩
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **113th Fiber Reduction (Three-Variable Sixth-Power Sum Difference $(a_0^2 + a_1^2 + a_2^2)^3 - (a_0^6 + a_1^6 + a_2^6)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2 + a_2^2)^3 - (a_0^6 + a_1^6 + a_2^6)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_sixth_diff_from_sq_sum_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 3 -
        ((a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h111⟩ := card_four_fourth_powers_le_mul_three_sq_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
    ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2)
  have hbound := h111 n hn S hS
  have h_ident : ∀ a ∈ S, f a = 3 * g a := by
    intro a _ha; dsimp [f, g]; ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 3 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, h_ident a ha⟩
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **114th Fiber Reduction (Star Product of Biquadrate Pair Sums $(a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have hsum_a : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have hsum_b : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS b hb).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have ha0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have ha3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have ha0_pow : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast ha0_z
    have ha1_pow : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast ha1_z
    have ha2_pow : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast ha2_z
    have ha3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_pow)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_pow)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_pow)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_pow)
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 := by
      intro i
      exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
    have hsum_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 0, hpos 3]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith [hpos 2, hpos 3, hsum_z]
    have h2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith [hpos 1, hpos 3, hsum_z]
    have h3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith [hpos 1, hpos 2, hsum_z]
    have h4_le : L₄ a ≤ (n : ℤ) := by dsimp [L₄]; exact_mod_cast hn
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (n : ℤ) ^ 4 = ((n ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hM_rpow : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **115th Fiber Reduction ($n a_0^8 + \mathcal{E}_3(a)$ Degree-12 Polynomial)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = n a_0^8 + a_0^4 a_1^4 a_2^4 + a_0^4 a_1^4 a_3^4 + a_0^4 a_2^4 a_3^4 + a_1^4 a_2^4 a_3^4$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_biquadrate_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (n : ℤ) * (a 0 : ℤ) ^ 8 +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h114⟩ := card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h114 n hn S hS
  have h_ident : ∀ a ∈ S, f a = g a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_img_eq : S.image f = S.image g := Finset.image_congr h_ident
  rw [h_img_eq]
  exact hbound

/-- **116th Fiber Reduction (Shifted Translation-Difference Product $(n + a_0 - a_1)(n + a_0 - a_2)(n + a_0 - a_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n + a_0 - a_1)(n + a_0 - a_2)(n + a_0 - a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_diff_from_zero_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ)) *
        ((n : ℤ) + (a 0 : ℤ) - (a 2 : ℤ)) *
        ((n : ℤ) + (a 0 : ℤ) - (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 4), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 0 : ℤ) - (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 0 : ℤ) - (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := by
      intro i; exact_mod_cast (hS a ha).1 i
    have hle : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) := by
      intro i; have := (a i).isLt; omega
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hle 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hle 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 0, hle 3]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith [hle 0, hpos 1]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith [hle 0, hpos 2]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith [hle 0, hpos 3]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ)) ^ 4 = (((2 * n) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n) ^ 4 := by
    have : 1 ≤ 2 * n := by omega
    exact Nat.one_le_pow 4 (2 * n) this
  have hM_rpow : (((2 * n) ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n) ^ 4 : ℕ) = 16 * n ^ 4 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **117th Fiber Reduction (Shifted Squared-Difference Product $(n^2 + a_0^2 - a_1^2)(n^2 + a_0^2 - a_2^2)(n^2 + a_0^2 - a_3^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n^2 + a_0^2 - a_1^2)(n^2 + a_0^2 - a_2^2)(n^2 + a_0^2 - a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_sq_diff_from_zero_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) *
        ((n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) *
        ((n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 8), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact sq_diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 := by
      intro i
      exact_mod_cast Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
    have hle : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℤ) ≤ (n : ℤ) := by have := (a i).isLt; omega
      have hi0 : (0 : ℤ) ≤ (a i : ℤ) := by positivity
      nlinarith
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hle 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hle 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 0, hle 3]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₁]; linarith [hle 0, hpos 1]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₂]; linarith [hle 0, hpos 2]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₃]; linarith [hle 0, hpos 3]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) ^ 2 := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ) ^ 2) ^ 4 = (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n ^ 2) ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2 : 1 ≤ 2 * n ^ 2 := by omega
    exact Nat.one_le_pow 4 (2 * n ^ 2) h2
  have hM_rpow : (((2 * n ^ 2) ^ 4 : ℕ) : ℝ) ^ (ε / 8) = (16 : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n ^ 2) ^ 4 : ℕ) = 16 * n ^ 8 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 8) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n ^ 2) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **118th Fiber Reduction (Shifted Traceless Linear Hadamard Product $(2n + Z_1(a))(2n + Z_2(a))(2n + Z_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2n + a_0 + a_1 - a_2 - a_3)(2n + a_0 - a_1 + a_2 - a_3)(2n + a_0 - a_1 - a_2 + a_3)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_linear_hadamard_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * (n : ℤ) + (a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)) *
        (2 * (n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
        (2 * (n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K * (256 : ℝ) ^ (ε / 4), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) + (a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) + (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact hadamard_Z123_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((4 * n) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := by
      intro i; exact_mod_cast (hS a ha).1 i
    have hle : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) := by
      intro i; have := (a i).isLt; omega
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1, hle 2, hle 3]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hle 1, hpos 2, hle 3]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 0, hle 1, hle 2, hpos 3]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ 4 * (n : ℤ) := by dsimp [L₁]; linarith [hle 0, hle 1, hpos 2, hpos 3]
    have h2_le : L₂ a ≤ 4 * (n : ℤ) := by dsimp [L₂]; linarith [hle 0, hpos 1, hle 2, hpos 3]
    have h3_le : L₃ a ≤ 4 * (n : ℤ) := by dsimp [L₃]; linarith [hle 0, hpos 1, hpos 2, hle 3]
    have h4_le : L₄ a ≤ 4 * (n : ℤ) := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (4 * (n : ℤ)) ^ 4 = (((4 * n) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (4 * n) ^ 4 := by
    have : 1 ≤ 4 * n := by omega
    exact Nat.one_le_pow 4 (4 * n) this
  have hM_rpow : (((4 * n) ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (256 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have h256 : ((4 * n) ^ 4 : ℕ) = 256 * n ^ 4 := by ring
    rw [h256, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((4 * n) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **119th Fiber Reduction (Shifted Traceless Quadratic Hadamard Product $(2n^2 + L_1(a))(2n^2 + L_2(a))(2n^2 + L_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (2n^2 + a_0^2 + a_1^2 - a_2^2 - a_3^2)(2n^2 + a_0^2 - a_1^2 + a_2^2 - a_3^2)(2n^2 + a_0^2 - a_1^2 - a_2^2 + a_3^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_sq_hadamard_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        (2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        (2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  refine ⟨K * (256 : ℝ) ^ (ε / 8), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (n : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact hadamard_L123_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((4 * n ^ 2) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 := by
      intro i
      exact_mod_cast Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
    have hle : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℤ) ≤ (n : ℤ) := by have := (a i).isLt; omega
      have hi0 : (0 : ℤ) ≤ (a i : ℤ) := by positivity
      nlinarith
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1, hle 2, hle 3]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hle 1, hpos 2, hle 3]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 0, hle 1, hle 2, hpos 3]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; omega
    have h1_le : L₁ a ≤ 4 * (n : ℤ) ^ 2 := by dsimp [L₁]; linarith [hle 0, hle 1, hpos 2, hpos 3]
    have h2_le : L₂ a ≤ 4 * (n : ℤ) ^ 2 := by dsimp [L₂]; linarith [hle 0, hpos 1, hle 2, hpos 3]
    have h3_le : L₃ a ≤ 4 * (n : ℤ) ^ 2 := by dsimp [L₃]; linarith [hle 0, hpos 1, hpos 2, hle 3]
    have h4_le : L₄ a ≤ 4 * (n : ℤ) ^ 2 := by
      dsimp [L₄]
      have hn_z : (1 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 n hn
      linarith
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (4 * (n : ℤ) ^ 2) ^ 4 = (((4 * n ^ 2) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (4 * n ^ 2) ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h4 : 1 ≤ 4 * n ^ 2 := by omega
    exact Nat.one_le_pow 4 (4 * n ^ 2) h4
  have hM_rpow : (((4 * n ^ 2) ^ 4 : ℕ) : ℝ) ^ (ε / 8) = (256 : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    have h256 : ((4 * n ^ 2) ^ 4 : ℕ) = 256 * n ^ 8 := by ring
    rw [h256, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 8) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((4 * n ^ 2) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **120th Fiber Reduction (Shifted Biquadrate Hadamard Product $(n + B_1(a))(n + B_2(a))(n + B_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n + a_0^4 + a_1^4 - a_2^4 - a_3^4)(n + a_0^4 - a_1^4 + a_2^4 - a_3^4)(n + a_0^4 - a_1^4 - a_2^4 + a_3^4)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_shifted_biquadrate_hadamard_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) + (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((n : ℤ) + (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((n : ℤ) + (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h114⟩ := card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h114 n hn S hS
  have h_ident : ∀ a ∈ S, f a = 8 * g a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 8 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, h_ident a ha⟩
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **121st Fiber Reduction (Four-Factor Linear Pair-Sum Product $(a_0 + a_1)(a_0 + a_2)(a_1 + a_2)(a_0 + a_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)(a_0 + a_2)(a_1 + a_2)(a_0 + a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_four_linear_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) *
        ((a 1 : ℤ) + (a 2 : ℤ)) * ((a 0 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 4), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 3 : ℤ)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ha b _hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_z : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have ha1_z : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have ha2_z : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have ha3_z : (a 3 : ℤ) = (b 3 : ℤ) := by linarith
    have ha0 : (a 0 : ℕ) = (b 0 : ℕ) := by exact_mod_cast ha0_z
    have ha1 : (a 1 : ℕ) = (b 1 : ℕ) := by exact_mod_cast ha1_z
    have ha2 : (a 2 : ℕ) = (b 2 : ℕ) := by exact_mod_cast ha2_z
    have ha3 : (a 3 : ℕ) = (b 3 : ℕ) := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext ha0
    · exact Fin.ext ha1
    · exact Fin.ext ha2
    · exact Fin.ext ha3
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := by
      intro i; exact_mod_cast (hS a ha).1 i
    have hle : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) := by
      intro i; have := (a i).isLt; omega
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 1, hpos 2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; linarith [hpos 0, hpos 3]
    have h1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith [hle 0, hle 1]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith [hle 0, hle 2]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith [hle 1, hle 2]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) := by dsimp [L₄]; linarith [hle 0, hle 3]
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ)) ^ 4 = (((2 * n) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n) ^ 4 := by
    have : 1 ≤ 2 * n := by omega
    exact Nat.one_le_pow 4 (2 * n) this
  have hM_rpow : (((2 * n) ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n) ^ 4 : ℕ) = 16 * n ^ 4 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **122nd Fiber Reduction (Four-Factor Square Pair-Sum Product $(a_0^2 + a_1^2)(a_0^2 + a_2^2)(a_1^2 + a_2^2)(a_0^2 + a_3^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2)(a_0^2 + a_2^2)(a_1^2 + a_2^2)(a_0^2 + a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_four_sq_pair_sum_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  refine ⟨K * (16 : ℝ) ^ (ε / 8), by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ha b _hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, h4⟩
    dsimp [L₁, L₂, L₃, L₄] at h1 h2 h3 h4
    have ha0_z : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
    have ha3_z : (a 3 : ℤ) ^ 2 = (b 3 : ℤ) ^ 2 := by linarith
    have ha0_sq : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast ha0_z
    have ha1_sq : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast ha1_z
    have ha2_sq : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast ha2_z
    have ha3_sq : (a 3 : ℕ) ^ 2 = (b 3 : ℕ) ^ 2 := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha0_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha1_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha2_sq)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) ha3_sq)
  have hbounds : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hpos : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 := by
      intro i
      exact_mod_cast Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
    have hle : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℤ) ≤ (n : ℤ) := by have := (a i).isLt; omega
      have hi0 : (0 : ℤ) ≤ (a i : ℤ) := by positivity
      nlinarith
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [hpos 0, hpos 1]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [hpos 0, hpos 2]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [hpos 1, hpos 2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; linarith [hpos 0, hpos 3]
    have h1_le : L₁ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₁]; linarith [hle 0, hle 1]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₂]; linarith [hle 0, hle 2]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₃]; linarith [hle 1, hle 2]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) ^ 2 := by dsimp [L₄]; linarith [hle 0, hle 3]
    obtain ⟨hp, hle_p⟩ := four_pos_factors_prod_bounds
      h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    have h_eq : (2 * (n : ℤ) ^ 2) ^ 4 = (((2 * n ^ 2) ^ 4 : ℕ) : ℤ) := by push_cast; ring
    rw [h_eq] at hle_p
    exact ⟨hp, hle_p⟩
  have hM_pos : 1 ≤ (2 * n ^ 2) ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2 : 1 ≤ 2 * n ^ 2 := by omega
    exact Nat.one_le_pow 4 (2 * n ^ 2) h2
  have hM_rpow : (((2 * n ^ 2) ^ 4 : ℕ) : ℝ) ^ (ε / 8) = (16 : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    have h16 : ((2 * n ^ 2) ^ 4 : ℕ) = 16 * n ^ 8 := by ring
    rw [h16, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 8) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n ^ 2) ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hbounds a ha).1) (fun a ha ↦ (hbounds a ha).2)
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **123rd Fiber Reduction (Three-Difference Product $(a_0 - a_1)(a_0 - a_2)(a_0 - a_3)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 - a_1)(a_0 - a_2)(a_0 - a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_diff_from_zero_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) - (a 1 : ℤ)) * ((a 0 : ℤ) - (a 2 : ℤ)) * ((a 0 : ℤ) - (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 3) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_one, mul_eq_zero, sub_eq_zero] at hz
    rcases hz with ((h01 | h02) | h03)
    · exact hdist a ha 0 1 (by decide) (Fin.ext (by exact_mod_cast h01))
    · exact hdist a ha 0 2 (by decide) (Fin.ext (by exact_mod_cast h02))
    · exact hdist a ha 0 3 (by decide) (Fin.ext (by exact_mod_cast h03))
  have h_diff_abs : ∀ x y : Fin (n + 1), ((x : ℤ) - (y : ℤ)).natAbs ≤ n := by
    intro x y; have hx := x.isLt; have hy := y.isLt; omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 3 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have h01 := h_diff_abs (a 0) (a 1)
    have h02 := h_diff_abs (a 0) (a 2)
    have h03 := h_diff_abs (a 0) (a 3)
    calc ((a 0 : ℤ) - (a 1 : ℤ)).natAbs * ((a 0 : ℤ) - (a 2 : ℤ)).natAbs *
          ((a 0 : ℤ) - (a 3 : ℤ)).natAbs
      _ ≤ n * n * n := by gcongr
      _ = n ^ 3 := by ring
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 3) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **124th Fiber Reduction (Squared-Difference Star Product $(a_0^2 - a_1^2)(a_0^2 - a_2^2)(a_0^2 - a_3^2)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 - a_1^2)(a_0^2 - a_2^2)(a_0^2 - a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_diff_from_zero_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 6) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    exact sq_diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_one, mul_eq_zero, sub_eq_zero] at hz
    have h_sq_inj : ∀ i j : Fin 4, (a i : ℤ) ^ 2 = (a j : ℤ) ^ 2 → a i = a j := by
      intro i j hij
      have hnat : (a i : ℕ) ^ 2 = (a j : ℕ) ^ 2 := by exact_mod_cast hij
      exact Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) hnat)
    rcases hz with ((h01 | h02) | h03)
    · exact hdist a ha 0 1 (by decide) (h_sq_inj 0 1 h01)
    · exact hdist a ha 0 2 (by decide) (h_sq_inj 0 2 h02)
    · exact hdist a ha 0 3 (by decide) (h_sq_inj 0 3 h03)
  have h_sq_diff_abs : ∀ x y : Fin (n + 1), ((x : ℤ) ^ 2 - (y : ℤ) ^ 2).natAbs ≤ n ^ 2 := by
    intro x y
    have hx : (x : ℤ) ≤ (n : ℤ) := by have := x.isLt; omega
    have hy : (y : ℤ) ≤ (n : ℤ) := by have := y.isLt; omega
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := by positivity
    have hy0 : (0 : ℤ) ≤ (y : ℤ) := by positivity
    have hxp : (x : ℤ) ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    have hyp : (y : ℤ) ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by push_cast; nlinarith
    have hx_nn : 0 ≤ (x : ℤ) ^ 2 := by positivity
    have hy_nn : 0 ≤ (y : ℤ) ^ 2 := by positivity
    omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 6 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have h01 := h_sq_diff_abs (a 0) (a 1)
    have h02 := h_sq_diff_abs (a 0) (a 2)
    have h03 := h_sq_diff_abs (a 0) (a 3)
    calc ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2).natAbs * ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2).natAbs *
          ((a 0 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs
      _ ≤ n ^ 2 * n ^ 2 * n ^ 2 := by gcongr
      _ = n ^ 6 := by ring
  have hM_pos : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
  have hM_rpow : ((n ^ 6 : ℕ) : ℝ) ^ (ε / 6) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 6) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **125th Fiber Reduction (Biquadrate-Difference Star Product $(a_0^4 - a_1^4)(a_0^4 - a_2^4)(a_0^4 - a_3^4)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 - a_1^4)(a_0^4 - a_2^4)(a_0^4 - a_3^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_diff_from_zero_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 3) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have hsum_a : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have hsum_b : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS b hb).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have ha0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have ha3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have ha0_p : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast ha0_z
    have ha1_p : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast ha1_z
    have ha2_p : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast ha2_z
    have ha3_p : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_p)
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_one, mul_eq_zero, sub_eq_zero] at hz
    have h_p4_inj : ∀ i j : Fin 4, (a i : ℤ) ^ 4 = (a j : ℤ) ^ 4 → a i = a j := by
      intro i j hij
      have hnat : (a i : ℕ) ^ 4 = (a j : ℕ) ^ 4 := by exact_mod_cast hij
      exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) hnat)
    rcases hz with ((h01 | h02) | h03)
    · exact hdist a ha 0 1 (by decide) (h_p4_inj 0 1 h01)
    · exact hdist a ha 0 2 (by decide) (h_p4_inj 0 2 h02)
    · exact hdist a ha 0 3 (by decide) (h_p4_inj 0 3 h03)
  have h_p4_diff_abs : ∀ a ∈ S, ∀ i j : Fin 4,
      ((a i : ℤ) ^ 4 - (a j : ℤ) ^ 4).natAbs ≤ n := by
    intro a ha i j
    have hsum_a := (hS a ha).2
    have hi_le : (a i : ℕ) ^ 4 ≤ n :=
      (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum_a
    have hj_le : (a j : ℕ) ^ 4 ≤ n :=
      (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum_a
    have hi_z : (a i : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hi_le
    have hj_z : (a j : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hj_le
    have hi_nn : 0 ≤ (a i : ℤ) ^ 4 := by positivity
    have hj_nn : 0 ≤ (a j : ℤ) ^ 4 := by positivity
    omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 3 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have h01 := h_p4_diff_abs a ha 0 1
    have h02 := h_p4_diff_abs a ha 0 2
    have h03 := h_p4_diff_abs a ha 0 3
    calc ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4).natAbs * ((a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4).natAbs *
          ((a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs
      _ ≤ n * n * n := by gcongr
      _ = n ^ 3 := by ring
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 3) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **126th Fiber Reduction (Biquadrate Vandermonde Product $\prod_{0 \le i < j \le 3} (a_i^4 - a_j^4)$ on Distinct-Coordinate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with pairwise distinct
coordinates ($\forall a \in S, \forall i \ne j, a_i \ne a_j$), the cardinality of $S$ is at most
$C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 - a_1^4)(a_0^4 - a_2^4)(a_0^4 - a_3^4)(a_1^4 - a_2^4)(a_1^4 - a_3^4)(a_2^4 - a_3^4)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_vandermonde_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hdist : ∀ a ∈ S, ∀ i j : Fin 4, i ≠ j → a i ≠ a j),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 6) (by positivity)
  refine ⟨K, hK, fun n hn S hS hdist ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4)
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have hsum_a : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have hsum_b : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS b hb).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have ha0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have ha3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have ha0_p : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast ha0_z
    have ha1_p : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast ha1_z
    have ha2_p : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast ha2_z
    have ha3_p : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_p)
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha hz
    dsimp [L₁, L₂, L₃, L₄] at hz
    simp only [mul_eq_zero, sub_eq_zero] at hz
    have h_p4_inj : ∀ i j : Fin 4, (a i : ℤ) ^ 4 = (a j : ℤ) ^ 4 → a i = a j := by
      intro i j hij
      have hnat : (a i : ℕ) ^ 4 = (a j : ℕ) ^ 4 := by exact_mod_cast hij
      exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) hnat)
    rcases hz with (((h01 | h02) | h03) | ((h12 | h13) | h23))
    · exact hdist a ha 0 1 (by decide) (h_p4_inj 0 1 h01)
    · exact hdist a ha 0 2 (by decide) (h_p4_inj 0 2 h02)
    · exact hdist a ha 0 3 (by decide) (h_p4_inj 0 3 h03)
    · exact hdist a ha 1 2 (by decide) (h_p4_inj 1 2 h12)
    · exact hdist a ha 1 3 (by decide) (h_p4_inj 1 3 h13)
    · exact hdist a ha 2 3 (by decide) (h_p4_inj 2 3 h23)
  have h_p4_diff_abs : ∀ a ∈ S, ∀ i j : Fin 4,
      ((a i : ℤ) ^ 4 - (a j : ℤ) ^ 4).natAbs ≤ n := by
    intro a ha i j
    have hsum_a := (hS a ha).2
    have hi_le : (a i : ℕ) ^ 4 ≤ n :=
      (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum_a
    have hj_le : (a j : ℕ) ^ 4 ≤ n :=
      (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum_a
    have hi_z : (a i : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hi_le
    have hj_z : (a j : ℤ) ^ 4 ≤ (n : ℤ) := by exact_mod_cast hj_le
    have hi_nn : 0 ≤ (a i : ℤ) ^ 4 := by positivity
    have hj_nn : 0 ≤ (a j : ℤ) ^ 4 := by positivity
    omega
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 6 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [Int.natAbs_mul]
    have h01 := h_p4_diff_abs a ha 0 1
    have h02 := h_p4_diff_abs a ha 0 2
    have h03 := h_p4_diff_abs a ha 0 3
    have h12 := h_p4_diff_abs a ha 1 2
    have h13 := h_p4_diff_abs a ha 1 3
    have h23 := h_p4_diff_abs a ha 2 3
    calc ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4).natAbs * ((a 0 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4).natAbs *
          ((a 0 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs *
          (((a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4).natAbs * ((a 1 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs *
            ((a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs)
      _ ≤ n * n * n * (n * n * n) := by gcongr
      _ = n ^ 6 := by ring
  have hM_pos : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
  have hM_rpow : ((n ^ 6 : ℕ) : ℝ) ^ (ε / 6) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 6) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **127th Fiber Reduction (Traceless Linear Hadamard Product $Z_1(a) Z_2(a) Z_3(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0 + a_1 - a_2 - a_3)(a_0 - a_1 + a_2 - a_3)(a_0 - a_1 - a_2 + a_3) \ne 0$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1 - a_2 - a_3)(a_0 - a_1 + a_2 - a_3)(a_0 - a_1 - a_2 + a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_linear_hadamard_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 3) (by positivity)
  refine ⟨K * (8 : ℝ) ^ (ε / 3), by positivity, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    exact hadamard_Z123_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext h1 (Prod.ext h2 h3))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    rw [mul_one]
    exact hnondeg a ha
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ (2 * n) ^ 3 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have h0 := (a 0).isLt
    have h1 := (a 1).isLt
    have h2 := (a 2).isLt
    have h3 := (a 3).isLt
    have hZ1 : ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)).natAbs ≤ 2 * n := by omega
    have hZ2 : ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)).natAbs ≤ 2 * n := by omega
    have hZ3 : ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)).natAbs ≤ 2 * n := by omega
    calc ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)).natAbs *
          ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)).natAbs *
          ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)).natAbs
      _ ≤ (2 * n) * (2 * n) * (2 * n) := by gcongr
      _ = (2 * n) ^ 3 := by ring
  have hM_pos : 1 ≤ (2 * n) ^ 3 := by
    have : 1 ≤ 2 * n := by omega
    exact Nat.one_le_pow 3 (2 * n) this
  have hM_rpow : (((2 * n) ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (8 : ℝ) ^ (ε / 3) * (n : ℝ) ^ ε := by
    have h8 : ((2 * n) ^ 3 : ℕ) = 8 * n ^ 3 := by ring
    rw [h8, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 3) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n) ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **128th Fiber Reduction (Symmetric Cubic Power-Sum Form $s_1(a)^3 - 6 s_1(a) s_2(a) + 8 s_3(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0 + a_1 - a_2 - a_3)(a_0 - a_1 + a_2 - a_3)(a_0 - a_1 - a_2 + a_3) \ne 0$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum a_i)^3 - 6(\sum a_i)(\sum a_i^2) + 8(\sum a_i^3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_one_two_three_cubic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 3 -
        6 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
        8 * ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h127⟩ := card_four_fourth_powers_le_mul_linear_hadamard_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) - (a 3 : ℤ)) *
    ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) *
    ((a 0 : ℤ) - (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ))
  have hbound := h127 n hn S hS hnondeg
  have h_ident : ∀ a ∈ S, f a = 3 * g a := by
    intro a _ha; dsimp [f, g]; ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 3 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, h_ident a ha⟩
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **129th Fiber Reduction (Traceless Quadratic Hadamard Product $L_1(a) L_2(a) L_3(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0^2 + a_1^2 - a_2^2 - a_3^2)(a_0^2 - a_1^2 + a_2^2 - a_3^2)(a_0^2 - a_1^2 - a_2^2 + a_3^2) \ne 0$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2 - a_2^2 - a_3^2)(a_0^2 - a_1^2 + a_2^2 - a_3^2)(a_0^2 - a_1^2 - a_2^2 + a_3^2)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_hadamard_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 6) (by positivity)
  refine ⟨K * (8 : ℝ) ^ (ε / 6), by positivity, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    exact hadamard_L123_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
      (Prod.ext h1 (Prod.ext h2 h3))
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    rw [mul_one]
    exact hnondeg a ha
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ (2 * n ^ 2) ^ 3 := by
    intro a _ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have h_sq_le : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 2 ∧ (a i : ℤ) ^ 2 ≤ ((n ^ 2 : ℕ) : ℤ) := by
      intro i
      refine ⟨by positivity, ?_⟩
      have hi : (a i : ℤ) ≤ (n : ℤ) := by have := (a i).isLt; omega
      have hi0 : (0 : ℤ) ≤ (a i : ℤ) := by positivity
      push_cast; nlinarith
    obtain ⟨h0_nn, h0_le⟩ := h_sq_le 0
    obtain ⟨h1_nn, h1_le⟩ := h_sq_le 1
    obtain ⟨h2_nn, h2_le⟩ := h_sq_le 2
    obtain ⟨h3_nn, h3_le⟩ := h_sq_le 3
    have hL1 : ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs ≤
        2 * n ^ 2 := by omega
    have hL2 : ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs ≤
        2 * n ^ 2 := by omega
    have hL3 : ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2).natAbs ≤
        2 * n ^ 2 := by omega
    calc ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs *
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2).natAbs *
          ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2).natAbs
      _ ≤ (2 * n ^ 2) * (2 * n ^ 2) * (2 * n ^ 2) := by gcongr
      _ = (2 * n ^ 2) ^ 3 := by ring
  have hM_pos : 1 ≤ (2 * n ^ 2) ^ 3 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    have h2 : 1 ≤ 2 * n ^ 2 := by omega
    exact Nat.one_le_pow 3 (2 * n ^ 2) h2
  have hM_rpow : (((2 * n ^ 2) ^ 3 : ℕ) : ℝ) ^ (ε / 6) = (8 : ℝ) ^ (ε / 6) * (n : ℝ) ^ ε := by
    have h8 : ((2 * n ^ 2) ^ 3 : ℕ) = 8 * n ^ 6 := by ring
    rw [h8, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta ((2 * n ^ 2) ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  linarith

/-- **130th Fiber Reduction (Symmetric Power-Sum Form $s_2(a)^3 - 6 n s_2(a) + 8 s_6(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0^2 + a_1^2 - a_2^2 - a_3^2)(a_0^2 - a_1^2 + a_2^2 - a_3^2)(a_0^2 - a_1^2 - a_2^2 + a_3^2) \ne 0$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum a_i^2)^3 - 6 n (\sum a_i^2) + 8 (\sum a_i^6)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_two_six_cubic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 3 -
        6 * (n : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
        8 * ((a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h129⟩ := card_four_fourth_powers_le_mul_sq_hadamard_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  have hbound := h129 n hn S hS hnondeg
  have h_ident : ∀ a ∈ S, f a = 3 * g a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 3 * z)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      exact ⟨a, ha, h_ident a ha⟩
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **131st Fiber Reduction (Traceless Biquadrate Hadamard Product $B_1(a) B_2(a) B_3(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0^4 + a_1^4 - a_2^4 - a_3^4)(a_0^4 - a_1^4 + a_2^4 - a_3^4)(a_0^4 - a_1^4 - a_2^4 + a_3^4) \ne 0$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4 - a_2^4 - a_3^4)(a_0^4 - a_1^4 + a_2^4 - a_3^4)(a_0^4 - a_1^4 - a_2^4 + a_3^4)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero (ε / 3) (by positivity)
  refine ⟨K, hK, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3, _h4⟩
    dsimp [L₁, L₂, L₃] at h1 h2 h3
    have hsum_a : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have hsum_b : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS b hb).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have ha0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have ha1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have ha2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have ha3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have ha0_p : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast ha0_z
    have ha1_p : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast ha1_z
    have ha2_p : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast ha2_z
    have ha3_p : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast ha3_z
    funext i
    fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha0_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha1_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha2_p)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) ha3_p)
  have hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≠ 0 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    rw [mul_one]
    exact hnondeg a ha
  have hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * L₄ a).natAbs ≤ n ^ 3 := by
    intro a ha
    dsimp [L₁, L₂, L₃, L₄]
    simp only [mul_one, Int.natAbs_mul]
    have hsum_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      have hs := (hS a ha).2; rw [Fin.sum_univ_four] at hs; exact_mod_cast hs
    have h0_nn : 0 ≤ (a 0 : ℤ) ^ 4 := by positivity
    have h1_nn : 0 ≤ (a 1 : ℤ) ^ 4 := by positivity
    have h2_nn : 0 ≤ (a 2 : ℤ) ^ 4 := by positivity
    have h3_nn : 0 ≤ (a 3 : ℤ) ^ 4 := by positivity
    have hB1 : ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs ≤ n := by
      omega
    have hB2 : ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs ≤ n := by
      omega
    have hB3 : ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4).natAbs ≤ n := by
      omega
    calc ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs *
          ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4).natAbs *
          ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4).natAbs
      _ ≤ n * n * n := by gcongr
      _ = n ^ 3 := by ring
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 3) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  have hbound := hmeta (n ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj_S hne hle
  have hf_eq : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [hf_eq, hM_rpow] at hbound
  exact hbound

/-- **132nd Fiber Reduction (Symmetric Twelfth- and Eighth-Power Sum Linear Combination $8 s_{12}(a) - 6 n s_8(a)$ on Non-Degenerate Representations)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$ with
$(a_0^4 + a_1^4 - a_2^4 - a_3^4)(a_0^4 - a_1^4 + a_2^4 - a_3^4)(a_0^4 - a_1^4 - a_2^4 + a_3^4) \ne 0$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 8(a_0^{12} + a_1^{12} + a_2^{12} + a_3^{12}) - 6 n (a_0^8 + a_1^8 + a_2^8 + a_3^8)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_eight_twelve_linear_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (_hnondeg : ∀ a ∈ S,
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ≠ 0),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        8 * ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) -
        6 * (n : ℤ) * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h131⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS hnondeg ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h131 n hn S hS hnondeg
  have h_ident : ∀ a ∈ S, (n : ℤ) ^ 3 + f a = 3 * g a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ 3 * z - (n : ℤ) ^ 3)
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz ⊢
      rcases hz with ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      linarith [h_ident a ha]
    · intro z₁ _hz₁ z₂ _hz₂ h
      linarith
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

end Erdos322
