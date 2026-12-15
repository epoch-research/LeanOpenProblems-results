import Submission.HeronReduction

/-!
# Unconditional Power-Sum and Elementary Symmetric Collapse on $S_4(n)$
-/

namespace Erdos322

/-- **133rd Fiber Reduction (Sum of Squares of Pairwise Biquadrate Sums $(a_0^4 + a_2^4)^2 + (a_1^4 + a_3^4)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_2^4)^2 + (a_1^4 + a_3^4)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_biquadrates_02_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ^ 2 + ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective (ε / 2) (by positivity)
  let C : ℝ := K * (2 : ℝ) ^ (ε / 2)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 2
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h2, h1, h3⟩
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
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4)]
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

/-- **134th Fiber Reduction (Second Biquadrate Hadamard Linear Form $a_0^4 - a_1^4 + a_2^4 - a_3^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 - a_1^4 + a_2^4 - a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_B2_linear_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h133⟩ := card_four_fourth_powers_le_mul_sum_two_biquadrates_02_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ^ 2 + ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2
  have hbound := h133 n hn S hS
  have h_ident : ∀ a ∈ S, 2 * g a = (n : ℤ) ^ 2 + f a ^ 2 := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    have h_inj : Function.Injective (fun w : ℤ ↦ 2 * w) := fun x y hxy ↦ by linarith
    rw [← Finset.card_image_of_injective _ h_inj]
    have h_sub : (S.image g).image (fun w ↦ 2 * w) ⊆
        (S.image f).image (fun z ↦ (n : ℤ) ^ 2 + z ^ 2) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, (h_ident a ha).symm⟩
    exact (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **135th Fiber Reduction (Sum of Squares of Pairwise Biquadrate Sums $(a_0^4 + a_3^4)^2 + (a_1^4 + a_2^4)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_3^4)^2 + (a_1^4 + a_2^4)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_biquadrates_03_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 + ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective (ε / 2) (by positivity)
  let C : ℝ := K * (2 : ℝ) ^ (ε / 2)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) ^ 2
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ) ^ 2
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h3, h1, h2⟩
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
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)]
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

/-- **136th Fiber Reduction (Third Biquadrate Hadamard Linear Form $a_0^4 - a_1^4 - a_2^4 + a_3^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 - a_1^4 - a_2^4 + a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_B3_linear_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h135⟩ := card_four_fourth_powers_le_mul_sum_two_biquadrates_03_sq_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 + ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ^ 2
  have hbound := h135 n hn S hS
  have h_ident : ∀ a ∈ S, 2 * g a = (n : ℤ) ^ 2 + f a ^ 2 := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [g, f]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    have h_inj : Function.Injective (fun w : ℤ ↦ 2 * w) := fun x y hxy ↦ by linarith
    rw [← Finset.card_image_of_injective _ h_inj]
    have h_sub : (S.image g).image (fun w ↦ 2 * w) ⊆
        (S.image f).image (fun z ↦ (n : ℤ) ^ 2 + z ^ 2) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, (h_ident a ha).symm⟩
    exact (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **137th Unconditional Fiber Reduction (Traceless Biquadrate Hadamard Product $B_1(a) B_2(a) B_3(a)$ on All of $S_4(n)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4 - a_2^4 - a_3^4)(a_0^4 - a_1^4 + a_2^4 - a_3^4)(a_0^4 - a_1^4 - a_2^4 + a_3^4)$
achieved on $S$ (including the zero fiber $f(a) = 0$). -/
theorem card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_unconditional_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, h131⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_image ε hε
  obtain ⟨C₁, hC₁, h103⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_linear_image ε hε
  obtain ⟨C₂, hC₂, h134⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_B2_linear_image ε hε
  obtain ⟨C₃, hC₃, h136⟩ := card_four_fourth_powers_le_mul_biquadrate_hadamard_B3_linear_image ε hε
  refine ⟨C₀ + C₁ + C₂ + C₃, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  by_cases hS_empty : S = ∅
  · subst hS_empty; simp
  have h_img_pos : 1 ≤ (S.image f).card :=
    Finset.one_le_card.mpr (Finset.Nonempty.image (Finset.nonempty_iff_ne_empty.mpr hS_empty) f)
  have h_img_r : (1 : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_img_pos
  let B₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let B₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4
  let B₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let Snz := S.filter (fun a ↦ f a ≠ 0)
  let S₁ := S.filter (fun a ↦ B₁ a = 0)
  let S₂ := S.filter (fun a ↦ B₂ a = 0)
  let S₃ := S.filter (fun a ↦ B₃ a = 0)
  have h_cov : S ⊆ Snz ∪ S₁ ∪ S₂ ∪ S₃ := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Snz, S₁, S₂, S₃]
    by_cases hnz : f a ≠ 0
    · exact Or.inl (Or.inl (Or.inl ⟨ha, hnz⟩))
    · have hnz0 : f a = 0 := not_not.mp hnz
      dsimp [f] at hnz0
      simp only [mul_eq_zero] at hnz0
      rcases hnz0 with ((h1 | h2) | h3)
      · exact Or.inl (Or.inl (Or.inr ⟨ha, h1⟩))
      · exact Or.inl (Or.inr ⟨ha, h2⟩)
      · exact Or.inr ⟨ha, h3⟩
  have h_card_cov : S.card ≤ Snz.card + S₁.card + S₂.card + S₃.card := by
    calc S.card
      _ ≤ (Snz ∪ S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card h_cov
      _ ≤ (Snz ∪ S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ (Snz ∪ S₁).card + S₂.card + S₃.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ Snz.card + S₁.card + S₂.card + S₃.card := by gcongr; exact Finset.card_union_le _ _
  have h_card_cov_r : (S.card : ℝ) ≤ (Snz.card : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
    exact_mod_cast h_card_cov
  have hSnz : (Snz.card : ℝ) ≤ C₀ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h131 n hn Snz (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
    have h_sub_img : Snz.image f ⊆ S.image f := Finset.image_subset_image (Finset.filter_subset _ S)
    have h_img_le : ((Snz.image f).card : ℝ) ≤ ((S.image f).card : ℝ) := by
      exact_mod_cast Finset.card_le_card h_sub_img
    calc (Snz.card : ℝ)
      _ ≤ C₀ * (n : ℝ) ^ ε * ((Snz.image f).card : ℝ) := hb
      _ ≤ C₀ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₁ : (S₁.card : ℝ) ≤ C₁ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h103 n hn S₁ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    have h_sub0 : S₁.image B₁ ⊆ {0} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    have h_le1 : ((S₁.image B₁).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card h_sub0).trans_eq (Finset.card_singleton 0)
    calc (S₁.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ ε * ((S₁.image B₁).card : ℝ) := hb
      _ ≤ C₁ * (n : ℝ) ^ ε * 1 := by gcongr
      _ ≤ C₁ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₂ : (S₂.card : ℝ) ≤ C₂ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h134 n hn S₂ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    have h_sub0 : S₂.image B₂ ⊆ {0} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    have h_le1 : ((S₂.image B₂).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card h_sub0).trans_eq (Finset.card_singleton 0)
    calc (S₂.card : ℝ)
      _ ≤ C₂ * (n : ℝ) ^ ε * ((S₂.image B₂).card : ℝ) := hb
      _ ≤ C₂ * (n : ℝ) ^ ε * 1 := by gcongr
      _ ≤ C₂ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₃ : (S₃.card : ℝ) ≤ C₃ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h136 n hn S₃ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    have h_sub0 : S₃.image B₃ ⊆ {0} := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp ha).2
    have h_le1 : ((S₃.image B₃).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card h_sub0).trans_eq (Finset.card_singleton 0)
    calc (S₃.card : ℝ)
      _ ≤ C₃ * (n : ℝ) ^ ε * ((S₃.image B₃).card : ℝ) := hb
      _ ≤ C₃ * (n : ℝ) ^ ε * 1 := by gcongr
      _ ≤ C₃ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  linarith

/-- **138th Unconditional Fiber Reduction (Symmetric Twelfth- and Eighth-Power Sum Form $8 s_{12}(a) - 6 n s_8(a)$ on All of $S_4(n)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 8(a_0^{12} + a_1^{12} + a_2^{12} + a_3^{12}) - 6 n (a_0^8 + a_1^8 + a_2^8 + a_3^8)$
achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_eight_twelve_linear_unconditional_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        8 * ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) -
        6 * (n : ℤ) * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h137⟩ :=
    card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_unconditional_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h137 n hn S hS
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

/-- **139th Unconditional Fiber Reduction (Biquadrate Elementary Symmetric Linear Form $2 \mathcal{E}_3(a) - n \mathcal{E}_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 \sum_{i<j<k} a_i^4 a_j^4 a_k^4 - n \sum_{i<j} a_i^4 a_j^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_three_linear_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
             (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
             (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
             (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        (n : ℤ) * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
                   (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
                   (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h137⟩ :=
    card_four_fourth_powers_le_mul_biquadrate_hadamard_prod_unconditional_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h137 n hn S hS
  have h_ident : ∀ a ∈ S, g a = (n : ℤ) ^ 3 + 4 * f a := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_sub : S.image g ⊆ (S.image f).image (fun z ↦ (n : ℤ) ^ 3 + 4 * z) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, (h_ident a ha).symm⟩
  have h_card : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **140th Unconditional Fiber Reduction (Pair of Power Sums $(s_8(a), s_{12}(a)) = (\sum a_i^8, \sum a_i^{12})$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (a_0^8 + a_1^8 + a_2^8 + a_3^8, a_0^{12} + a_1^{12} + a_2^{12} + a_3^{12})$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_eighth_and_sum_twelfth_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8,
         (a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h138⟩ :=
    card_four_fourth_powers_le_mul_power_sum_eight_twelve_linear_unconditional_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    8 * ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) -
    6 * (n : ℤ) * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
  have hbound := h138 n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image (fun p ↦ 8 * p.2 - 6 * (n : ℤ) * p.1) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have h_card : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **141st Unconditional Fiber Reduction (Product of Power Sums $s_8(a) s_{12}(a) = (\sum a_i^8)(\sum a_i^{12})$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^8 + a_1^8 + a_2^8 + a_3^8)(a_0^{12} + a_1^{12} + a_2^{12} + a_3^{12})$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_eighth_mul_sum_twelfth_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) *
        ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sum_eighth_and_sum_twelfth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 40) (by positivity)
  let C : ℝ := C₁ * K * (16 : ℝ) ^ (ε / 40)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 8 := by
      exact_mod_cast Nat.one_le_pow 8 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 8 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 8 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 8 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 12 := by
      exact_mod_cast Nat.one_le_pow 12 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 12 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 12 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 12 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((16 * n ^ 20 : ℕ) : ℤ) := by
    intro a _ha
    have h_p8 : ∀ i : Fin 4, (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 8 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 8
    have h_p12 : ∀ i : Fin 4, (a i : ℤ) ^ 12 ≤ (n : ℤ) ^ 12 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 12
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 8 := by
      dsimp [A]; linarith [h_p8 0, h_p8 1, h_p8 2, h_p8 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 12 := by
      dsimp [B]; linarith [h_p12 0, h_p12 1, h_p12 2, h_p12 3]
    have hA_nn : 0 ≤ A a := by dsimp [A]; positivity
    have hB_nn : 0 ≤ 4 * (n : ℤ) ^ 12 := by positivity
    have hmul : A a * B a ≤ (4 * (n : ℤ) ^ 8) * (4 * (n : ℤ) ^ 12) :=
      mul_le_mul hA_le hB_le (by dsimp [B]; positivity) (by positivity)
    have heq : (4 * (n : ℤ) ^ 8) * (4 * (n : ℤ) ^ 12) = ((16 * n ^ 20 : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hM_pos : 1 ≤ 16 * n ^ 20 := by
    have : 1 ≤ n ^ 20 := Nat.one_le_pow 20 n hn
    omega
  have hbound := hmeta (16 * n ^ 20) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((16 * n ^ 20 : ℕ) : ℝ) ^ (ε / 40) = (16 : ℝ) ^ (ε / 40) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 20, ← Real.rpow_mul (by positivity)]
    have hexp : (20 : ℝ) * (ε / 40) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((16 * n ^ 20 : ℕ) : ℝ) ^ (ε / 40) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **142nd Unconditional Fiber Reduction (Binary Quadratic Norm of Power Sums $s_8(a)^2 + d s_{12}(a)^2$)**:
For any $\varepsilon > 0$ and $d \in \{1, 2, 3\}$, there exists $C > 0$ such that for any $n \ge 1$
and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum a_i^8)^2 + d (\sum a_i^{12})^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_eighth_sq_add_norm_sum_twelfth_image
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) ^ 2 +
        (d : ℤ) * ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sum_eighth_and_sum_twelfth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 48) (by positivity)
  let C : ℝ := C₁ * K * (64 : ℝ) ^ (ε / 48)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ ((64 * n ^ 24 : ℕ) : ℤ) := by
    intro a _ha
    have h_p8 : ∀ i : Fin 4, (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 12 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      have h1 : (a i : ℕ) ^ 8 ≤ n ^ 8 := Nat.pow_le_pow_left hi 8
      have h2 : n ^ 8 ≤ n ^ 12 := Nat.pow_le_pow_right hn (by decide)
      exact_mod_cast h1.trans h2
    have h_p12 : ∀ i : Fin 4, (a i : ℤ) ^ 12 ≤ (n : ℤ) ^ 12 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 12
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 12 := by
      dsimp [A]; linarith [h_p8 0, h_p8 1, h_p8 2, h_p8 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 12 := by
      dsimp [B]; linarith [h_p12 0, h_p12 1, h_p12 2, h_p12 3]
    have hA_nn : 0 ≤ A a := by dsimp [A]; positivity
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    have hA_sq : A a ^ 2 ≤ 16 * (n : ℤ) ^ 24 := by nlinarith
    have hB_sq : B a ^ 2 ≤ 16 * (n : ℤ) ^ 24 := by nlinarith
    have hd_le : (d : ℤ) ≤ 3 := by rcases hd with rfl | rfl | rfl <;> omega
    push_cast
    nlinarith [sq_nonneg (B a)]
  have hM_pos : 1 ≤ 64 * n ^ 24 := by
    have : 1 ≤ n ^ 24 := Nat.one_le_pow 24 n hn
    omega
  have hbound := hmeta d (64 * n ^ 24) hd hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  have hM_rpow : ((64 * n ^ 24 : ℕ) : ℝ) ^ (ε / 48) = (64 : ℝ) ^ (ε / 48) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 24, ← Real.rpow_mul (by positivity)]
    have hexp : (24 : ℝ) * (ε / 48) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((64 * n ^ 24 : ℕ) : ℝ) ^ (ε / 48) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **143rd Unconditional Fiber Reduction (Pair of Biquadrate Elementary Symmetric Polynomials $(\mathcal{E}_2(a), \mathcal{E}_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (\sum_{i<j} a_i^4 a_j^4, \sum_{i<j<k} a_i^4 a_j^4 a_k^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_and_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4,
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h139⟩ :=
    card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_three_linear_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    2 * (f a).2 - (n : ℤ) * (f a).1
  have hbound := h139 n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image (fun p ↦ 2 * p.2 - (n : ℤ) * p.1) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have h_card : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **144th Unconditional Fiber Reduction (Product of Biquadrate Elementary Symmetric Polynomials $\mathcal{E}_2(a) \mathcal{E}_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j} a_i^4 a_j^4)(\sum_{i<j<k} a_i^4 a_j^4 a_k^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_mul_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_and_three_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 10) (by positivity)
  let C : ℝ := C₁ * K
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h02 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
    have h03 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    have h12 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by positivity
    have h13 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    have h23 : 0 ≤ (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h2 : 1 ≤ (a 2 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by nlinarith
    have h013 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    have h023 : 0 ≤ (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    have h123 : 0 ≤ (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((n ^ 5 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    have h_diff : (n : ℤ) ^ 5 - A a * B a =
        (n : ℤ) ^ 5 - ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 5 +
        (((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 5 - A a * B a) := by
      ring
    have hA_le : A a ≤ (n : ℤ) ^ 2 := by
      rw [hn_z]; dsimp [A]
      nlinarith [sq_nonneg ((a 0 : ℤ) ^ 4), sq_nonneg ((a 1 : ℤ) ^ 4),
        sq_nonneg ((a 2 : ℤ) ^ 4), sq_nonneg ((a 3 : ℤ) ^ 4), hA_pos a ha]
    have hB_le : B a ≤ (n : ℤ) ^ 3 := by
      have h_id : ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 3 =
          ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) +
          3 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
            ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) +
          3 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) ^ 2 * (a 3 : ℤ) ^ 4 +
          3 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) * (a 3 : ℤ) ^ 8 -
          3 * B a + 3 * B a := by ring
      have h_nonneg : B a ≤ ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * A a := by
        dsimp [A, B]
        have h0 : 0 ≤ (a 0 : ℤ) ^ 4 := by positivity
        have h1 : 0 ≤ (a 1 : ℤ) ^ 4 := by positivity
        have h2 : 0 ≤ (a 2 : ℤ) ^ 4 := by positivity
        have h3 : 0 ≤ (a 3 : ℤ) ^ 4 := by positivity
        have h_rem : ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * A a - B a =
            (a 0 : ℤ) ^ 8 * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
            (a 1 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
            (a 2 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) +
            (a 3 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) +
            2 * B a := by dsimp [A, B]; ring
        have hB0 : 0 ≤ B a := by linarith [hB_pos a ha]
        have ht1 : 0 ≤ (a 0 : ℤ) ^ 8 * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by positivity
        have ht2 : 0 ≤ (a 1 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by positivity
        have ht3 : 0 ≤ (a 2 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by positivity
        have ht4 : 0 ≤ (a 3 : ℤ) ^ 8 * ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) := by positivity
        linarith
      rw [← hn_z] at h_nonneg
      have hn_nn : (0 : ℤ) ≤ (n : ℤ) := by positivity
      calc B a ≤ (n : ℤ) * A a := h_nonneg
        _ ≤ (n : ℤ) * (n : ℤ) ^ 2 := mul_le_mul_of_nonneg_left hA_le hn_nn
        _ = (n : ℤ) ^ 3 := by ring
    have hmul : A a * B a ≤ (n : ℤ) ^ 2 * (n : ℤ) ^ 3 :=
      mul_le_mul hA_le hB_le (by linarith [hB_pos a ha]) (by positivity)
    push_cast
    linarith [hmul, (by ring : (n : ℤ) ^ 2 * (n : ℤ) ^ 3 = (n : ℤ) ^ 5)]
  have hM_pos : 1 ≤ n ^ 5 := Nat.one_le_pow 5 n hn
  have hbound := hmeta (n ^ 5) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((n ^ 5 : ℕ) : ℝ) ^ (ε / 10) = (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 5, ← Real.rpow_mul (by positivity)]
    have hexp : (5 : ℝ) * (ε / 10) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((n ^ 5 : ℕ) : ℝ) ^ (ε / 10) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **145th Fiber Reduction (Sum of Squares of Pairwise Square Sums $(a_0^2 + a_1^2)^2 + (a_2^2 + a_3^2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2)^2 + (a_2^2 + a_3^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_squares_01_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) ^ 2 + ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (2 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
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
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2),
      sq_nonneg ((a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)]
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

/-- **146th Fiber Reduction (Sum of Squares of Pairwise Square Sums $(a_0^2 + a_2^2)^2 + (a_1^2 + a_3^2)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_2^2)^2 + (a_1^2 + a_3^2)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_two_squares_02_sq_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmaster⟩ := card_le_mul_nested_norm_image_of_injective ε hε
  let C : ℝ := K * (2 : ℝ) ^ ε
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let U₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let U₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  let U₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let U₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (U₀ a, U₁ a, U₂ a, U₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h2, h1, h3⟩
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
    nlinarith [sq_nonneg ((a 0 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2),
      sq_nonneg ((a 1 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2)]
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

/-- **147th Unconditional Fiber Reduction (Pair of Power Sums $(s_2(a), s_6(a)) = (\sum a_i^2, \sum a_i^6)$ on All of $S_4(n)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (a_0^2 + a_1^2 + a_2^2 + a_3^2, a_0^6 + a_1^6 + a_2^6 + a_3^6)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_and_sum_sixth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₀, hC₀, h130⟩ := card_four_fourth_powers_le_mul_power_sum_two_six_cubic_image ε hε
  obtain ⟨C₁, hC₁, h145⟩ := card_four_fourth_powers_le_mul_sum_two_squares_01_sq_image ε hε
  obtain ⟨C₂, hC₂, h146⟩ := card_four_fourth_powers_le_mul_sum_two_squares_02_sq_image ε hε
  obtain ⟨C₃, hC₃, h30⟩ := card_four_fourth_powers_le_mul_sum_two_squares_sq_image ε hε
  refine ⟨C₀ + C₁ + C₂ + C₃, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let Snz := S.filter (fun a ↦ L₁ a * L₂ a * L₃ a ≠ 0)
  let S₁ := S.filter (fun a ↦ L₁ a = 0)
  let S₂ := S.filter (fun a ↦ L₂ a = 0)
  let S₃ := S.filter (fun a ↦ L₃ a = 0)
  have h_cov : S ⊆ Snz ∪ S₁ ∪ S₂ ∪ S₃ := by
    intro a ha
    simp only [Finset.mem_union, Finset.mem_filter, Snz, S₁, S₂, S₃]
    by_cases hnz : L₁ a * L₂ a * L₃ a ≠ 0
    · exact Or.inl (Or.inl (Or.inl ⟨ha, hnz⟩))
    · have hnz0 : L₁ a * L₂ a * L₃ a = 0 := not_not.mp hnz
      simp only [mul_eq_zero] at hnz0
      rcases hnz0 with ((h1 | h2) | h3)
      · exact Or.inl (Or.inl (Or.inr ⟨ha, h1⟩))
      · exact Or.inl (Or.inr ⟨ha, h2⟩)
      · exact Or.inr ⟨ha, h3⟩
  have h_card_cov : S.card ≤ Snz.card + S₁.card + S₂.card + S₃.card := by
    calc S.card
      _ ≤ (Snz ∪ S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card h_cov
      _ ≤ (Snz ∪ S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
      _ ≤ (Snz ∪ S₁).card + S₂.card + S₃.card := by gcongr; exact Finset.card_union_le _ _
      _ ≤ Snz.card + S₁.card + S₂.card + S₃.card := by gcongr; exact Finset.card_union_le _ _
  have h_card_cov_r : (S.card : ℝ) ≤ (Snz.card : ℝ) + (S₁.card : ℝ) + (S₂.card : ℝ) + (S₃.card : ℝ) := by
    exact_mod_cast h_card_cov
  have hSnz : (Snz.card : ℝ) ≤ C₀ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h130 n hn Snz (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2)
    let g₀ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
      (f a).1 ^ 3 - 6 * (n : ℤ) * (f a).1 + 8 * (f a).2
    have h_sub : Snz.image g₀ ⊆ (S.image f).image (fun p ↦ p.1 ^ 3 - 6 * (n : ℤ) * p.1 + 8 * p.2) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f (Finset.mem_filter.mp ha).1, rfl⟩
    have h_img_le : ((Snz.image g₀).card : ℝ) ≤ ((S.image f).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card h_sub).trans Finset.card_image_le
    calc (Snz.card : ℝ)
      _ ≤ C₀ * (n : ℝ) ^ ε * ((Snz.image g₀).card : ℝ) := hb
      _ ≤ C₀ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₁ : (S₁.card : ℝ) ≤ C₁ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h145 n hn S₁ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    let Q₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
      ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) ^ 2 + ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
    have h_inj2 : Function.Injective (fun w : ℤ ↦ 2 * w) := fun x y hxy ↦ by linarith
    have h_sub : (S₁.image Q₁).image (fun w ↦ 2 * w) ⊆ (S.image f).image (fun p ↦ p.1 ^ 2) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      obtain ⟨haS, haL⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f haS, ?_⟩
      have h_id : (f a).1 ^ 2 + L₁ a ^ 2 = 2 * Q₁ a := by dsimp [f, L₁, Q₁]; ring
      rw [haL] at h_id
      linarith
    have h_img_le : ((S₁.image Q₁).card : ℝ) ≤ ((S.image f).card : ℝ) := by
      rw [← Finset.card_image_of_injective _ h_inj2]
      exact_mod_cast (Finset.card_le_card h_sub).trans Finset.card_image_le
    calc (S₁.card : ℝ)
      _ ≤ C₁ * (n : ℝ) ^ ε * ((S₁.image Q₁).card : ℝ) := hb
      _ ≤ C₁ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₂ : (S₂.card : ℝ) ≤ C₂ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h146 n hn S₂ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    let Q₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
      ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2
    have h_inj2 : Function.Injective (fun w : ℤ ↦ 2 * w) := fun x y hxy ↦ by linarith
    have h_sub : (S₂.image Q₂).image (fun w ↦ 2 * w) ⊆ (S.image f).image (fun p ↦ p.1 ^ 2) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      obtain ⟨haS, haL⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f haS, ?_⟩
      have h_id : (f a).1 ^ 2 + L₂ a ^ 2 = 2 * Q₂ a := by dsimp [f, L₂, Q₂]; ring
      rw [haL] at h_id
      linarith
    have h_img_le : ((S₂.image Q₂).card : ℝ) ≤ ((S.image f).card : ℝ) := by
      rw [← Finset.card_image_of_injective _ h_inj2]
      exact_mod_cast (Finset.card_le_card h_sub).trans Finset.card_image_le
    calc (S₂.card : ℝ)
      _ ≤ C₂ * (n : ℝ) ^ ε * ((S₂.image Q₂).card : ℝ) := hb
      _ ≤ C₂ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  have hS₃ : (S₃.card : ℝ) ≤ C₃ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
    have hb := h30 n hn S₃ (fun a ha ↦ hS a (Finset.mem_filter.mp ha).1)
    let Q₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
      ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) ^ 2
    have h_inj2 : Function.Injective (fun w : ℤ ↦ 2 * w) := fun x y hxy ↦ by linarith
    have h_sub : (S₃.image Q₃).image (fun w ↦ 2 * w) ⊆ (S.image f).image (fun p ↦ p.1 ^ 2) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
      obtain ⟨haS, haL⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f haS, ?_⟩
      have h_id : (f a).1 ^ 2 + L₃ a ^ 2 = 2 * Q₃ a := by dsimp [f, L₃, Q₃]; ring
      rw [haL] at h_id
      linarith
    have h_img_le : ((S₃.image Q₃).card : ℝ) ≤ ((S.image f).card : ℝ) := by
      rw [← Finset.card_image_of_injective _ h_inj2]
      exact_mod_cast (Finset.card_le_card h_sub).trans Finset.card_image_le
    calc (S₃.card : ℝ)
      _ ≤ C₃ * (n : ℝ) ^ ε * ((S₃.image Q₃).card : ℝ) := hb
      _ ≤ C₃ * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr
  linarith

/-- **148th Unconditional Fiber Reduction (Product of Power Sums $s_2(a) s_6(a) = (\sum a_i^2)(\sum a_i^6)$ on All of $S_4(n)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2 + a_2^2 + a_3^2)(a_0^6 + a_1^6 + a_2^6 + a_3^6)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_mul_sum_sixth_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sum_sq_and_sum_sixth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 16) (by positivity)
  let C : ℝ := C₁ * K * (16 : ℝ) ^ (ε / 16)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 2 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 2 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 2 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 6 := by exact_mod_cast Nat.one_le_pow 6 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 6 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 6 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 6 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((16 * n ^ 8 : ℕ) : ℤ) := by
    intro a _ha
    have h_p2 : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 2
    have h_p6 : ∀ i : Fin 4, (a i : ℤ) ^ 6 ≤ (n : ℤ) ^ 6 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 6
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 2 := by dsimp [A]; linarith [h_p2 0, h_p2 1, h_p2 2, h_p2 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 6 := by dsimp [B]; linarith [h_p6 0, h_p6 1, h_p6 2, h_p6 3]
    have hmul : A a * B a ≤ (4 * (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 6) :=
      mul_le_mul hA_le hB_le (by dsimp [B]; positivity) (by positivity)
    have heq : (4 * (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 6) = ((16 * n ^ 8 : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hM_pos : 1 ≤ 16 * n ^ 8 := by
    have : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n hn
    omega
  have hbound := hmeta (16 * n ^ 8) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((16 * n ^ 8 : ℕ) : ℝ) ^ (ε / 16) = (16 : ℝ) ^ (ε / 16) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 16) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((16 * n ^ 8 : ℕ) : ℝ) ^ (ε / 16) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **149th Unconditional Fiber Reduction (Binary Quadratic Norm of Power Sums $s_2(a)^2 + d s_6(a)^2$)**:
For any $\varepsilon > 0$ and $d \in \{1, 2, 3\}$, there exists $C > 0$ such that for any $n \ge 1$
and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality
of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum a_i^2)^2 + d (\sum a_i^6)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sum_sq_sq_add_norm_sum_sixth_image
    (d : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
        (d : ℤ) * ((a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sum_sq_and_sum_sixth_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_sq_add_norm_image_of_pair_bound (ε / 24) (by positivity)
  let C : ℝ := C₁ * K * (64 : ℝ) ^ (ε / 24)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hle : ∀ a ∈ S, A a ^ 2 + (d : ℤ) * B a ^ 2 ≤ ((64 * n ^ 12 : ℕ) : ℤ) := by
    intro a _ha
    have h_p2 : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 6 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      have h1 : (a i : ℕ) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hi 2
      have h2 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right hn (by decide)
      exact_mod_cast h1.trans h2
    have h_p6 : ∀ i : Fin 4, (a i : ℤ) ^ 6 ≤ (n : ℤ) ^ 6 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 6
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 6 := by dsimp [A]; linarith [h_p2 0, h_p2 1, h_p2 2, h_p2 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 6 := by dsimp [B]; linarith [h_p6 0, h_p6 1, h_p6 2, h_p6 3]
    have hA_nn : 0 ≤ A a := by dsimp [A]; positivity
    have hB_nn : 0 ≤ B a := by dsimp [B]; positivity
    have hA_sq : A a ^ 2 ≤ 16 * (n : ℤ) ^ 12 := by nlinarith
    have hB_sq : B a ^ 2 ≤ 16 * (n : ℤ) ^ 12 := by nlinarith
    have hd_le : (d : ℤ) ≤ 3 := by rcases hd with rfl | rfl | rfl <;> omega
    push_cast
    nlinarith [sq_nonneg (B a)]
  have hM_pos : 1 ≤ 64 * n ^ 12 := by
    have : 1 ≤ n ^ 12 := Nat.one_le_pow 12 n hn
    omega
  have hbound := hmeta d (64 * n ^ 12) hd hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hle
  have hM_rpow : ((64 * n ^ 12 : ℕ) : ℝ) ^ (ε / 24) = (64 : ℝ) ^ (ε / 24) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_mul (by positivity)]
    have hexp : (12 : ℝ) * (ε / 24) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((64 * n ^ 12 : ℕ) : ℝ) ^ (ε / 24) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **150th Unconditional Fiber Reduction (Pair of Squared-Variable Elementary Symmetric Polynomials $(E_1(a), E_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (\sum a_i^2, \sum_{i<j<k} a_i^2 a_j^2 a_k^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_one_and_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h147⟩ := card_four_fourth_powers_le_mul_sum_sq_and_sum_sixth_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
     (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6)
  have hbound := h147 n hn S hS
  have h_ident : ∀ a ∈ S, 6 * (f a).2 = (g a).1 ^ 3 - 3 * (n : ℤ) * (g a).1 + 2 * (g a).2 := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    have h_inj : Function.Injective (fun p : ℤ × ℤ ↦ (p.1, 2 * p.2)) := by
      intro p₁ p₂ hp
      simp only [Prod.mk.injEq] at hp
      exact Prod.ext hp.1 (by linarith)
    rw [← Finset.card_image_of_injective _ h_inj]
    have h_sub : (S.image g).image (fun p ↦ (p.1, 2 * p.2)) ⊆
        (S.image f).image (fun q ↦ (q.1, 6 * q.2 - q.1 ^ 3 + 3 * (n : ℤ) * q.1)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      have hid := h_ident a ha
      have h1 : (f a).1 = (g a).1 := rfl
      rw [h1]
      linarith
    exact (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **151st Unconditional Fiber Reduction (Product of Squared-Variable Elementary Symmetric Polynomials $E_1(a) E_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum a_i^2)(\sum_{i<j<k} a_i^2 a_j^2 a_k^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_one_mul_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sq_elem_symm_one_and_three_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 16) (by positivity)
  let C : ℝ := C₁ * K * (16 : ℝ) ^ (ε / 16)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
    (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
    (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
    (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 2 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 2 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 2 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 1 ≤ (a 1 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 1 : ℕ) ((hS a ha).1 1)
    have h2 : 1 ≤ (a 2 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 := by nlinarith
    have h013 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h023 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h123 : 0 ≤ (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((16 * n ^ 8 : ℕ) : ℤ) := by
    intro a _ha
    have h_p2 : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 2
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 ≤ (n : ℤ) ^ 6 := by
      intro i j k
      have hi := h_p2 i
      have hj := h_p2 j
      have hk := h_p2 k
      have hij : (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 * (n : ℤ) ^ 2 :=
        mul_le_mul hi hj (by positivity) (by positivity)
      have hijk : (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 ≤
          ((n : ℤ) ^ 2 * (n : ℤ) ^ 2) * (n : ℤ) ^ 2 :=
        mul_le_mul hij hk (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) ^ 2 * (n : ℤ) ^ 2 * (n : ℤ) ^ 2 = (n : ℤ) ^ 6)]
    have hA_le : A a ≤ 4 * (n : ℤ) ^ 2 := by dsimp [A]; linarith [h_p2 0, h_p2 1, h_p2 2, h_p2 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 6 := by
      dsimp [B]
      linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
    have hmul : A a * B a ≤ (4 * (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 6) :=
      mul_le_mul hA_le hB_le (by linarith [hB_pos a _ha]) (by positivity)
    have heq : (4 * (n : ℤ) ^ 2) * (4 * (n : ℤ) ^ 6) = ((16 * n ^ 8 : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hM_pos : 1 ≤ 16 * n ^ 8 := by
    have : 1 ≤ n ^ 8 := Nat.one_le_pow 8 n hn
    omega
  have hbound := hmeta (16 * n ^ 8) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((16 * n ^ 8 : ℕ) : ℝ) ^ (ε / 16) = (16 : ℝ) ^ (ε / 16) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
    have hexp : (8 : ℝ) * (ε / 16) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((16 * n ^ 8 : ℕ) : ℝ) ^ (ε / 16) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **152nd Unconditional Fiber Reduction (Pair of Squared-Variable Elementary Symmetric Polynomials $(E_2(a), E_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs
$f(a) = (\sum_{i<j} a_i^2 a_j^2, \sum_{i<j<k} a_i^2 a_j^2 a_k^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_two_and_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h150⟩ := card_four_fourth_powers_le_mul_sq_elem_symm_one_and_three_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
     (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
  have hbound := h150 n hn S hS
  have h_ident : ∀ a ∈ S, (g a).1 ^ 2 = (n : ℤ) + 2 * (f a).1 := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    dsimp [f, g]
    rw [← hn_z]
    ring
  have h_card : (S.image g).card ≤ (S.image f).card := by
    have h_inj : Set.InjOn (fun p : ℤ × ℤ ↦ (p.1 ^ 2, p.2)) (S.image g : Set (ℤ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ hp
      simp only [Prod.mk.injEq] at hp
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨a, _ha, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨b, _hb, rfl⟩
      have ha_nn : 0 ≤ (g a).1 := by dsimp [g]; positivity
      have hb_nn : 0 ≤ (g b).1 := by dsimp [g]; positivity
      have h1 : (g a).1 = (g b).1 := by nlinarith [hp.1]
      exact Prod.ext h1 hp.2
    rw [← Finset.card_image_of_injOn h_inj]
    have h_sub : (S.image g).image (fun p ↦ (p.1 ^ 2, p.2)) ⊆
        (S.image f).image (fun q ↦ ((n : ℤ) + 2 * q.1, q.2)) := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨(h_ident a ha).symm, rfl⟩
    exact (Finset.card_le_card h_sub).trans Finset.card_image_le
  have h_card_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **153rd Unconditional Fiber Reduction (Product of Squared-Variable Elementary Symmetric Polynomials $E_2(a) E_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j} a_i^2 a_j^2)(\sum_{i<j<k} a_i^2 a_j^2 a_k^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_two_mul_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    card_four_fourth_powers_le_mul_sq_elem_symm_two_and_three_image (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_prod_image_of_pair_bound (ε / 20) (by positivity)
  let C : ℝ := C₁ * K * (24 : ℝ) ^ (ε / 20)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let A : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
    (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
    (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
  let B : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
    (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
    (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
    (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
  have h_pair_AB : (S.card : ℝ) ≤ (C₁ * (n : ℝ) ^ (ε / 2)) *
      ((S.image (fun a ↦ (A a, B a))).card : ℝ) := hpair n hn S hS
  have hA_pos : ∀ a ∈ S, 1 ≤ A a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 1 ≤ (a 1 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 1 : ℕ) ((hS a ha).1 1)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 := by nlinarith
    have h02 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 := by positivity
    have h03 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h12 : 0 ≤ (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 := by positivity
    have h13 : 0 ≤ (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h23 : 0 ≤ (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    dsimp [A]; linarith
  have hB_pos : ∀ a ∈ S, 1 ≤ B a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 1 ≤ (a 1 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 1 : ℕ) ((hS a ha).1 1)
    have h2 : 1 ≤ (a 2 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 := by nlinarith
    have h013 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h023 : 0 ≤ (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    have h123 : 0 ≤ (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by positivity
    dsimp [B]; linarith
  have hle : ∀ a ∈ S, A a * B a ≤ ((24 * n ^ 10 : ℕ) : ℤ) := by
    intro a _ha
    have h_p2 : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi : (a i : ℕ) ≤ n := Nat.le_of_lt_succ (a i).isLt
      exact_mod_cast Nat.pow_le_pow_left hi 2
    have h_prod2 : ∀ i j : Fin 4, (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 := by
      intro i j
      have hij : (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 * (n : ℤ) ^ 2 :=
        mul_le_mul (h_p2 i) (h_p2 j) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) ^ 2 * (n : ℤ) ^ 2 = (n : ℤ) ^ 4)]
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 ≤ (n : ℤ) ^ 6 := by
      intro i j k
      have hijk : (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 * (n : ℤ) ^ 2 :=
        mul_le_mul (h_prod2 i j) (h_p2 k) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) ^ 4 * (n : ℤ) ^ 2 = (n : ℤ) ^ 6)]
    have hA_le : A a ≤ 6 * (n : ℤ) ^ 4 := by
      dsimp [A]
      linarith [h_prod2 0 1, h_prod2 0 2, h_prod2 0 3, h_prod2 1 2, h_prod2 1 3, h_prod2 2 3]
    have hB_le : B a ≤ 4 * (n : ℤ) ^ 6 := by
      dsimp [B]
      linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
    have hmul : A a * B a ≤ (6 * (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 6) :=
      mul_le_mul hA_le hB_le (by linarith [hB_pos a _ha]) (by positivity)
    have heq : (6 * (n : ℤ) ^ 4) * (4 * (n : ℤ) ^ 6) = ((24 * n ^ 10 : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hM_pos : 1 ≤ 24 * n ^ 10 := by
    have : 1 ≤ n ^ 10 := Nat.one_le_pow 10 n hn
    omega
  have hbound := hmeta (24 * n ^ 10) hM_pos S A B
    (C₁ * (n : ℝ) ^ (ε / 2)) (by positivity) h_pair_AB hA_pos hB_pos hle
  have hM_rpow : ((24 * n ^ 10 : ℕ) : ℝ) ^ (ε / 20) = (24 : ℝ) ^ (ε / 20) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 10, ← Real.rpow_mul (by positivity)]
    have hexp : (10 : ℝ) * (ε / 20) = ε / 2 := by ring
    rw [Nat.cast_ofNat, hexp]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
    _ ≤ C₁ * (n : ℝ) ^ (ε / 2) * K * ((24 * n ^ 10 : ℕ) : ℝ) ^ (ε / 20) *
        ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **154th Unconditional Fiber Reduction (Linear Combination of Elementary Symmetric Polynomials $r^3 e_1(a) + r^2 e_2(a) + r e_3(a) + e_4(a)$)**:
For any $r \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^3 e_1(a) + r^2 e_2(a) + r e_3(a) + e_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_poly_eval_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 3 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) +
        (r : ℤ) ^ 2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) +
          (a 0 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) +
          (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) +
        (r : ℤ) * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) +
          (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
          (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) +
          (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) +
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h87⟩ := card_four_fourth_powers_le_mul_shifted_linear_prod_image r hr ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (r : ℤ)) * ((a 1 : ℤ) + (r : ℤ)) *
    ((a 2 : ℤ) + (r : ℤ)) * ((a 3 : ℤ) + (r : ℤ))
  have hbound := h87 n hn S hS
  have h_img : S.image g = (S.image f).image (fun z ↦ z + (r : ℤ) ^ 4) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_le : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **155th Unconditional Fiber Reduction (Linear Combination of Squared-Variable Elementary Symmetric Polynomials $r^3 E_1(a) + r^2 E_2(a) + r E_3(a) + E_4(a)$)**:
For any $r \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^3 E_1(a) + r^2 E_2(a) + r E_3(a) + E_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_poly_eval_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 3 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
        (r : ℤ) ^ 2 * ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
          (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
          (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        (r : ℤ) * ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
          (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
          (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
          (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h88⟩ := card_four_fourth_powers_le_mul_shifted_sq_prod_image r hr ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (r : ℤ)) * ((a 1 : ℤ) ^ 2 + (r : ℤ)) *
    ((a 2 : ℤ) ^ 2 + (r : ℤ)) * ((a 3 : ℤ) ^ 2 + (r : ℤ))
  have hbound := h88 n hn S hS
  have h_img : S.image g = (S.image f).image (fun z ↦ z + (r : ℤ) ^ 4) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_le : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **156th Unconditional Fiber Reduction (Linear Combination of Biquadrate Elementary Symmetric Polynomials $r^2 \mathcal{E}_2(a) + r \mathcal{E}_3(a) + \mathcal{E}_4(a)$)**:
For any $r \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^2 \mathcal{E}_2(a) + r \mathcal{E}_3(a) + \mathcal{E}_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_poly_eval_image
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (r : ℤ) * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h89⟩ := card_four_fourth_powers_le_mul_shifted_biquadrate_prod_image r hr ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (r : ℤ)) * ((a 1 : ℤ) ^ 4 + (r : ℤ)) *
    ((a 2 : ℤ) ^ 4 + (r : ℤ)) * ((a 3 : ℤ) ^ 4 + (r : ℤ))
  have hbound := h89 n hn S hS
  have h_img : S.image g = (S.image f).image (fun z ↦ z + (r : ℤ) ^ 3 * (n : ℤ) + (r : ℤ) ^ 4) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, g]
    rw [hn_z]
    ring
  have h_le : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **157th Unconditional Fiber Reduction (Product of Four Squares $E_4(a) = a_0^2 a_1^2 a_2^2 a_3^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^2 a_1^2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod4⟩ := card_four_fourth_powers_le_mul_four_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦
    (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)
  have hbound := hprod4 n hn S hS
  have h_img : S.image f = (S.image g).image (fun m : ℕ ↦ (m : ℤ) ^ 2) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_inj : Function.Injective (fun m : ℕ ↦ (m : ℤ) ^ 2) := by
    intro x y hxy
    dsimp at hxy
    have hxy_n : x ^ 2 = y ^ 2 := by exact_mod_cast hxy
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) hxy_n
  have h_card : (S.image g).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injective _ h_inj]
  have h_card_r : ((S.image g).card : ℝ) = ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_card_r]

/-- **158th Unconditional Fiber Reduction (Product of Four Biquadrates $\mathcal{E}_4(a) = a_0^4 a_1^4 a_2^4 a_3^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 a_1^4 a_2^4 a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod4⟩ := card_four_fourth_powers_le_mul_four_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℕ := fun a ↦
    (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)
  have hbound := hprod4 n hn S hS
  have h_img : S.image f = (S.image g).image (fun m : ℕ ↦ (m : ℤ) ^ 4) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_inj : Function.Injective (fun m : ℕ ↦ (m : ℤ) ^ 4) := by
    intro x y hxy
    dsimp at hxy
    have hxy_n : x ^ 4 = y ^ 4 := by exact_mod_cast hxy
    exact Nat.pow_left_injective (by decide : 4 ≠ 0) hxy_n
  have h_card : (S.image g).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injective _ h_inj]
  have h_card_r : ((S.image g).card : ℝ) = ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_card_r]

/-- **159th Unconditional Fiber Reduction (Product of Three Coordinates $a_0 a_1 a_2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 3) (by positivity)
  refine ⟨K, hK, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun _a ↦ 1
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, _⟩
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Int.ofNat.inj h0
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Int.ofNat.inj h1
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Int.ofNat.inj h2
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    dsimp [L₁, L₂, L₃, L₄]
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≤ ((n ^ 3 : ℕ) : ℤ) := by
    intro a _ha
    have h0 : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 0).isLt
    have h1 : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 1).isLt
    have h2 : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 2).isLt
    have h01 : (a 0 : ℤ) * (a 1 : ℤ) ≤ (n : ℤ) * (n : ℤ) :=
      mul_le_mul h0 h1 (by positivity) (by positivity)
    have h012 : (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) ≤ ((n : ℤ) * (n : ℤ)) * (n : ℤ) :=
      mul_le_mul h01 h2 (by positivity) (by positivity)
    dsimp [L₁, L₂, L₃, L₄]
    linarith [(by ring : (n : ℤ) * (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 3)]
  have hM_pos : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn
  have hbound := hmeta (n ^ 3) hM_pos S L₁ L₂ L₃ L₄ hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := by
    funext a; dsimp [L₁, L₂, L₃, L₄, f]; ring
  rw [h_eq_f] at hbound
  have hM_rpow : ((n ^ 3 : ℕ) : ℝ) ^ (ε / 3) = (n : ℝ) ^ ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
    have hexp : (3 : ℝ) * (ε / 3) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  rwa [hM_rpow] at hbound

/-- **160th Unconditional Fiber Reduction (Product of Three Squares $a_0^2 a_1^2 a_2^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^2 a_1^2 a_2^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_sq_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h159⟩ := card_four_fourth_powers_le_mul_three_coord_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ)
  have hbound := h159 n hn S hS
  have h_img : S.image f = (S.image g).image (fun z : ℤ ↦ z ^ 2) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_inj : Set.InjOn (fun z : ℤ ↦ z ^ 2) (S.image g : Set ℤ) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _hb, rfl⟩
    have ha_nn : 0 ≤ g a := by dsimp [g]; positivity
    have hb_nn : 0 ≤ g b := by dsimp [g]; positivity
    nlinarith
  have h_card : (S.image g).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injOn h_inj]
  have h_card_r : ((S.image g).card : ℝ) = ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_card_r]

/-- **161st Unconditional Fiber Reduction (Product of Three Biquadrates $a_0^4 a_1^4 a_2^4$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0^4 a_1^4 a_2^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_biquadrate_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h160⟩ := card_four_fourth_powers_le_mul_three_coord_sq_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2
  have hbound := h160 n hn S hS
  have h_img : S.image f = (S.image g).image (fun z : ℤ ↦ z ^ 2) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  have h_inj : Set.InjOn (fun z : ℤ ↦ z ^ 2) (S.image g : Set ℤ) := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, _ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨b, _hb, rfl⟩
    have ha_nn : 0 ≤ g a := by dsimp [g]; positivity
    have hb_nn : 0 ≤ g b := by dsimp [g]; positivity
    nlinarith
  have h_card : (S.image g).card = (S.image f).card := by
    rw [h_img, Finset.card_image_of_injOn h_inj]
  have h_card_r : ((S.image g).card : ℝ) = ((S.image f).card : ℝ) := by exact_mod_cast h_card
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_card_r]

/-- **162nd Unconditional Fiber Reduction (Homogeneous Alternating Combination $n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_homogeneous_alternating_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (n : ℤ) ^ 2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        (n : ℤ) * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h83⟩ := card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h83 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, g]
    rw [hn_z]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **163rd Unconditional Fiber Reduction (Homogeneous Alternating Combination $E_1(a)^2 E_2(a) - E_1(a) E_3(a) + E_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = E_1(a)^2 E_2(a) - E_1(a) E_3(a) + E_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_homogeneous_alternating_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h65⟩ := card_four_fourth_powers_le_mul_three_sq_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  have hbound := h65 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **164th Unconditional Fiber Reduction (Homogeneous Alternating Combination $e_1(a)^2 e_2(a) - e_1(a) e_3(a) + e_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = e_1(a)^2 e_2(a) - e_1(a) e_3(a) + e_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_homogeneous_alternating_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) +
           (a 0 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) +
           (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) -
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) +
           (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) +
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h71⟩ := card_four_fourth_powers_le_mul_three_linear_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) *
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
  have hbound := h71 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **165th Unconditional Fiber Reduction (Weighted Four-Biquadrate Sum Product $\prod_{i=0}^3 (n + a_i^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n + a_0^4)(n + a_1^4)(n + a_2^4)(n + a_3^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_four_biquadrate_sum_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) + (a 0 : ℤ) ^ 4) * ((n : ℤ) + (a 1 : ℤ) ^ 4) *
        ((n : ℤ) + (a 2 : ℤ) ^ 4) * ((n : ℤ) + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * (16 : ℝ) ^ (ε / 4)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 0 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 1 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 2 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (n : ℤ) + (a 3 : ℤ) ^ 4
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [L₁, L₂, L₃, L₄] at h0 h1 h2 h3
    have h0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have h1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have h2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have h3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have h0_n : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast h0_z
    have h1_n : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast h1_z
    have h2_n : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast h2_z
    have h3_n : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast h3_z
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h0_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h1_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h2_n)
    · exact Fin.ext (Nat.pow_left_injective (by decide : 4 ≠ 0) h3_n)
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * L₄ a := by
    intro a _ha
    have hn_z : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 4 := fun i ↦ by positivity
    have h1 : 1 ≤ L₁ a := by dsimp [L₁]; linarith [h_nn 0]
    have h2 : 1 ≤ L₂ a := by dsimp [L₂]; linarith [h_nn 1]
    have h3 : 1 ≤ L₃ a := by dsimp [L₃]; linarith [h_nn 2]
    have h4 : 1 ≤ L₄ a := by dsimp [L₄]; linarith [h_nn 3]
    have h12 : 1 ≤ L₁ a * L₂ a := by nlinarith
    have h123 : 1 ≤ L₁ a * L₂ a * L₃ a := by nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * L₄ a ≤ ((16 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h_p4 : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      have hi : (a i : ℕ) ^ 4 ≤ n :=
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      exact_mod_cast hi
    have h1_le : L₁ a ≤ 2 * (n : ℤ) := by dsimp [L₁]; linarith [h_p4 0]
    have h2_le : L₂ a ≤ 2 * (n : ℤ) := by dsimp [L₂]; linarith [h_p4 1]
    have h3_le : L₃ a ≤ 2 * (n : ℤ) := by dsimp [L₃]; linarith [h_p4 2]
    have h4_le : L₄ a ≤ 2 * (n : ℤ) := by dsimp [L₄]; linarith [h_p4 3]
    have h1_nn : 0 ≤ L₁ a := by dsimp [L₁]; positivity
    have h2_nn : 0 ≤ L₂ a := by dsimp [L₂]; positivity
    have h3_nn : 0 ≤ L₃ a := by dsimp [L₃]; positivity
    have h4_nn : 0 ≤ L₄ a := by dsimp [L₄]; positivity
    have h12 : L₁ a * L₂ a ≤ (2 * (n : ℤ)) * (2 * (n : ℤ)) :=
      mul_le_mul h1_le h2_le h2_nn (by positivity)
    have h123 : L₁ a * L₂ a * L₃ a ≤ ((2 * (n : ℤ)) * (2 * (n : ℤ))) * (2 * (n : ℤ)) :=
      mul_le_mul h12 h3_le h3_nn (by positivity)
    have h1234 : L₁ a * L₂ a * L₃ a * L₄ a ≤
        (((2 * (n : ℤ)) * (2 * (n : ℤ))) * (2 * (n : ℤ))) * (2 * (n : ℤ)) :=
      mul_le_mul h123 h4_le h4_nn (by positivity)
    push_cast
    linarith [(by ring : (2 * (n : ℤ)) * (2 * (n : ℤ)) * (2 * (n : ℤ)) * (2 * (n : ℤ)) = 16 * (n : ℤ) ^ 4)]
  have hM_pos : 1 ≤ 16 * n ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
    omega
  have hbound := hmeta (16 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj hpos hle
  have hM_rpow : ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (16 : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
    have hexp : (4 : ℝ) * (ε / 4) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((16 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **166th Unconditional Fiber Reduction (Homogeneous Sum $n^2 \mathcal{E}_2(a) + n \mathcal{E}_3(a) + \mathcal{E}_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = n^2 \mathcal{E}_2(a) + n \mathcal{E}_3(a) + \mathcal{E}_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_homogeneous_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (n : ℤ) ^ 2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (n : ℤ) * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h165⟩ := card_four_fourth_powers_le_mul_weighted_four_biquadrate_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((n : ℤ) + (a 0 : ℤ) ^ 4) * ((n : ℤ) + (a 1 : ℤ) ^ 4) *
    ((n : ℤ) + (a 2 : ℤ) ^ 4) * ((n : ℤ) + (a 3 : ℤ) ^ 4)
  have hbound := h165 n hn S hS
  have h_img : S.image g = (S.image f).image (fun z ↦ z + 2 * (n : ℤ) ^ 4) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, g]
    rw [hn_z]
    ring
  have h_le : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by
    rw [h_img]
    exact_mod_cast Finset.card_image_le
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by gcongr

/-- **167th Unconditional Fiber Reduction (Homogeneous Sum $2 E_1(a)^4 + E_1(a)^2 E_2(a) + E_1(a) E_3(a) + E_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 E_1(a)^4 + E_1(a)^2 E_2(a) + E_1(a) E_3(a) + E_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_homogeneous_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 4 +
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h77⟩ := card_four_fourth_powers_le_mul_weighted_four_sq_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (2 * (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + 2 * (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + 2 * (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + 2 * (a 3 : ℤ) ^ 2)
  have hbound := h77 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **168th Unconditional Fiber Reduction (Homogeneous Sum $2 e_1(a)^4 + e_1(a)^2 e_2(a) + e_1(a) e_3(a) + e_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 e_1(a)^4 + e_1(a)^2 e_2(a) + e_1(a) e_3(a) + e_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_homogeneous_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 +
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) +
           (a 0 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) +
           (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) +
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) +
           (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) +
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h78⟩ := card_four_fourth_powers_le_mul_weighted_four_linear_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (2 * (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + 2 * (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 1 : ℤ) + 2 * (a 2 : ℤ) + (a 3 : ℤ)) *
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + 2 * (a 3 : ℤ))
  have hbound := h78 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **Meta-Theorem H (General Positive Three-Factor Plus Multiplier Product Collapse Principle)**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S$, any three integer maps
$L_1, L_2, L_3 : \alpha \to \mathbb{Z}$ such that $a \mapsto (L_1(a), L_2(a), L_3(a))$ is injective on $S$,
and any multiplier $H : \alpha \to \mathbb{Z}$ satisfying $1 \le L_1(a) L_2(a) L_3(a) H(a) \le M$ on $S$,
the product $f(a) = L_1(a) L_2(a) L_3(a) H(a)$ satisfies
$(S.\text{card} : \mathbb{R}) \le K M^\delta ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_le_mul_three_prod_mul_image_of_injective (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M)
      (S : Finset α) (L₁ L₂ L₃ H : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set α))
      (_hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a)
      (_hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ (M : ℤ)),
      let f : α → ℤ := fun a ↦ L₁ a * L₂ a * L₃ a * H a
      (S.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective δ hδ
  refine ⟨K, hK, fun {α} _ M hM S L₁ L₂ L₃ H hinj hpos hle ↦ ?_⟩
  have hinj4 : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, H a)) (S : Set α) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    exact hinj ha hb (by simp [hab.1, hab.2.1, hab.2.2.1])
  exact hmeta M hM S L₁ L₂ L₃ H hinj4 hpos hle

/-- **Meta-Theorem I (General Non-Zero Three-Factor Plus Multiplier Product Collapse Principle)**:
For any $\delta > 0$, there exists $K > 0$ such that for any finite set $S$, any three integer maps
$L_1, L_2, L_3 : \alpha \to \mathbb{Z}$ such that $a \mapsto (L_1(a), L_2(a), L_3(a))$ is injective on $S$,
and any multiplier $H : \alpha \to \mathbb{Z}$ satisfying $L_1(a) L_2(a) L_3(a) H(a) \ne 0$ and
$|L_1(a) L_2(a) L_3(a) H(a)| \le M$ on $S$, the product $f(a) = L_1(a) L_2(a) L_3(a) H(a)$ satisfies
$(S.\text{card} : \mathbb{R}) \le K M^\delta ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_le_mul_three_prod_mul_image_of_inj_ne_zero (δ : ℝ) (hδ : 0 < δ) :
    ∃ K > (0 : ℝ), ∀ {α : Type} [DecidableEq α] (M : ℕ) (_hM : 1 ≤ M)
      (S : Finset α) (L₁ L₂ L₃ H : α → ℤ)
      (_hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set α))
      (_hne : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≠ 0)
      (_hle : ∀ a ∈ S, (L₁ a * L₂ a * L₃ a * H a).natAbs ≤ M),
      let f : α → ℤ := fun a ↦ L₁ a * L₂ a * L₃ a * H a
      (S.card : ℝ) ≤ K * (M : ℝ) ^ δ * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_inj_ne_zero δ hδ
  refine ⟨K, hK, fun {α} _ M hM S L₁ L₂ L₃ H hinj hne hle ↦ ?_⟩
  have hinj4 : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, H a)) (S : Set α) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    exact hinj ha hb (by simp [hab.1, hab.2.1, hab.2.2.1])
  exact hmeta M hM S L₁ L₂ L₃ H hinj4 hne hle

private lemma three_pos_factors_prod_bounds {x₁ x₂ x₃ B : ℤ}
    (h1_ge : 1 ≤ x₁) (h1_le : x₁ ≤ B)
    (h2_ge : 1 ≤ x₂) (h2_le : x₂ ≤ B)
    (h3_ge : 1 ≤ x₃) (h3_le : x₃ ≤ B) :
    1 ≤ x₁ * x₂ * x₃ ∧ x₁ * x₂ * x₃ ≤ B ^ 3 := by
  have hB : 0 ≤ B := by linarith
  have h12_ge : 1 ≤ x₁ * x₂ := by nlinarith
  have h12_le : x₁ * x₂ ≤ B * B := mul_le_mul h1_le h2_le (by linarith) hB
  have h123_ge : 1 ≤ x₁ * x₂ * x₃ := by nlinarith
  have h123_le : x₁ * x₂ * x₃ ≤ (B * B) * B := mul_le_mul h12_le h3_le (by linarith) (by positivity)
  exact ⟨h123_ge, by linarith [(by ring : B * B * B = B ^ 3)]⟩

/-- **169th Unconditional Fiber Reduction (Complete Six-Factor Symmetric Pairwise Linear Sum Product $\prod_{0 \le i < j \le 3} (a_i + a_j)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1)(a_0 + a_2)(a_0 + a_3)(a_1 + a_2)(a_1 + a_3)(a_2 + a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_all_six_linear_pair_sum_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 0 : ℤ) + (a 3 : ℤ)) *
        ((a 1 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_three_prod_mul_image_of_injective (ε / 6) (by positivity)
  let C : ℝ := K * (64 : ℝ) ^ (ε / 6)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 2 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) + (a 2 : ℤ)
  let H : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ))
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h01, h02, h12⟩
    dsimp [L₁, L₂, L₃] at h01 h02 h12
    have h0_z : (a 0 : ℤ) = (b 0 : ℤ) := by linarith
    have h1_z : (a 1 : ℤ) = (b 1 : ℤ) := by linarith
    have h2_z : (a 2 : ℤ) = (b 2 : ℤ) := by linarith
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Int.ofNat.inj h0_z
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Int.ofNat.inj h1_z
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Int.ofNat.inj h2_z
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have h_pair_bounds : ∀ a ∈ S, ∀ i j : Fin 4,
      1 ≤ (a i : ℤ) + (a j : ℤ) ∧ (a i : ℤ) + (a j : ℤ) ≤ 2 * (n : ℤ) := by
    intro a ha i j
    have hi_pos : (1 : ℤ) ≤ (a i : ℤ) := by exact_mod_cast (hS a ha).1 i
    have hj_pos : (1 : ℤ) ≤ (a j : ℤ) := by exact_mod_cast (hS a ha).1 j
    have hi_le : (a i : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have hj_le : (a j : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a j).isLt
    exact ⟨by linarith, by linarith⟩
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a := by
    intro a ha
    have h01 := (h_pair_bounds a ha 0 1).1
    have h02 := (h_pair_bounds a ha 0 2).1
    have h12 := (h_pair_bounds a ha 1 2).1
    have h03 := (h_pair_bounds a ha 0 3).1
    have h13 := (h_pair_bounds a ha 1 3).1
    have h23 := (h_pair_bounds a ha 2 3).1
    have hH1 : 1 ≤ ((a 0 : ℤ) + (a 3 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) := by nlinarith
    have hH : 1 ≤ H a := by dsimp [H]; nlinarith
    have hL12 : 1 ≤ L₁ a * L₂ a := by dsimp [L₁, L₂]; nlinarith
    have hL123 : 1 ≤ L₁ a * L₂ a * L₃ a := by dsimp [L₃]; nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ ((64 * n ^ 6 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨h01_ge, h01_le⟩ := h_pair_bounds a ha 0 1
    obtain ⟨h02_ge, h02_le⟩ := h_pair_bounds a ha 0 2
    obtain ⟨h12_ge, h12_le⟩ := h_pair_bounds a ha 1 2
    obtain ⟨h03_ge, h03_le⟩ := h_pair_bounds a ha 0 3
    obtain ⟨h13_ge, h13_le⟩ := h_pair_bounds a ha 1 3
    obtain ⟨h23_ge, h23_le⟩ := h_pair_bounds a ha 2 3
    obtain ⟨hL_ge, hL_le⟩ := three_pos_factors_prod_bounds h01_ge h01_le h02_ge h02_le h12_ge h12_le
    obtain ⟨hH_ge, hH_le⟩ := three_pos_factors_prod_bounds h03_ge h03_le h13_ge h13_le h23_ge h23_le
    have h_six : (L₁ a * L₂ a * L₃ a) * H a ≤ (2 * (n : ℤ)) ^ 3 * (2 * (n : ℤ)) ^ 3 :=
      mul_le_mul hL_le hH_le (by linarith) (by positivity)
    push_cast
    linarith [(by ring : (2 * (n : ℤ)) ^ 3 * (2 * (n : ℤ)) ^ 3 = 64 * (n : ℤ) ^ 6)]
  have hM_pos : 1 ≤ 64 * n ^ 6 := by
    have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
    omega
  have hbound := hmeta (64 * n ^ 6) hM_pos S L₁ L₂ L₃ H hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * H a) = f := by
    funext a; dsimp [L₁, L₂, L₃, H, f]; ring
  rw [h_eq_f] at hbound
  have hM_rpow : ((64 * n ^ 6 : ℕ) : ℝ) ^ (ε / 6) = (64 : ℝ) ^ (ε / 6) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((64 * n ^ 6 : ℕ) : ℝ) ^ (ε / 6) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **170th Unconditional Fiber Reduction (Routh-Hurwitz Elementary Symmetric Invariant $e_1(a) e_2(a) e_3(a) - e_1(a)^2 e_4(a) - e_3(a)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = e_1(a) e_2(a) e_3(a) - e_1(a)^2 e_4(a) - e_3(a)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_routh_hurwitz_elem_symm_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) -
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) -
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h169⟩ := card_four_fourth_powers_le_mul_all_six_linear_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ)) * ((a 0 : ℤ) + (a 2 : ℤ)) * ((a 0 : ℤ) + (a 3 : ℤ)) *
    ((a 1 : ℤ) + (a 2 : ℤ)) * ((a 1 : ℤ) + (a 3 : ℤ)) * ((a 2 : ℤ) + (a 3 : ℤ))
  have hbound := h169 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **171st Unconditional Fiber Reduction (Complete Six-Factor Symmetric Pairwise Square Sum Product $\prod_{0 \le i < j \le 3} (a_i^2 + a_j^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2)(a_0^2 + a_2^2)(a_0^2 + a_3^2)(a_1^2 + a_2^2)(a_1^2 + a_3^2)(a_2^2 + a_3^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_all_six_sq_pair_sum_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
        ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_three_prod_mul_image_of_injective (ε / 12) (by positivity)
  let C : ℝ := K * (64 : ℝ) ^ (ε / 12)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  let H : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h01, h02, h12⟩
    dsimp [L₁, L₂, L₃] at h01 h02 h12
    have h0_z : (a 0 : ℤ) ^ 2 = (b 0 : ℤ) ^ 2 := by linarith
    have h1_z : (a 1 : ℤ) ^ 2 = (b 1 : ℤ) ^ 2 := by linarith
    have h2_z : (a 2 : ℤ) ^ 2 = (b 2 : ℤ) ^ 2 := by linarith
    have h0_s : (a 0 : ℕ) ^ 2 = (b 0 : ℕ) ^ 2 := by exact_mod_cast h0_z
    have h1_s : (a 1 : ℕ) ^ 2 = (b 1 : ℕ) ^ 2 := by exact_mod_cast h1_z
    have h2_s : (a 2 : ℕ) ^ 2 = (b 2 : ℕ) ^ 2 := by exact_mod_cast h2_z
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) h0_s
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) h1_s
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 2 ≠ 0) h2_s
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have h_pair_bounds : ∀ a ∈ S, ∀ i j : Fin 4,
      1 ≤ (a i : ℤ) ^ 2 + (a j : ℤ) ^ 2 ∧ (a i : ℤ) ^ 2 + (a j : ℤ) ^ 2 ≤ 2 * (n : ℤ) ^ 2 := by
    intro a ha i j
    have hi_pos : (1 : ℤ) ≤ (a i : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
    have hj_nn : (0 : ℤ) ≤ (a j : ℤ) ^ 2 := by positivity
    have hi_le : (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 2
    have hj_le : (a j : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a j).isLt) 2
    exact ⟨by linarith, by linarith⟩
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a := by
    intro a ha
    have h01 := (h_pair_bounds a ha 0 1).1
    have h02 := (h_pair_bounds a ha 0 2).1
    have h12 := (h_pair_bounds a ha 1 2).1
    have h03 := (h_pair_bounds a ha 0 3).1
    have h13 := (h_pair_bounds a ha 1 3).1
    have h23 := (h_pair_bounds a ha 2 3).1
    have hH1 : 1 ≤ ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) := by nlinarith
    have hH : 1 ≤ H a := by dsimp [H]; nlinarith
    have hL12 : 1 ≤ L₁ a * L₂ a := by dsimp [L₁, L₂]; nlinarith
    have hL123 : 1 ≤ L₁ a * L₂ a * L₃ a := by dsimp [L₃]; nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ ((64 * n ^ 12 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨h01_ge, h01_le⟩ := h_pair_bounds a ha 0 1
    obtain ⟨h02_ge, h02_le⟩ := h_pair_bounds a ha 0 2
    obtain ⟨h12_ge, h12_le⟩ := h_pair_bounds a ha 1 2
    obtain ⟨h03_ge, h03_le⟩ := h_pair_bounds a ha 0 3
    obtain ⟨h13_ge, h13_le⟩ := h_pair_bounds a ha 1 3
    obtain ⟨h23_ge, h23_le⟩ := h_pair_bounds a ha 2 3
    obtain ⟨hL_ge, hL_le⟩ := three_pos_factors_prod_bounds h01_ge h01_le h02_ge h02_le h12_ge h12_le
    obtain ⟨hH_ge, hH_le⟩ := three_pos_factors_prod_bounds h03_ge h03_le h13_ge h13_le h23_ge h23_le
    have h_six : (L₁ a * L₂ a * L₃ a) * H a ≤ (2 * (n : ℤ) ^ 2) ^ 3 * (2 * (n : ℤ) ^ 2) ^ 3 :=
      mul_le_mul hL_le hH_le (by linarith) (by positivity)
    push_cast
    linarith [(by ring : (2 * (n : ℤ) ^ 2) ^ 3 * (2 * (n : ℤ) ^ 2) ^ 3 = 64 * (n : ℤ) ^ 12)]
  have hM_pos : 1 ≤ 64 * n ^ 12 := by
    have : 1 ≤ n ^ 12 := Nat.one_le_pow 12 n hn
    omega
  have hbound := hmeta (64 * n ^ 12) hM_pos S L₁ L₂ L₃ H hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * H a) = f := by
    funext a; dsimp [L₁, L₂, L₃, H, f]; ring
  rw [h_eq_f] at hbound
  have hM_rpow : ((64 * n ^ 12 : ℕ) : ℝ) ^ (ε / 12) = (64 : ℝ) ^ (ε / 12) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 12, ← Real.rpow_mul (by positivity)]
    have hexp : (12 : ℝ) * (ε / 12) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((64 * n ^ 12 : ℕ) : ℝ) ^ (ε / 12) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **172nd Unconditional Fiber Reduction (Routh-Hurwitz Squared-Variable Elementary Symmetric Invariant $E_1(a) E_2(a) E_3(a) - E_1(a)^2 E_4(a) - E_3(a)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = E_1(a) E_2(a) E_3(a) - E_1(a)^2 E_4(a) - E_3(a)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_routh_hurwitz_sq_elem_symm_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h171⟩ := card_four_fourth_powers_le_mul_all_six_sq_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2) * ((a 0 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2) *
    ((a 1 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) * ((a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
  have hbound := h171 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [f, g]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **173rd Unconditional Fiber Reduction (Complete Six-Factor Symmetric Pairwise Biquadrate Sum Product $\prod_{0 \le i < j \le 3} (a_i^4 + a_j^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4)(a_1^4 + a_2^4)(a_1^4 + a_3^4)(a_2^4 + a_3^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_all_six_biquadrate_pair_sum_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_three_prod_mul_image_of_injective (ε / 6) (by positivity)
  let C : ℝ := K * (64 : ℝ) ^ (ε / 6)
  refine ⟨C, by positivity, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let H : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h01, h02, h12⟩
    dsimp [L₁, L₂, L₃] at h01 h02 h12
    have h0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have h1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have h2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have h0_s : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast h0_z
    have h1_s : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast h1_z
    have h2_s : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast h2_z
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h0_s
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h1_s
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h2_s
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have h_pair_bounds : ∀ a ∈ S, ∀ i j : Fin 4,
      1 ≤ (a i : ℤ) ^ 4 + (a j : ℤ) ^ 4 ∧ (a i : ℤ) ^ 4 + (a j : ℤ) ^ 4 ≤ 2 * (n : ℤ) := by
    intro a ha i j
    have hi_pos : (1 : ℤ) ≤ (a i : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
    have hj_nn : (0 : ℤ) ≤ (a j : ℤ) ^ 4 := by positivity
    have hs := (hS a ha).2
    have hi_le : (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have hj_le : (a j : ℤ) ^ 4 ≤ (n : ℤ) := by
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hs
    exact ⟨by linarith, by linarith⟩
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a := by
    intro a ha
    have h01 := (h_pair_bounds a ha 0 1).1
    have h02 := (h_pair_bounds a ha 0 2).1
    have h12 := (h_pair_bounds a ha 1 2).1
    have h03 := (h_pair_bounds a ha 0 3).1
    have h13 := (h_pair_bounds a ha 1 3).1
    have h23 := (h_pair_bounds a ha 2 3).1
    have hH1 : 1 ≤ ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) := by nlinarith
    have hH : 1 ≤ H a := by dsimp [H]; nlinarith
    have hL12 : 1 ≤ L₁ a * L₂ a := by dsimp [L₁, L₂]; nlinarith
    have hL123 : 1 ≤ L₁ a * L₂ a * L₃ a := by dsimp [L₃]; nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ ((64 * n ^ 6 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨h01_ge, h01_le⟩ := h_pair_bounds a ha 0 1
    obtain ⟨h02_ge, h02_le⟩ := h_pair_bounds a ha 0 2
    obtain ⟨h12_ge, h12_le⟩ := h_pair_bounds a ha 1 2
    obtain ⟨h03_ge, h03_le⟩ := h_pair_bounds a ha 0 3
    obtain ⟨h13_ge, h13_le⟩ := h_pair_bounds a ha 1 3
    obtain ⟨h23_ge, h23_le⟩ := h_pair_bounds a ha 2 3
    obtain ⟨hL_ge, hL_le⟩ := three_pos_factors_prod_bounds h01_ge h01_le h02_ge h02_le h12_ge h12_le
    obtain ⟨hH_ge, hH_le⟩ := three_pos_factors_prod_bounds h03_ge h03_le h13_ge h13_le h23_ge h23_le
    have h_six : (L₁ a * L₂ a * L₃ a) * H a ≤ (2 * (n : ℤ)) ^ 3 * (2 * (n : ℤ)) ^ 3 :=
      mul_le_mul hL_le hH_le (by linarith) (by positivity)
    push_cast
    linarith [(by ring : (2 * (n : ℤ)) ^ 3 * (2 * (n : ℤ)) ^ 3 = 64 * (n : ℤ) ^ 6)]
  have hM_pos : 1 ≤ 64 * n ^ 6 := by
    have : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n hn
    omega
  have hbound := hmeta (64 * n ^ 6) hM_pos S L₁ L₂ L₃ H hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * H a) = f := by
    funext a; dsimp [L₁, L₂, L₃, H, f]; ring
  rw [h_eq_f] at hbound
  have hM_rpow : ((64 * n ^ 6 : ℕ) : ℝ) ^ (ε / 6) = (64 : ℝ) ^ (ε / 6) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul (by positivity)]
    have hexp : (6 : ℝ) * (ε / 6) = ε := by ring
    rw [Nat.cast_ofNat, hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((64 * n ^ 6 : ℕ) : ℝ) ^ (ε / 6) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **174th Unconditional Fiber Reduction (Routh-Hurwitz Biquadrate Elementary Symmetric Invariant $n \mathcal{E}_2(a) \mathcal{E}_3(a) - n^2 \mathcal{E}_4(a) - \mathcal{E}_3(a)^2$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = n \mathcal{E}_2(a) \mathcal{E}_3(a) - n^2 \mathcal{E}_4(a) - \mathcal{E}_3(a)^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_routh_hurwitz_biquadrate_elem_symm_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        (n : ℤ) ^ 2 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, h173⟩ := card_four_fourth_powers_le_mul_all_six_biquadrate_pair_sum_prod_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) * ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * ((a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)
  have hbound := h173 n hn S hS
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [f, g]
    rw [hn_z]
    ring
  calc (S.card : ℝ)
    _ ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [h_img]

/-- **Meta-Theorem J (Master $e_4(a)$-Multiplier Collapse Principle on $S_4(n)$)**:
For any constants $A, d \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$,
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, and any integer map
$X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying $1 \le X(a) \le A n^d$ on $S$,
the product $f(a) = a_0 a_1 a_2 a_3 X(a)$ satisfies
$(S.\text{card} : \mathbb{R}) \le C n^\varepsilon ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_four_fourth_powers_le_mul_e4_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ S, 1 ≤ X a)
      (_hX_le : ∀ a ∈ S, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have h_exp_pos : (0 : ℝ) < (d + 4 : ℕ) := by positivity
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_three_prod_mul_image_of_injective (ε / (d + 4 : ℕ)) (div_pos hε h_exp_pos)
  let C : ℝ := K * (A : ℝ) ^ (ε / (d + 4 : ℕ))
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
    positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_pos hX_le ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  let H : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 3 : ℤ) * X a
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2⟩
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Int.ofNat.inj h0
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Int.ofNat.inj h1
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Int.ofNat.inj h2
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : 1 ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    have hX := hX_pos a ha
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) := by nlinarith
    have h3X : 1 ≤ (a 3 : ℤ) * X a := by nlinarith
    dsimp [L₁, L₂, L₃, H]; nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ ((A * n ^ (d + 4) : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h4 := (four_pos_factors_prod_bounds
      (hc_ge 0) (hc_le 0) (hc_ge 1) (hc_le 1) (hc_ge 2) (hc_le 2) (hc_ge 3) (hc_le 3)).2
    have hX := hX_le a ha
    have hX_ge := hX_pos a ha
    have h_mul := mul_le_mul h4 hX (by linarith) (by positivity)
    have h_eq1 : L₁ a * L₂ a * L₃ a * H a =
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) * X a := by
      dsimp [L₁, L₂, L₃, H]; ring
    have h_eq2 : (n : ℤ) ^ 4 * ((A * n ^ d : ℕ) : ℤ) = ((A * n ^ (d + 4) : ℕ) : ℤ) := by
      push_cast; ring
    linarith
  have hM_pos : 1 ≤ A * n ^ (d + 4) := by
    have : 1 ≤ n ^ (d + 4) := Nat.one_le_pow (d + 4) n hn
    nlinarith
  have hbound := hmeta (A * n ^ (d + 4)) hM_pos S L₁ L₂ L₃ H hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * H a) = f := by
    funext a; dsimp [L₁, L₂, L₃, H, f]; ring
  rw [h_eq_f] at hbound
  have hM_rpow : ((A * n ^ (d + 4) : ℕ) : ℝ) ^ (ε / (d + 4 : ℕ)) =
      (A : ℝ) ^ (ε / (d + 4 : ℕ)) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_pow,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (n : ℝ) (d + 4), ← Real.rpow_mul (by positivity)]
    have hexp : ((d + 4 : ℕ) : ℝ) * (ε / (d + 4 : ℕ)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    rw [hexp]
  calc (S.card : ℝ)
    _ ≤ K * ((A * n ^ (d + 4) : ℕ) : ℝ) ^ (ε / (d + 4 : ℕ)) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hM_rpow]; dsimp [C]; ring

/-- **175th Unconditional Fiber Reduction (Product of Elementary Symmetric Polynomials $e_1(a) e_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 + a_1 + a_2 + a_3) a_0 a_1 a_2 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_one_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 0 ≤ (a 1 : ℤ) := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) := by positivity
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a _ha
    have hc : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    dsimp [X]; linarith [hc 0, hc 1, hc 2, hc 3]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **176th Unconditional Fiber Reduction (Product of Elementary Symmetric Polynomials $e_2(a) e_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j} a_i a_j) a_0 a_1 a_2 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_two_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) *
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 6 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
    (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) * (a j : ℤ) := fun i j ↦ by positivity
    dsimp [X]
    linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((6 * n ^ 2 : ℕ) : ℤ) := by
    intro a _ha
    have hc : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have hp : ∀ i j : Fin 4, (a i : ℤ) * (a j : ℤ) ≤ (n : ℤ) ^ 2 := by
      intro i j
      have hij := mul_le_mul (hc i) (hc j) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 2)]
    dsimp [X]
    linarith [hp 0 1, hp 0 2, hp 0 3, hp 1 2, hp 1 3, hp 2 3]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **177th Unconditional Fiber Reduction (Product of Elementary Symmetric Polynomials $e_3(a) e_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j<k} a_i a_j a_k) a_0 a_1 a_2 a_3$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_three_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) *
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 4 3 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
    (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) * (a j : ℤ) * (a k : ℤ) := fun i j k ↦ by positivity
    dsimp [X]
    linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have hp : ∀ i j k : Fin 4, (a i : ℤ) * (a j : ℤ) * (a k : ℤ) ≤ (n : ℤ) ^ 3 :=
      fun i j k ↦ (three_pos_factors_prod_bounds (hc_ge i) (hc_le i) (hc_ge j) (hc_le j) (hc_ge k) (hc_le k)).2
    dsimp [X]
    linarith [hp 0 1 2, hp 0 1 3, hp 0 2 3, hp 1 2 3]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **178th Unconditional Fiber Reduction (Product of Squared-Variable Elementary Symmetric Polynomials $E_1(a) E_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^2 + a_1^2 + a_2^2 + a_3^2) a_0^2 a_1^2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_one_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 4 6 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have hc : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc 0) (hc_le 0) (hc 1) (hc_le 1) (hc 2) (hc_le 2) (hc 3) (hc_le 3)).1
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by nlinarith [hc 0]
    have h_s2 : 1 ≤ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 := by
      linarith [sq_nonneg (a 1 : ℤ), sq_nonneg (a 2 : ℤ), sq_nonneg (a 3 : ℤ)]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 6 : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc_ge 0) (hc_le 0) (hc_ge 1) (hc_le 1) (hc_ge 2) (hc_le 2) (hc_ge 3) (hc_le 3))
    have h_sq : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi := mul_le_mul (hc_le i) (hc_le i) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 2)]
    have h_s2 : (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by
      linarith [h_sq 0, h_sq 1, h_sq 2, h_sq 3]
    have h_mul := mul_le_mul h_s2 h_e4.2 (by linarith [h_e4.1]) (by positivity)
    dsimp [X]
    linarith [(by ring : 4 * (n : ℤ) ^ 2 * (n : ℤ) ^ 4 = 4 * (n : ℤ) ^ 6)]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **179th Unconditional Fiber Reduction (Product of Squared-Variable Elementary Symmetric Polynomials $E_2(a) E_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j} a_i^2 a_j^2) a_0^2 a_1^2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_two_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 6 5 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have hc : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc 0) (hc_le 0) (hc 1) (hc_le 1) (hc 2) (hc_le 2) (hc 3) (hc_le 3)).1
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by nlinarith [hc 0]
    have h1 : 1 ≤ (a 1 : ℤ) ^ 2 := by nlinarith [hc 1]
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 := fun i j ↦ by positivity
    have h_E2 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by
      linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((6 * n ^ 5 : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc_ge 0) (hc_le 0) (hc_ge 1) (hc_le 1) (hc_ge 2) (hc_le 2) (hc_ge 3) (hc_le 3))
    have hs := (hS a ha).2
    have h_p4 : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod : ∀ i j : Fin 4, (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 ≤ (n : ℤ) := by
      intro i j
      have h_amgm : 2 * ((a i : ℤ) ^ 2 * (a j : ℤ) ^ 2) ≤ (a i : ℤ) ^ 4 + (a j : ℤ) ^ 4 := by
        linarith [sq_nonneg ((a i : ℤ) ^ 2 - (a j : ℤ) ^ 2)]
      linarith [h_p4 i, h_p4 j]
    have h_E2 : (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 ≤ 6 * (n : ℤ) := by
      linarith [h_prod 0 1, h_prod 0 2, h_prod 0 3, h_prod 1 2, h_prod 1 3, h_prod 2 3]
    have h_mul := mul_le_mul h_E2 h_e4.2 (by linarith [h_e4.1]) (by positivity)
    dsimp [X]
    linarith [(by ring : 6 * (n : ℤ) * (n : ℤ) ^ 4 = 6 * (n : ℤ) ^ 5)]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **180th Unconditional Fiber Reduction (Product of Squared-Variable Elementary Symmetric Polynomials $E_3(a) E_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j<k} a_i^2 a_j^2 a_k^2) a_0^2 a_1^2 a_2^2 a_3^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_three_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 4 10 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have hc : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc 0) (hc_le 0) (hc 1) (hc_le 1) (hc 2) (hc_le 2) (hc 3) (hc_le 3)).1
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by nlinarith [hc 0]
    have h1 : 1 ≤ (a 1 : ℤ) ^ 2 := by nlinarith [hc 1]
    have h2 : 1 ≤ (a 2 : ℤ) ^ 2 := by nlinarith [hc 2]
    have h01 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 :=
      fun i j k ↦ by positivity
    have h_E3 : 1 ≤ (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
        (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 := by
      linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 10 : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_e4 := (four_pos_factors_prod_bounds
      (hc_ge 0) (hc_le 0) (hc_ge 1) (hc_le 1) (hc_ge 2) (hc_le 2) (hc_ge 3) (hc_le 3))
    have hsq_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 := fun i ↦ by nlinarith [hc_ge i]
    have hsq_le : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 := by
      intro i
      have hi := mul_le_mul (hc_le i) (hc_le i) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 2)]
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 2 * (a j : ℤ) ^ 2 * (a k : ℤ) ^ 2 ≤ (n : ℤ) ^ 6 := by
      intro i j k
      have h3 := (three_pos_factors_prod_bounds
        (hsq_ge i) (hsq_le i) (hsq_ge j) (hsq_le j) (hsq_ge k) (hsq_le k)).2
      linarith [(by ring : ((n : ℤ) ^ 2) ^ 3 = (n : ℤ) ^ 6)]
    have h_E3 : (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
        (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
        (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 ≤ 4 * (n : ℤ) ^ 6 := by
      linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
    have h_mul := mul_le_mul h_E3 h_e4.2 (by linarith [h_e4.1]) (by positivity)
    dsimp [X]
    linarith [(by ring : 4 * (n : ℤ) ^ 6 * (n : ℤ) ^ 4 = 4 * (n : ℤ) ^ 10)]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **181st Unconditional Fiber Reduction (Product of Biquadrate Elementary Symmetric Polynomials $\mathcal{E}_2(a) \mathcal{E}_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j} a_i^4 a_j^4) a_0^4 a_1^4 a_2^4 a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 6 14 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 3 * (a 1 : ℤ) ^ 3 * (a 2 : ℤ) ^ 3 * (a 3 : ℤ) ^ 3)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have hc3_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 3 (a i : ℕ) ((hS a ha).1 i)
    have hc3_le : ∀ i : Fin 4, (a i : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 3
    have h_e4_3 := (four_pos_factors_prod_bounds
      (hc3_ge 0) (hc3_le 0) (hc3_ge 1) (hc3_le 1) (hc3_ge 2) (hc3_le 2) (hc3_ge 3) (hc3_le 3)).1
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 := fun i j ↦ by positivity
    have h_E2 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by
      linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((6 * n ^ 14 : ℕ) : ℤ) := by
    intro a ha
    have hc3_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 3 (a i : ℕ) ((hS a ha).1 i)
    have hc3_le : ∀ i : Fin 4, (a i : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 3
    have h_e4_3 := four_pos_factors_prod_bounds
      (hc3_ge 0) (hc3_le 0) (hc3_ge 1) (hc3_le 1) (hc3_ge 2) (hc3_le 2) (hc3_ge 3) (hc3_le 3)
    have hs := (hS a ha).2
    have h_p4 : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod : ∀ i j : Fin 4, (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 ≤ (n : ℤ) ^ 2 := by
      intro i j
      have hij := mul_le_mul (h_p4 i) (h_p4 j) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 2)]
    have h_E2 : (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 ≤ 6 * (n : ℤ) ^ 2 := by
      linarith [h_prod 0 1, h_prod 0 2, h_prod 0 3, h_prod 1 2, h_prod 1 3, h_prod 2 3]
    have h_mul := mul_le_mul h_E2 h_e4_3.2 (by linarith [h_e4_3.1]) (by positivity)
    dsimp [X]
    linarith [(by ring : 6 * (n : ℤ) ^ 2 * ((n : ℤ) ^ 3) ^ 4 = 6 * (n : ℤ) ^ 14)]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **182nd Unconditional Fiber Reduction (Product of Biquadrate Elementary Symmetric Polynomials $\mathcal{E}_3(a) \mathcal{E}_4(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (\sum_{i<j<k} a_i^4 a_j^4 a_k^4) a_0^4 a_1^4 a_2^4 a_3^4$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_three_mul_four_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image 4 15 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
     (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 3 * (a 1 : ℤ) ^ 3 * (a 2 : ℤ) ^ 3 * (a 3 : ℤ) ^ 3)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have hc3_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 3 (a i : ℕ) ((hS a ha).1 i)
    have hc3_le : ∀ i : Fin 4, (a i : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 3
    have h_e4_3 := (four_pos_factors_prod_bounds
      (hc3_ge 0) (hc3_le 0) (hc3_ge 1) (hc3_le 1) (hc3_ge 2) (hc3_le 2) (hc3_ge 3) (hc3_le 3)).1
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h24 : 1 ≤ (a 2 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 :=
      fun i j k ↦ by positivity
    have h_E3 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 := by
      linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 15 : ℕ) : ℤ) := by
    intro a ha
    have hc3_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 3 (a i : ℕ) ((hS a ha).1 i)
    have hc3_le : ∀ i : Fin 4, (a i : ℤ) ^ 3 ≤ (n : ℤ) ^ 3 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 3
    have h_e4_3 := four_pos_factors_prod_bounds
      (hc3_ge 0) (hc3_le 0) (hc3_ge 1) (hc3_le 1) (hc3_ge 2) (hc3_le 2) (hc3_ge 3) (hc3_le 3)
    have hs := (hS a ha).2
    have h4_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
    have h4_le : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 ≤ (n : ℤ) ^ 3 :=
      fun i j k ↦ (three_pos_factors_prod_bounds (h4_ge i) (h4_le i) (h4_ge j) (h4_le j) (h4_ge k) (h4_le k)).2
    have h_E3 : (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
        (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 ≤ 4 * (n : ℤ) ^ 3 := by
      linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
    have h_mul := mul_le_mul h_E3 h_e4_3.2 (by linarith [h_e4_3.1]) (by positivity)
    dsimp [X]
    linarith [(by ring : 4 * (n : ℤ) ^ 3 * ((n : ℤ) ^ 3) ^ 4 = 4 * (n : ℤ) ^ 15)]
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a; dsimp [X, f]; ring
  rwa [h_eq] at hbound

/-- **183rd Unconditional Fiber Reduction (Product of $e_4(a)^r$ and Any Power Sum $s_m(a)$)**:
For any exponents $r, m \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0 a_1 a_2 a_3)^r (a_0^m + a_1^m + a_2^m + a_3^m) = e_4(a)^r s_m(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_e4_pow_mul_power_sum_image
    (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ r *
        ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd : 1 ≤ 4 * (r - 1) + m := by omega
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_e4_mul_image 4 (4 * (r - 1) + m) (by decide) hd ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ (r - 1) *
    ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h_e4_pos : 0 < (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ((hS a ha).1 0) ((hS a ha).1 1)) ((hS a ha).1 2)) ((hS a ha).1 3)
    have h_pow_ge : 1 ≤ ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ (r - 1) := by
      exact_mod_cast Nat.one_le_pow (r - 1) _ h_e4_pos
    have h0m : 1 ≤ (a 0 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ m := fun i ↦ by positivity
    have h_sm_ge : 1 ≤ (a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m := by
      linarith [h_nn 1, h_nn 2, h_nn 3]
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ (4 * (r - 1) + m) : ℕ) : ℤ) := by
    intro a _ha
    have hc_le : ∀ i : Fin 4, (a i : ℕ) ≤ n := fun i ↦ Nat.le_of_lt_succ (a i).isLt
    have h_e4_le : (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ) ≤ n ^ 4 := by
      calc (a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)
        _ ≤ n * n * n * n := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hc_le 0) (hc_le 1)) (hc_le 2)) (hc_le 3)
        _ = n ^ 4 := by ring
    have h_pow_le : (((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)) ^ (r - 1) : ℕ) ≤
        n ^ (4 * (r - 1)) := by
      calc ((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)) ^ (r - 1)
        _ ≤ (n ^ 4) ^ (r - 1) := Nat.pow_le_pow_left h_e4_le (r - 1)
        _ = n ^ (4 * (r - 1)) := (Nat.pow_mul n 4 (r - 1)).symm
    have h_sm_le : (a 0 : ℕ) ^ m + (a 1 : ℕ) ^ m + (a 2 : ℕ) ^ m + (a 3 : ℕ) ^ m ≤ 4 * n ^ m := by
      have hm_le : ∀ i : Fin 4, (a i : ℕ) ^ m ≤ n ^ m := fun i ↦ Nat.pow_le_pow_left (hc_le i) m
      linarith [hm_le 0, hm_le 1, hm_le 2, hm_le 3]
    have h_prod_nat :
        ((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)) ^ (r - 1) *
        ((a 0 : ℕ) ^ m + (a 1 : ℕ) ^ m + (a 2 : ℕ) ^ m + (a 3 : ℕ) ^ m) ≤
        4 * n ^ (4 * (r - 1) + m) := by
      calc ((a 0 : ℕ) * (a 1 : ℕ) * (a 2 : ℕ) * (a 3 : ℕ)) ^ (r - 1) *
          ((a 0 : ℕ) ^ m + (a 1 : ℕ) ^ m + (a 2 : ℕ) ^ m + (a 3 : ℕ) ^ m)
        _ ≤ n ^ (4 * (r - 1)) * (4 * n ^ m) := Nat.mul_le_mul h_pow_le h_sm_le
        _ = 4 * (n ^ (4 * (r - 1)) * n ^ m) := by ring
        _ = 4 * n ^ (4 * (r - 1) + m) := by rw [← Nat.pow_add]
    dsimp [X]
    exact_mod_cast h_prod_nat
  have hbound := hmeta n hn S hS X hX_pos hX_le
  have h_eq : (fun a ↦ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a) = f := by
    funext a
    dsimp [X, f]
    have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
    calc (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) *
        (((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ (r - 1) *
        ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m))
      _ = (((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ (r - 1) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))) *
          ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m) := by ring
      _ = ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ ((r - 1) + 1) *
          ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m) := by rw [pow_succ]
      _ = ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ r *
          ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m) := by rw [hr_eq]
  rwa [h_eq] at hbound

/-- **Universal Newton-Girard Quartic Power-Sum Identity**:
For any four elements $x_0, x_1, x_2, x_3$ in a commutative ring,
$24 x_0 x_1 x_2 x_3 = s_1^4 - 6 s_1^2 s_2 + 3 s_2^2 + 8 s_1 s_3 - 6 s_4$,
where $s_k = x_0^k + x_1^k + x_2^k + x_3^k$. -/
theorem twenty_four_mul_elem_symm_four_eq_power_sum_quartic (x₀ x₁ x₂ x₃ : ℤ) :
    24 * (x₀ * x₁ * x₂ * x₃) =
      (x₀ + x₁ + x₂ + x₃) ^ 4 -
      6 * (x₀ + x₁ + x₂ + x₃) ^ 2 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) +
      3 * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) ^ 2 +
      8 * (x₀ + x₁ + x₂ + x₃) * (x₀ ^ 3 + x₁ ^ 3 + x₂ ^ 3 + x₃ ^ 3) -
      6 * (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) := by
  ring

/-- **Universal Newton-Girard Quartic Elementary Symmetric Identity**:
For any four elements $x_0, x_1, x_2, x_3$ in a commutative ring,
$4 x_0 x_1 x_2 x_3 = e_1^4 - 4 e_1^2 e_2 + 2 e_2^2 + 4 e_1 e_3 - s_4$. -/
theorem four_mul_elem_symm_four_eq_elem_symm_quartic (x₀ x₁ x₂ x₃ : ℤ) :
    4 * (x₀ * x₁ * x₂ * x₃) =
      (x₀ + x₁ + x₂ + x₃) ^ 4 -
      4 * (x₀ + x₁ + x₂ + x₃) ^ 2 *
        (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) +
      2 * (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) ^ 2 +
      4 * (x₀ + x₁ + x₂ + x₃) *
        (x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃) -
      (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) := by
  ring

/-- **184th Unconditional Fiber Reduction (Newton-Girard Quartic in $s_1(a), s_2(a), s_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = s_1(a)^4 - 6 s_1(a)^2 s_2(a) + 3 s_2(a)^2 + 8 s_1(a) s_3(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_one_two_three_quartic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 -
        6 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
        3 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
        8 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 24 * v + 6 * (n : ℤ))
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := twenty_four_mul_elem_symm_four_eq_power_sum_quartic
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g]
      linarith
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **185th Unconditional Fiber Reduction (Newton-Girard Quartic in $e_1(a), e_2(a), e_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = e_1(a)^4 - 4 e_1(a)^2 e_2(a) + 2 e_2(a)^2 + 4 e_1(a) e_3(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_one_two_three_quartic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 -
        4 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) +
        2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 +
        4 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 4 * v + (n : ℤ))
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := four_mul_elem_symm_four_eq_elem_symm_quartic
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g]
      linarith
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **186th Unconditional Fiber Reduction (Even Power-Sum Quartic in $s_2(a), s_6(a), s_8(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = s_2(a)^4 - 6 n s_2(a)^2 + 8 s_2(a) s_6(a) - 6 s_8(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_two_six_eight_quartic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 4 -
        6 * (n : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
        8 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6) -
        6 * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 24 * v ^ 2 - 3 * (n : ℤ) ^ 2)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := twenty_four_mul_elem_symm_four_eq_power_sum_quartic
        ((a 0 : ℤ) ^ 2) ((a 1 : ℤ) ^ 2) ((a 2 : ℤ) ^ 2) ((a 3 : ℤ) ^ 2)
      have h_p4 : ((a 0 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2) ^ 2 +
          ((a 2 : ℤ) ^ 2) ^ 2 + ((a 3 : ℤ) ^ 2) ^ 2 = (n : ℤ) := by
        linarith [hs, (by ring : ((a 0 : ℤ) ^ 2) ^ 2 + ((a 1 : ℤ) ^ 2) ^ 2 +
          ((a 2 : ℤ) ^ 2) ^ 2 + ((a 3 : ℤ) ^ 2) ^ 2 =
          (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4)]
      dsimp [f, g]
      rw [h_p4] at h_id
      linarith [(by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 =
          (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2),
        (by ring : ((a 0 : ℤ) ^ 2) ^ 3 + ((a 1 : ℤ) ^ 2) ^ 3 +
          ((a 2 : ℤ) ^ 2) ^ 3 + ((a 3 : ℤ) ^ 2) ^ 3 =
          (a 0 : ℤ) ^ 6 + (a 1 : ℤ) ^ 6 + (a 2 : ℤ) ^ 6 + (a 3 : ℤ) ^ 6),
        (by ring : ((a 0 : ℤ) ^ 2) ^ 4 + ((a 1 : ℤ) ^ 2) ^ 4 +
          ((a 2 : ℤ) ^ 2) ^ 4 + ((a 3 : ℤ) ^ 2) ^ 4 =
          (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by linarith
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **187th Unconditional Fiber Reduction (Biquadrate Power-Sum Quartic in $s_8(a), s_{12}(a), s_{16}(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 3 s_8(a)^2 - 6 n^2 s_8(a) + 8 n s_{12}(a) - 6 s_{16}(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_eight_twelve_sixteen_quartic_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        3 * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) ^ 2 -
        6 * (n : ℤ) ^ 2 * ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) +
        8 * (n : ℤ) * ((a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12) -
        6 * ((a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 24 * v ^ 4 - (n : ℤ) ^ 4)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := twenty_four_mul_elem_symm_four_eq_power_sum_quartic
        ((a 0 : ℤ) ^ 4) ((a 1 : ℤ) ^ 4) ((a 2 : ℤ) ^ 4) ((a 3 : ℤ) ^ 4)
      dsimp [f, g]
      rw [hs] at h_id
      linarith [(by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 4 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4),
        (by ring : ((a 0 : ℤ) ^ 4) ^ 2 + ((a 1 : ℤ) ^ 4) ^ 2 +
          ((a 2 : ℤ) ^ 4) ^ 2 + ((a 3 : ℤ) ^ 4) ^ 2 =
          (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8),
        (by ring : ((a 0 : ℤ) ^ 4) ^ 3 + ((a 1 : ℤ) ^ 4) ^ 3 +
          ((a 2 : ℤ) ^ 4) ^ 3 + ((a 3 : ℤ) ^ 4) ^ 3 =
          (a 0 : ℤ) ^ 12 + (a 1 : ℤ) ^ 12 + (a 2 : ℤ) ^ 12 + (a 3 : ℤ) ^ 12),
        (by ring : ((a 0 : ℤ) ^ 4) ^ 4 + ((a 1 : ℤ) ^ 4) ^ 4 +
          ((a 2 : ℤ) ^ 4) ^ 4 + ((a 3 : ℤ) ^ 4) ^ 4 =
          (a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have h4 : (g a₁) ^ 4 = (g a₂) ^ 4 := by linarith
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by
        nlinarith [sq_nonneg (g a₁), sq_nonneg (g a₂),
          (by ring : ((g a₁) ^ 2) ^ 2 - ((g a₂) ^ 2) ^ 2 = (g a₁) ^ 4 - (g a₂) ^ 4)]
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **188th Unconditional Fiber Reduction (First Three Power Sums $(s_1(a), s_2(a), s_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct triples
$f(a) = (s_1(a), s_2(a), s_3(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_power_sum_one_two_three_triple_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
         (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hquartic⟩ := card_four_fourth_powers_le_mul_power_sum_one_two_three_quartic_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 -
    6 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
      ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) +
    3 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 +
    8 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
      ((a 0 : ℤ) ^ 3 + (a 1 : ℤ) ^ 3 + (a 2 : ℤ) ^ 3 + (a 3 : ℤ) ^ 3)
  have hbound := hquartic n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image
      (fun p ↦ p.1 ^ 4 - 6 * p.1 ^ 2 * p.2.1 + 3 * p.2.1 ^ 2 + 8 * p.1 * p.2.2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have hcard : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **189th Unconditional Fiber Reduction (First Three Elementary Symmetric Polynomials $(e_1(a), e_2(a), e_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct triples
$f(a) = (e_1(a), e_2(a), e_3(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_one_two_three_triple_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ),
         (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ),
         (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hquartic⟩ := card_four_fourth_powers_le_mul_elem_symm_one_two_three_quartic_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 -
    4 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
      ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
       (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) +
    2 * ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
       (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 +
    4 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
      ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
       (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
  have hbound := hquartic n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image
      (fun p ↦ p.1 ^ 4 - 4 * p.1 ^ 2 * p.2.1 + 2 * p.2.1 ^ 2 + 4 * p.1 * p.2.2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have hcard : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **Universal Elementary Symmetric Degree-3 Squaring Identity**:
For any four elements $x_0, x_1, x_2, x_3$ in a commutative ring,
$e_3(x)^2 - E_3(x) = 2 e_2(x) e_4(x)$. -/
theorem elem_symm_three_sq_sub_sq_elem_symm_three (x₀ x₁ x₂ x₃ : ℤ) :
    (x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃) ^ 2 -
    (x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 + x₀ ^ 2 * x₁ ^ 2 * x₃ ^ 2 +
     x₀ ^ 2 * x₂ ^ 2 * x₃ ^ 2 + x₁ ^ 2 * x₂ ^ 2 * x₃ ^ 2) =
    2 * (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) *
      (x₀ * x₁ * x₂ * x₃) := by
  ring

/-- **Universal Elementary Symmetric Degree-2 Squaring Identity**:
For any four elements $x_0, x_1, x_2, x_3$ in a commutative ring,
$2 e_1(x) e_3(x) - e_2(x)^2 + E_2(x) = 2 e_4(x)$. -/
theorem two_elem_symm_one_mul_three_sub_two_sq_add_sq_elem_symm_two (x₀ x₁ x₂ x₃ : ℤ) :
    2 * (x₀ + x₁ + x₂ + x₃) *
      (x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃) -
    (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) ^ 2 +
    (x₀ ^ 2 * x₁ ^ 2 + x₀ ^ 2 * x₂ ^ 2 + x₀ ^ 2 * x₃ ^ 2 +
     x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) =
    2 * (x₀ * x₁ * x₂ * x₃) := by
  ring

/-- **190th Unconditional Fiber Reduction ($e_3(a)^2 - E_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = e_3(a)^2 - E_3(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_three_sq_sub_sq_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 -
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_elem_symm_two_mul_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
     (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) *
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := elem_symm_three_sq_sub_sq_elem_symm_three
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g]
      linarith
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **191st Unconditional Fiber Reduction (Cross-Level Pair $(e_3(a), E_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs $(e_3(a), E_3(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_elem_symm_three_and_sq_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ),
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hdiff⟩ :=
    card_four_fourth_powers_le_mul_elem_symm_three_sq_sub_sq_elem_symm_three_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
     (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 -
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
  have hbound := hdiff n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image (fun p ↦ p.1 ^ 2 - p.2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have hcard : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **192nd Unconditional Fiber Reduction ($E_3(a)^2 - \mathcal{E}_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = E_3(a)^2 - \mathcal{E}_3(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_three_sq_sub_biquadrate_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) ^ 2 -
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_sq_elem_symm_two_mul_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) *
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := elem_symm_three_sq_sub_sq_elem_symm_three
        ((a 0 : ℤ) ^ 2) ((a 1 : ℤ) ^ 2) ((a 2 : ℤ) ^ 2) ((a 3 : ℤ) ^ 2)
      dsimp [f, g]
      linarith [(by ring : ((a 0 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
          ((a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)]
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **193rd Unconditional Fiber Reduction (Cross-Level Pair $(E_3(a), \mathcal{E}_3(a))$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct pairs $(E_3(a), \mathcal{E}_3(a))$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_elem_symm_three_and_biquadrate_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ × ℤ := fun a ↦
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2,
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hdiff⟩ :=
    card_four_fourth_powers_le_mul_sq_elem_symm_three_sq_sub_biquadrate_elem_symm_three_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
     (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) ^ 2 -
    ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
     (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
  have hbound := hdiff n hn S hS
  have h_sub : S.image g ⊆ (S.image f).image (fun p ↦ p.1 ^ 2 - p.2) := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
    exact Finset.mem_image.mpr ⟨f a, Finset.mem_image_of_mem f ha, rfl⟩
  have hcard : (S.image g).card ≤ (S.image f).card :=
    (Finset.card_le_card h_sub).trans Finset.card_image_le
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **194th Unconditional Fiber Reduction ($\mathcal{E}_3(a)^2 - \sum_{i<j<k} a_i^8 a_j^8 a_k^8$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \mathcal{E}_3(a)^2 - \sum_{0 \le i < j < k \le 3} a_i^8 a_j^8 a_k^8$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_elem_symm_three_sq_sub_octic_elem_symm_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) ^ 2 -
        ((a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
         (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 +
         (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 +
         (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_biquadrate_elem_symm_two_mul_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
     (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := elem_symm_three_sq_sub_sq_elem_symm_three
        ((a 0 : ℤ) ^ 4) ((a 1 : ℤ) ^ 4) ((a 2 : ℤ) ^ 4) ((a 3 : ℤ) ^ 4)
      dsimp [f, g]
      linarith [(by ring : ((a 0 : ℤ) ^ 4) ^ 2 * ((a 1 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 +
          ((a 0 : ℤ) ^ 4) ^ 2 * ((a 1 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
          ((a 0 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
          ((a 1 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 =
          (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
          (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 +
          (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 +
          (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8)]
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **195th Unconditional Fiber Reduction ($2 e_1(a) e_3(a) - e_2(a)^2 + E_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 e_1(a) e_3(a) - e_2(a)^2 + E_2(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_two_elem_symm_one_three_sub_two_sq_add_sq_two_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) -
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 +
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := two_elem_symm_one_mul_three_sub_two_sq_add_sq_elem_symm_two
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g]
      linarith
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **196th Unconditional Fiber Reduction ($2 E_1(a) E_3(a) - E_2(a)^2 + \mathcal{E}_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 E_1(a) E_3(a) - E_2(a)^2 + \mathcal{E}_2(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_two_sq_elem_symm_one_three_sub_two_sq_add_biquadrate_two_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
        ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
         (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) ^ 2 +
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v ^ 2)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := two_elem_symm_one_mul_three_sub_two_sq_add_sq_elem_symm_two
        ((a 0 : ℤ) ^ 2) ((a 1 : ℤ) ^ 2) ((a 2 : ℤ) ^ 2) ((a 3 : ℤ) ^ 2)
      dsimp [f, g]
      linarith [(by ring : ((a 0 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
          ((a 0 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
          ((a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
          ((a 1 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
          ((a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4),
        (by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 =
          (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by linarith
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **197th Unconditional Fiber Reduction ($2 n \mathcal{E}_3(a) - \mathcal{E}_2(a)^2 + \sum_{i<j} a_i^8 a_j^8$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = 2 n \mathcal{E}_3(a) - \mathcal{E}_2(a)^2 + \sum_{0 \le i < j \le 3} a_i^8 a_j^8$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_two_biquadrate_elem_symm_three_sub_two_sq_add_octic_two_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        2 * (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) ^ 2 +
        ((a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 + (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
         (a 0 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
         (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 2 * v ^ 4)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := two_elem_symm_one_mul_three_sub_two_sq_add_sq_elem_symm_two
        ((a 0 : ℤ) ^ 4) ((a 1 : ℤ) ^ 4) ((a 2 : ℤ) ^ 4) ((a 3 : ℤ) ^ 4)
      dsimp [f, g]
      rw [hs] at h_id
      linarith [(by ring : ((a 0 : ℤ) ^ 4) ^ 2 * ((a 1 : ℤ) ^ 4) ^ 2 +
          ((a 0 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 +
          ((a 0 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
          ((a 1 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 +
          ((a 1 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
          ((a 2 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 =
          (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 + (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
          (a 0 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
          (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8),
        (by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 4 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have h4 : (g a₁) ^ 4 = (g a₂) ^ 4 := by linarith
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by
        nlinarith [sq_nonneg (g a₁), sq_nonneg (g a₂),
          (by ring : ((g a₁) ^ 2) ^ 2 - ((g a₂) ^ 2) ^ 2 = (g a₁) ^ 4 - (g a₂) ^ 4)]
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **Universal WeightedQuartic Elementary Symmetric Identity**:
For any $t, s, x_0, x_1, x_2, x_3$ in a commutative ring,
$\prod_{i=0}^3 (t - s x_i) = t^4 - s t^3 e_1(x) + s^2 t^2 e_2(x) - s^3 t e_3(x) + s^4 e_4(x)$. -/
theorem weighted_quartic_vieta_identity (t s x₀ x₁ x₂ x₃ : ℤ) :
    (t - s * x₀) * (t - s * x₁) * (t - s * x₂) * (t - s * x₃) =
      t ^ 4 - s * t ^ 3 * (x₀ + x₁ + x₂ + x₃) +
      s ^ 2 * t ^ 2 * (x₀ * x₁ + x₀ * x₂ + x₀ * x₃ + x₁ * x₂ + x₁ * x₃ + x₂ * x₃) -
      s ^ 3 * t * (x₀ * x₁ * x₂ + x₀ * x₁ * x₃ + x₀ * x₂ * x₃ + x₁ * x₂ * x₃) +
      s ^ 4 * (x₀ * x₁ * x₂ * x₃) := by
  ring

/-- **Universal Four-Variable Brahmagupta-Heron Identity**:
For any four elements $x_0, x_1, x_2, x_3$ in a commutative ring,
$(-x_0 + x_1 + x_2 + x_3)(x_0 - x_1 + x_2 + x_3)(x_0 + x_1 - x_2 + x_3)(x_0 + x_1 + x_2 - x_3)
= 2 \sum_{i<j} x_i^2 x_j^2 - \sum_i x_i^4 + 8 x_0 x_1 x_2 x_3$. -/
theorem four_var_brahmagupta_heron_identity (x₀ x₁ x₂ x₃ : ℤ) :
    (-x₀ + x₁ + x₂ + x₃) * (x₀ - x₁ + x₂ + x₃) *
    (x₀ + x₁ - x₂ + x₃) * (x₀ + x₁ + x₂ - x₃) =
      2 * (x₀ ^ 2 * x₁ ^ 2 + x₀ ^ 2 * x₂ ^ 2 + x₀ ^ 2 * x₃ ^ 2 +
           x₁ ^ 2 * x₂ ^ 2 + x₁ ^ 2 * x₃ ^ 2 + x₂ ^ 2 * x₃ ^ 2) -
      (x₀ ^ 4 + x₁ ^ 4 + x₂ ^ 4 + x₃ ^ 4) +
      8 * (x₀ * x₁ * x₂ * x₃) := by
  ring

/-- **198th Unconditional Fiber Reduction (Weighted Complement Biquadrate Product $\prod_{i=0}^3 (r n - s a_i^4)$)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \prod_{i=0}^3 (r n - s a_i^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_complement_biquadrate_prod_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * ((r ^ 4 : ℕ) : ℝ) ^ (ε / 4)
  have hr_pos : 1 ≤ r := le_trans hs hrs
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4
  have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hrs_z : (s : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrs
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a _ha b _hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [L₁, L₂, L₃, L₄] at h0 h1 h2 h3
    have hp0 : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by
      have : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by nlinarith
      exact_mod_cast this
    have hp1 : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by
      have : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by nlinarith
      exact_mod_cast this
    have hp2 : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by
      have : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by nlinarith
      exact_mod_cast this
    have hp3 : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      have : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by nlinarith
      exact_mod_cast this
    funext i; fin_cases i
    · exact Fin.ext (Nat.pow_left_injective (by decide) hp0)
    · exact Fin.ext (Nat.pow_left_injective (by decide) hp1)
    · exact Fin.ext (Nat.pow_left_injective (by decide) hp2)
    · exact Fin.ext (Nat.pow_left_injective (by decide) hp3)
  have hL_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ ((r ^ 4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    obtain ⟨hpos, hsum⟩ := hS a ha
    rw [Fin.sum_univ_four] at hsum
    have hn_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hsum.symm
    have hp : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) (hpos i)
    have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
    have h_diff : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) - 3 := by
      intro i; fin_cases i <;> (dsimp; linarith)
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁]; nlinarith [h_diff 0]
    have h1_le : L₁ a ≤ (r : ℤ) * (n : ℤ) := by dsimp [L₁]; nlinarith [h0]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂]; nlinarith [h_diff 1]
    have h2_le : L₂ a ≤ (r : ℤ) * (n : ℤ) := by dsimp [L₂]; nlinarith [h1]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃]; nlinarith [h_diff 2]
    have h3_le : L₃ a ≤ (r : ℤ) * (n : ℤ) := by dsimp [L₃]; nlinarith [h2]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄]; nlinarith [h_diff 3]
    have h4_le : L₄ a ≤ (r : ℤ) * (n : ℤ) := by dsimp [L₄]; nlinarith [h3]
    have hb := four_pos_factors_prod_bounds h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    refine ⟨hb.1, ?_⟩
    push_cast
    linarith [hb.2, (by ring : ((r : ℤ) * (n : ℤ)) ^ 4 = (r : ℤ) ^ 4 * (n : ℤ) ^ 4)]
  have hM_pos : 1 ≤ r ^ 4 * n ^ 4 := Nat.mul_pos (Nat.pow_pos hr_pos) (Nat.pow_pos hn)
  have hbound := hmeta (r ^ 4 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hL_bounds a ha).1) (fun a ha ↦ (hL_bounds a ha).2)
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := rfl
  rw [h_eq_f] at hbound
  have hM_rpow : ((r ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) =
      ((r ^ 4 : ℕ) : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have hn4 : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
      have hexp : ((4 : ℕ) : ℝ) * (ε / 4) = ε := by push_cast; ring
      rw [hexp]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), hn4]
  calc (S.card : ℝ)
    _ ≤ K * ((r ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **199th Unconditional Fiber Reduction (Weighted Alternating Biquadrate Elementary Symmetric Polynomial)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^2 s^2 n^2 \mathcal{E}_2(a) - r s^3 n \mathcal{E}_3(a) + s^4 \mathcal{E}_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_biquadrate_elem_symm_alt_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 2 * (s : ℤ) ^ 2 * (n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
        (r : ℤ) * (s : ℤ) ^ 3 * (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
        (s : ℤ) ^ 4 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ :=
    card_four_fourth_powers_le_mul_weighted_complement_biquadrate_prod_image r s hrs hs ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) *
    ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4) *
    ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4) *
    ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn
      (fun v ↦ v - (r : ℤ) ^ 3 * ((r : ℤ) - (s : ℤ)) * (n : ℤ) ^ 4)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs_eq : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := weighted_quartic_vieta_identity ((r : ℤ) * (n : ℤ)) (s : ℤ)
        ((a 0 : ℤ) ^ 4) ((a 1 : ℤ) ^ 4) ((a 2 : ℤ) ^ 4) ((a 3 : ℤ) ^ 4)
      dsimp [f, g]
      rw [hs_eq] at h_id
      linarith [(by ring : ((r : ℤ) * (n : ℤ)) ^ 4 -
          (s : ℤ) * ((r : ℤ) * (n : ℤ)) ^ 3 * (n : ℤ) =
          (r : ℤ) ^ 3 * ((r : ℤ) - (s : ℤ)) * (n : ℤ) ^ 4),
        (by ring : (s : ℤ) ^ 2 * ((r : ℤ) * (n : ℤ)) ^ 2 =
          (r : ℤ) ^ 2 * (s : ℤ) ^ 2 * (n : ℤ) ^ 2),
        (by ring : (s : ℤ) ^ 3 * ((r : ℤ) * (n : ℤ)) =
          (r : ℤ) * (s : ℤ) ^ 3 * (n : ℤ))]
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **200th Unconditional Fiber Reduction (Four-Variable Brahmagupta-Heron Difference)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (-a_0 + a_1 + a_2 + a_3)(a_0 - a_1 + a_2 + a_3)(a_0 + a_1 - a_2 + a_3)(a_0 + a_1 + a_2 - a_3)
  - 2 \sum_{0 \le i < j \le 3} a_i^2 a_j^2$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_brahmagupta_heron_diff_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (-(a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) - (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + (a 1 : ℤ) - (a 2 : ℤ) + (a 3 : ℤ)) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) - (a 3 : ℤ)) -
        2 * ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
             (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
             (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 8 * v - (n : ℤ))
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := four_var_brahmagupta_heron_identity
        (a 0 : ℤ) (a 1 : ℤ) (a 2 : ℤ) (a 3 : ℤ)
      dsimp [f, g]
      linarith
    · intro v₁ _hv₁ v₂ _hv₂ h_eq
      linarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **201st Unconditional Fiber Reduction (Weighted Complement Squared Product $\prod_{i=0}^3 (r E_1(a) - s a_i^2)$)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \prod_{i=0}^3 (r (a_0^2 + a_1^2 + a_2^2 + a_3^2) - s a_i^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_complement_sq_prod_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
          (s : ℤ) * (a 0 : ℤ) ^ 2) *
        ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
          (s : ℤ) * (a 1 : ℤ) ^ 2) *
        ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
          (s : ℤ) * (a 2 : ℤ) ^ 2) *
        ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
          (s : ℤ) * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 8) (by positivity)
  let C : ℝ := K * ((256 * r ^ 4 : ℕ) : ℝ) ^ (ε / 8)
  have hr_pos : 1 ≤ r := le_trans hs hrs
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let E₁ : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * E₁ a - (s : ℤ) * (a 0 : ℤ) ^ 2
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * E₁ a - (s : ℤ) * (a 1 : ℤ) ^ 2
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * E₁ a - (s : ℤ) * (a 2 : ℤ) ^ 2
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * E₁ a - (s : ℤ) * (a 3 : ℤ) ^ 2
  have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hrs_z : (s : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrs
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [L₁, L₂, L₃, L₄] at h0 h1 h2 h3
    apply sq_diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; nlinarith only [h0, h1, hs_z]
    · dsimp; nlinarith only [h0, h2, hs_z]
    · dsimp; nlinarith only [h0, h3, hs_z]
  have hL_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ ((256 * r ^ 4 * n ^ 8 : ℕ) : ℤ) := by
    intro a ha
    have hsq_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 2 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 2 (a i : ℕ) ((hS a ha).1 i)
    have hsq_le : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 2
    have h0 := hsq_ge 0; have h1 := hsq_ge 1; have h2 := hsq_ge 2; have h3 := hsq_ge 3
    have hE1_le : E₁ a ≤ 4 * (n : ℤ) ^ 2 := by
      dsimp [E₁]; linarith only [hsq_le 0, hsq_le 1, hsq_le 2, hsq_le 3]
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁, E₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h1_le : L₁ a ≤ 4 * (r : ℤ) * (n : ℤ) ^ 2 := by dsimp [L₁]; nlinarith only [hE1_le, h0, hs_z, hrs_z]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂, E₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h2_le : L₂ a ≤ 4 * (r : ℤ) * (n : ℤ) ^ 2 := by dsimp [L₂]; nlinarith only [hE1_le, h1, hs_z, hrs_z]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃, E₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h3_le : L₃ a ≤ 4 * (r : ℤ) * (n : ℤ) ^ 2 := by dsimp [L₃]; nlinarith only [hE1_le, h2, hs_z, hrs_z]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄, E₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h4_le : L₄ a ≤ 4 * (r : ℤ) * (n : ℤ) ^ 2 := by dsimp [L₄]; nlinarith only [hE1_le, h3, hs_z, hrs_z]
    have hb := four_pos_factors_prod_bounds h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    refine ⟨hb.1, ?_⟩
    push_cast
    linarith only [hb.2, (by ring : (4 * (r : ℤ) * (n : ℤ) ^ 2) ^ 4 = 256 * (r : ℤ) ^ 4 * (n : ℤ) ^ 8)]
  have hM_pos : 1 ≤ 256 * r ^ 4 * n ^ 8 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr_pos)) (Nat.pow_pos hn)
  have hbound := hmeta (256 * r ^ 4 * n ^ 8) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hL_bounds a ha).1) (fun a ha ↦ (hL_bounds a ha).2)
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := rfl
  rw [h_eq_f] at hbound
  have hM_rpow : ((256 * r ^ 4 * n ^ 8 : ℕ) : ℝ) ^ (ε / 8) =
      ((256 * r ^ 4 : ℕ) : ℝ) ^ (ε / 8) * (n : ℝ) ^ ε := by
    have hn8 : ((n ^ 8 : ℕ) : ℝ) ^ (ε / 8) = (n : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (by positivity)]
      have hexp : ((8 : ℕ) : ℝ) * (ε / 8) = ε := by push_cast; ring
      rw [hexp]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), hn8]
  calc (S.card : ℝ)
    _ ≤ K * ((256 * r ^ 4 * n ^ 8 : ℕ) : ℝ) ^ (ε / 8) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **202nd Unconditional Fiber Reduction (Weighted Alternating Squared-Variable Elementary Symmetric Polynomial)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^3 (r - s) E_1(a)^4 + r^2 s^2 E_1(a)^2 E_2(a) - r s^3 E_1(a) E_3(a) + s^4 E_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_sq_elem_symm_alt_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 3 * ((r : ℤ) - (s : ℤ)) *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 4 +
        (r : ℤ) ^ 2 * (s : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) ^ 2 *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 + (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) -
        (r : ℤ) * (s : ℤ) ^ 3 *
          ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
          ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 0 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2 +
           (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2) +
        (s : ℤ) ^ 4 * ((a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ :=
    card_four_fourth_powers_le_mul_weighted_complement_sq_prod_image r s hrs hs ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  have hbound := hprod n hn S hS
  have h_eq : (fun a : Fin 4 → Fin (n + 1) ↦
      ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
        (s : ℤ) * (a 0 : ℤ) ^ 2) *
      ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
        (s : ℤ) * (a 1 : ℤ) ^ 2) *
      ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
        (s : ℤ) * (a 2 : ℤ) ^ 2) *
      ((r : ℤ) * ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) -
        (s : ℤ) * (a 3 : ℤ) ^ 2)) = f := by
    funext a; dsimp [f]; ring
  rwa [h_eq] at hbound

/-- **203rd Unconditional Fiber Reduction (Weighted Complement Linear Product $\prod_{i=0}^3 (r e_1(a) - s a_i)$)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = \prod_{i=0}^3 (r (a_0 + a_1 + a_2 + a_3) - s a_i)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_complement_linear_prod_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 0 : ℤ)) *
        ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 1 : ℤ)) *
        ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 2 : ℤ)) *
        ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / 4) (by positivity)
  let C : ℝ := K * ((256 * r ^ 4 : ℕ) : ℝ) ^ (ε / 4)
  have hr_pos : 1 ≤ r := le_trans hs hrs
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS ↦ ?_⟩
  intro f
  let e₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * e₁ a - (s : ℤ) * (a 0 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * e₁ a - (s : ℤ) * (a 1 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * e₁ a - (s : ℤ) * (a 2 : ℤ)
  let L₄ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * e₁ a - (s : ℤ) * (a 3 : ℤ)
  have hs_z : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hrs_z : (s : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrs
  have hinj_S : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, L₄ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, h3⟩
    dsimp [L₁, L₂, L₃, L₄] at h0 h1 h2 h3
    apply diff_from_zero_injOn_four_fourth_powers n S (fun x hx ↦ (hS x hx).2) ha hb
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp; nlinarith only [h0, h1, hs_z]
    · dsimp; nlinarith only [h0, h2, hs_z]
    · dsimp; nlinarith only [h0, h3, hs_z]
  have hL_bounds : ∀ a ∈ S,
      1 ≤ L₁ a * L₂ a * L₃ a * L₄ a ∧
      L₁ a * L₂ a * L₃ a * L₄ a ≤ ((256 * r ^ 4 * n ^ 4 : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h0 := hc_ge 0; have h1 := hc_ge 1; have h2 := hc_ge 2; have h3 := hc_ge 3
    have he1_le : e₁ a ≤ 4 * (n : ℤ) := by
      dsimp [e₁]; linarith only [hc_le 0, hc_le 1, hc_le 2, hc_le 3]
    have h1_ge : 1 ≤ L₁ a := by dsimp [L₁, e₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h1_le : L₁ a ≤ 4 * (r : ℤ) * (n : ℤ) := by dsimp [L₁]; nlinarith only [he1_le, h0, hs_z, hrs_z]
    have h2_ge : 1 ≤ L₂ a := by dsimp [L₂, e₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h2_le : L₂ a ≤ 4 * (r : ℤ) * (n : ℤ) := by dsimp [L₂]; nlinarith only [he1_le, h1, hs_z, hrs_z]
    have h3_ge : 1 ≤ L₃ a := by dsimp [L₃, e₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h3_le : L₃ a ≤ 4 * (r : ℤ) * (n : ℤ) := by dsimp [L₃]; nlinarith only [he1_le, h2, hs_z, hrs_z]
    have h4_ge : 1 ≤ L₄ a := by dsimp [L₄, e₁]; nlinarith only [h0, h1, h2, h3, hs_z, hrs_z]
    have h4_le : L₄ a ≤ 4 * (r : ℤ) * (n : ℤ) := by dsimp [L₄]; nlinarith only [he1_le, h3, hs_z, hrs_z]
    have hb := four_pos_factors_prod_bounds h1_ge h1_le h2_ge h2_le h3_ge h3_le h4_ge h4_le
    refine ⟨hb.1, ?_⟩
    push_cast
    linarith only [hb.2, (by ring : (4 * (r : ℤ) * (n : ℤ)) ^ 4 = 256 * (r : ℤ) ^ 4 * (n : ℤ) ^ 4)]
  have hM_pos : 1 ≤ 256 * r ^ 4 * n ^ 4 :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hr_pos)) (Nat.pow_pos hn)
  have hbound := hmeta (256 * r ^ 4 * n ^ 4) hM_pos S L₁ L₂ L₃ L₄ hinj_S
    (fun a ha ↦ (hL_bounds a ha).1) (fun a ha ↦ (hL_bounds a ha).2)
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * L₄ a) = f := rfl
  rw [h_eq_f] at hbound
  have hM_rpow : ((256 * r ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) =
      ((256 * r ^ 4 : ℕ) : ℝ) ^ (ε / 4) * (n : ℝ) ^ ε := by
    have hn4 : ((n ^ 4 : ℕ) : ℝ) ^ (ε / 4) = (n : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) 4, ← Real.rpow_mul (by positivity)]
      have hexp : ((4 : ℕ) : ℝ) * (ε / 4) = ε := by push_cast; ring
      rw [hexp]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), hn4]
  calc (S.card : ℝ)
    _ ≤ K * ((256 * r ^ 4 * n ^ 4 : ℕ) : ℝ) ^ (ε / 4) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **204th Unconditional Fiber Reduction (Weighted Alternating Linear Elementary Symmetric Polynomial)**:
For any $r \ge s \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any
$n \ge 1$ and any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$,
the cardinality of $S$ is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = r^3 (r - s) e_1(a)^4 + r^2 s^2 e_1(a)^2 e_2(a) - r s^3 e_1(a) e_3(a) + s^4 e_4(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_weighted_elem_symm_alt_image
    (r s : ℕ) (hrs : s ≤ r) (hs : 1 ≤ s) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (r : ℤ) ^ 3 * ((r : ℤ) - (s : ℤ)) *
          ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 4 +
        (r : ℤ) ^ 2 * (s : ℤ) ^ 2 *
          ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) ^ 2 *
          ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
           (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)) -
        (r : ℤ) * (s : ℤ) ^ 3 *
          ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) *
          ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
           (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) + (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) +
        (s : ℤ) ^ 4 * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ :=
    card_four_fourth_powers_le_mul_weighted_complement_linear_prod_image r s hrs hs ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  have hbound := hprod n hn S hS
  have h_eq : (fun a : Fin 4 → Fin (n + 1) ↦
      ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 0 : ℤ)) *
      ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 1 : ℤ)) *
      ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 2 : ℤ)) *
      ((r : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)) - (s : ℤ) * (a 3 : ℤ))) = f := by
    funext a; dsimp [f]; ring
  rwa [h_eq] at hbound

/-- **205th Unconditional Fiber Reduction (Squared-Variable Brahmagupta-Heron Difference)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (-a_0^2 + a_1^2 + a_2^2 + a_3^2)(a_0^2 - a_1^2 + a_2^2 + a_3^2)
  (a_0^2 + a_1^2 - a_2^2 + a_3^2)(a_0^2 + a_1^2 + a_2^2 - a_3^2) - 4 \mathcal{E}_2(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_sq_brahmagupta_heron_diff_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (-(a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 - (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 - (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 - (a 3 : ℤ) ^ 2) -
        4 * ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
             (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
             (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 8 * v ^ 2 - (n : ℤ) ^ 2)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have hs : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
        have h := (hS a ha).2
        rw [Fin.sum_univ_four] at h
        exact_mod_cast h
      have h_id := four_var_brahmagupta_heron_identity
        ((a 0 : ℤ) ^ 2) ((a 1 : ℤ) ^ 2) ((a 2 : ℤ) ^ 2) ((a 3 : ℤ) ^ 2)
      have hn_sq : (n : ℤ) ^ 2 = ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 := by
        rw [hs]
      dsimp [f, g]
      linarith [h_id, hn_sq,
        (by ring : ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 =
          ((a 0 : ℤ) ^ 2) ^ 4 + ((a 1 : ℤ) ^ 2) ^ 4 + ((a 2 : ℤ) ^ 2) ^ 4 + ((a 3 : ℤ) ^ 2) ^ 4 +
          2 * (((a 0 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2) ^ 2 +
               ((a 0 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
               ((a 0 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
               ((a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
               ((a 1 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
               ((a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2)),
        (by ring : ((a 0 : ℤ) ^ 2) ^ 2 * ((a 1 : ℤ) ^ 2) ^ 2 +
            ((a 0 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
            ((a 0 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
            ((a 1 : ℤ) ^ 2) ^ 2 * ((a 2 : ℤ) ^ 2) ^ 2 +
            ((a 1 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 +
            ((a 2 : ℤ) ^ 2) ^ 2 * ((a 3 : ℤ) ^ 2) ^ 2 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4),
        (by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 2 =
          (a 0 : ℤ) ^ 2 * (a 1 : ℤ) ^ 2 * (a 2 : ℤ) ^ 2 * (a 3 : ℤ) ^ 2)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by linarith
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **206th Unconditional Fiber Reduction (Biquadrate-Variable Brahmagupta-Heron Difference)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (-a_0^4 + a_1^4 + a_2^4 + a_3^4)(a_0^4 - a_1^4 + a_2^4 + a_3^4)
  (a_0^4 + a_1^4 - a_2^4 + a_3^4)(a_0^4 + a_1^4 + a_2^4 - a_3^4) -
  2 \sum_{0 \le i < j \le 3} a_i^8 a_j^8 + \sum_{i=0}^3 a_i^{16}$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_biquadrate_brahmagupta_heron_diff_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (-(a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 - (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 - (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 - (a 3 : ℤ) ^ 4) -
        2 * ((a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 + (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
             (a 0 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
             (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8) +
        ((a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := card_four_fourth_powers_le_mul_prod_four_image ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hbound := hprod n hn S hS
  have hcard : (S.image g).card ≤ (S.image f).card := by
    apply Finset.card_le_card_of_injOn (fun v ↦ 8 * v ^ 4)
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, ha, rfl⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      have h_id := four_var_brahmagupta_heron_identity
        ((a 0 : ℤ) ^ 4) ((a 1 : ℤ) ^ 4) ((a 2 : ℤ) ^ 4) ((a 3 : ℤ) ^ 4)
      dsimp [f, g]
      linarith [h_id,
        (by ring : ((a 0 : ℤ) ^ 4) ^ 2 * ((a 1 : ℤ) ^ 4) ^ 2 +
            ((a 0 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 +
            ((a 0 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
            ((a 1 : ℤ) ^ 4) ^ 2 * ((a 2 : ℤ) ^ 4) ^ 2 +
            ((a 1 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 +
            ((a 2 : ℤ) ^ 4) ^ 2 * ((a 3 : ℤ) ^ 4) ^ 2 =
          (a 0 : ℤ) ^ 8 * (a 1 : ℤ) ^ 8 + (a 0 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
          (a 0 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 * (a 2 : ℤ) ^ 8 +
          (a 1 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 * (a 3 : ℤ) ^ 8),
        (by ring : ((a 0 : ℤ) ^ 4) ^ 4 + ((a 1 : ℤ) ^ 4) ^ 4 +
            ((a 2 : ℤ) ^ 4) ^ 4 + ((a 3 : ℤ) ^ 4) ^ 4 =
          (a 0 : ℤ) ^ 16 + (a 1 : ℤ) ^ 16 + (a 2 : ℤ) ^ 16 + (a 3 : ℤ) ^ 16),
        (by ring : ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)) ^ 4 =
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)]
    · intro v₁ hv₁ v₂ hv₂ h_eq
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₁) with ⟨a₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv₂) with ⟨a₂, _, rfl⟩
      have hv1_nn : 0 ≤ g a₁ := by dsimp [g]; positivity
      have hv2_nn : 0 ≤ g a₂ := by dsimp [g]; positivity
      have h4 : (g a₁) ^ 4 = (g a₂) ^ 4 := by linarith
      have hsq : (g a₁) ^ 2 = (g a₂) ^ 2 := by
        nlinarith [sq_nonneg (g a₁), sq_nonneg (g a₂),
          (by ring : ((g a₁) ^ 2) ^ 2 - ((g a₂) ^ 2) ^ 2 = (g a₁) ^ 4 - (g a₂) ^ 4)]
      nlinarith
  have hcard_r : ((S.image g).card : ℝ) ≤ ((S.image f).card : ℝ) := by exact_mod_cast hcard
  exact hbound.trans (mul_le_mul_of_nonneg_left hcard_r (by positivity))

/-- **Meta-Theorem K (Master Three-Coordinate $a_0 a_1 a_2$-Multiplier Collapse Principle on $S_4(n)$)**:
For any constants $A, d \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$,
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, and any integer map
$X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying $1 \le X(a) \le A n^d$ on $S$,
the product $f(a) = a_0 a_1 a_2 X(a)$ satisfies
$(S.\text{card} : \mathbb{R}) \le C n^\varepsilon ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_four_fourth_powers_le_mul_three_coord_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ S, 1 ≤ X a)
      (_hX_le : ∀ a ∈ S, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * X a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd3_pos : (0 : ℝ) < (d : ℝ) + 3 := by positivity
  obtain ⟨K, hK, hmeta⟩ := card_le_mul_four_prod_image_of_injective (ε / ((d : ℝ) + 3)) (by positivity)
  let C : ℝ := K * (A : ℝ) ^ (ε / ((d : ℝ) + 3))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast ( Nat.succ_le_iff.mp hA )
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_pos hX_le ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ)
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ)
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 2 : ℤ)
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a, X a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    simp only [Prod.mk.injEq] at hab
    rcases hab with ⟨h0, h1, h2, _⟩
    have h0_n : (a 0 : ℕ) = (b 0 : ℕ) := Int.ofNat.inj h0
    have h1_n : (a 1 : ℕ) = (b 1 : ℕ) := Int.ofNat.inj h1
    have h2_n : (a 2 : ℕ) = (b 2 : ℕ) := Int.ofNat.inj h2
    have hsa := (hS a (Finset.mem_coe.mp ha)).2
    have hsb := (hS b (Finset.mem_coe.mp hb)).2
    rw [Fin.sum_univ_four] at hsa hsb
    have h3_pow : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by
      rw [h0_n, h1_n, h2_n] at hsa
      omega
    have h3_n : (a 3 : ℕ) = (b 3 : ℕ) := Nat.pow_left_injective (by decide : 4 ≠ 0) h3_pow
    funext i; fin_cases i
    · exact Fin.ext h0_n
    · exact Fin.ext h1_n
    · exact Fin.ext h2_n
    · exact Fin.ext h3_n
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have hX := hX_pos a ha
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) := by nlinarith
    dsimp [L₁, L₂, L₃]; nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * X a ≤ ((A * n ^ (d + 3) : ℕ) : ℤ) := by
    intro a ha
    have hc_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have hc_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h012 := three_pos_factors_prod_bounds
      (hc_ge 0) (hc_le 0) (hc_ge 1) (hc_le 1) (hc_ge 2) (hc_le 2)
    have hX := hX_le a ha
    have hX_ge := hX_pos a ha
    have h_mul := mul_le_mul h012.2 hX (by linarith) (by positivity)
    dsimp [L₁, L₂, L₃]
    push_cast at h_mul ⊢
    linarith [h_mul, (by ring : (n : ℤ) ^ 3 * ((A : ℤ) * (n : ℤ) ^ d) = (A : ℤ) * (n : ℤ) ^ (d + 3))]
  have hM_pos : 1 ≤ A * n ^ (d + 3) := Nat.mul_pos hA (Nat.pow_pos hn)
  have hbound := hmeta (A * n ^ (d + 3)) hM_pos S L₁ L₂ L₃ X hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * X a) = f := rfl
  rw [h_eq_f] at hbound
  have hM_rpow : ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) =
      (A : ℝ) ^ (ε / ((d : ℝ) + 3)) * (n : ℝ) ^ ε := by
    have hnd : ((n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) = (n : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) (d + 3), ← Real.rpow_mul (by positivity)]
      have hexp : ((d + 3 : ℕ) : ℝ) * (ε / ((d : ℝ) + 3)) = ε := by
        push_cast; exact mul_div_cancel₀ ε (ne_of_gt hd3_pos)
      rw [hexp]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), hnd]
  calc (S.card : ℝ)
    _ ≤ K * ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **207th Unconditional Fiber Reduction ($a_0 a_1 a_2 (a_0 + a_1 + a_2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 (a_0 + a_1 + a_2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_mul_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_three_coord_mul_image 3 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 0 ≤ (a 1 : ℤ) := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) := by positivity
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((3 * n ^ 1 : ℕ) : ℤ) := by
    intro a _ha
    have hc : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    dsimp [X]; linarith [hc 0, hc 1, hc 2]
  exact hmeta n hn S hS X hX_pos hX_le

/-- **208th Unconditional Fiber Reduction ($a_0 a_1 a_2 (a_0^2 + a_1^2 + a_2^2)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 (a_0^2 + a_1^2 + a_2^2)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_mul_sq_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_three_coord_mul_image 3 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    dsimp [X]; linarith [sq_nonneg (a 1 : ℤ), sq_nonneg (a 2 : ℤ)]
  have hX_le : ∀ a ∈ S, X a ≤ ((3 * n ^ 2 : ℕ) : ℤ) := by
    intro a _ha
    have hc : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) ^ 2 :=
      fun i ↦ by exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) 2
    dsimp [X]; linarith [hc 0, hc 1, hc 2]
  exact hmeta n hn S hS X hX_pos hX_le

/-- **209th Unconditional Fiber Reduction ($a_0 a_1 a_2 (a_0^4 + a_1^4 + a_2^4)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 (a_0^4 + a_1^4 + a_2^4) = a_0 a_1 a_2 (n - a_3^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_mul_biquadrate_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) *
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_three_coord_mul_image 1 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h1 : 0 ≤ (a 1 : ℤ) ^ 4 := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) ^ 4 := by positivity
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((1 * n ^ 1 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have h3 : 0 ≤ (a 3 : ℤ) ^ 4 := by positivity
    dsimp [X]; linarith
  exact hmeta n hn S hS X hX_pos hX_le

/-- **210th Unconditional Fiber Reduction ($a_0 a_1 a_2 (a_0 + a_1 + a_2 + a_3)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 (a_0 + a_1 + a_2 + a_3)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_three_coord_mul_total_sum_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_three_coord_mul_image 4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ :=
    fun a ↦ (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 0 ≤ (a 1 : ℤ) := by positivity
    have h2 : 0 ≤ (a 2 : ℤ) := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) := by positivity
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a _ha
    have hc : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    dsimp [X]; linarith [hc 0, hc 1, hc 2, hc 3]
  exact hmeta n hn S hS X hX_pos hX_le

/-- **Meta-Theorem L (Master $(n a_0^8 + \mathcal{E}_3(a))$-Multiplier Collapse Principle on $S_4(n)$)**:
For any constants $A, d \ge 1$ and $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$,
any subset $S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, and any integer map
$X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying $1 \le X(a) \le A n^d$ on $S$,
the product $f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4) X(a) = (n a_0^8 + \mathcal{E}_3(a)) X(a)$
satisfies $(S.\text{card} : \mathbb{R}) \le C n^\varepsilon ((S.\text{image } f).\text{card} : \mathbb{R})$. -/
theorem card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ S, 1 ≤ X a)
      (_hX_le : ∀ a ∈ S, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd3_pos : (0 : ℝ) < (d : ℝ) + 3 := by positivity
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_three_prod_mul_image_of_injective (ε / ((d : ℝ) + 3)) (by positivity)
  let C : ℝ := K * (A : ℝ) ^ (ε / ((d : ℝ) + 3))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hA)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_pos hX_le ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    have hL1 : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 :=
      congrArg Prod.fst hab
    have hL2 : (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 :=
      congrArg (Prod.fst ∘ Prod.snd) hab
    have hL3 : (a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 :=
      congrArg (Prod.snd ∘ Prod.snd) hab
    have hsa := (hS a ha).2
    rw [Fin.sum_univ_four] at hsa
    have hsa_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsa
    have hsb := (hS b hb).2
    rw [Fin.sum_univ_four] at hsb
    have hsb_z : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsb
    have h0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have h1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have h2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have h3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have h0_nat : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast h0_z
    have h1_nat : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast h1_z
    have h2_nat : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast h2_z
    have h3_nat : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast h3_z
    ext i
    fin_cases i
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h0_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h1_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h2_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h3_nat
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have hL1 : 1 ≤ L₁ a := by dsimp [L₁]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity]
    have hL2 : 1 ≤ L₂ a := by dsimp [L₂]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have hL3 : 1 ≤ L₃ a := by dsimp [L₃]; linarith [show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hX := hX_pos a ha
    have h12 : 1 ≤ L₁ a * L₂ a := by nlinarith
    have h123 : 1 ≤ L₁ a * L₂ a * L₃ a := by nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * X a ≤ ((A * n ^ (d + 3) : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have hL1_ge : 1 ≤ L₁ a := by dsimp [L₁]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity]
    have hL2_ge : 1 ≤ L₂ a := by dsimp [L₂]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have hL3_ge : 1 ≤ L₃ a := by dsimp [L₃]; linarith [show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL1_le : L₁ a ≤ (n : ℤ) := by
      dsimp [L₁]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL2_le : L₂ a ≤ (n : ℤ) := by
      dsimp [L₂]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL3_le : L₃ a ≤ (n : ℤ) := by
      dsimp [L₃]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have h123 := three_pos_factors_prod_bounds hL1_ge hL1_le hL2_ge hL2_le hL3_ge hL3_le
    have hX := hX_le a ha
    have hX_ge := hX_pos a ha
    have h_mul := mul_le_mul h123.2 hX (by linarith) (by positivity)
    push_cast at h_mul ⊢
    linarith [h_mul, (by ring : (n : ℤ) ^ 3 * ((A : ℤ) * (n : ℤ) ^ d) = (A : ℤ) * (n : ℤ) ^ (d + 3))]
  have hM_pos : 1 ≤ A * n ^ (d + 3) := Nat.mul_pos hA (Nat.pow_pos hn)
  have hbound := hmeta (A * n ^ (d + 3)) hM_pos S L₁ L₂ L₃ X hinj hpos hle
  have h_eq_f : (fun a ↦ L₁ a * L₂ a * L₃ a * X a) = f := rfl
  rw [h_eq_f] at hbound
  have hM_rpow : ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) =
      (A : ℝ) ^ (ε / ((d : ℝ) + 3)) * (n : ℝ) ^ ε := by
    have hnd : ((n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) = (n : ℝ) ^ ε := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) (d + 3), ← Real.rpow_mul (by positivity)]
      have hexp : ((d + 3 : ℕ) : ℝ) * (ε / ((d : ℝ) + 3)) = ε := by
        push_cast; exact mul_div_cancel₀ ε (ne_of_gt hd3_pos)
      rw [hexp]
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), hnd]
  calc (S.card : ℝ)
    _ ≤ K * ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by dsimp [C]; rw [hM_rpow]; ring

/-- **211th Unconditional Fiber Reduction (Four-Factor Biquadrate Pairwise Sum Product)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4)(a_1^4 + a_2^4)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_four_biquadrate_pair_sum_prod_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      1 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h1 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h2 : 0 ≤ (a 2 : ℤ) ^ 4 := by positivity
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((1 * n ^ 1 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have h0 : 0 ≤ (a 0 : ℤ) ^ 4 := by positivity
    have h3 : 0 ≤ (a 3 : ℤ) ^ 4 := by positivity
    dsimp [X]; linarith
  exact hmeta n hn S hS X hX_pos hX_le

/-- **212th Unconditional Fiber Reduction ($(n a_0^8 + \mathcal{E}_3(a)) \mathcal{E}_2(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n a_0^8 + \mathcal{E}_3(a)) \mathcal{E}_2(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_E2_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      6 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 := fun i j ↦ by positivity
    dsimp [X]; linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((6 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h_p4 : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod : ∀ i j : Fin 4, (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 ≤ (n : ℤ) ^ 2 := by
      intro i j
      have hij := mul_le_mul (h_p4 i) (h_p4 j) (by positivity) (by positivity)
      linarith [(by ring : (n : ℤ) * (n : ℤ) = (n : ℤ) ^ 2)]
    dsimp [X]; linarith [h_prod 0 1, h_prod 0 2, h_prod 0 3, h_prod 1 2, h_prod 1 3, h_prod 2 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **213th Unconditional Fiber Reduction ($(n a_0^8 + \mathcal{E}_3(a)) \mathcal{E}_3(a)$)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any $n \ge 1$ and any subset
$S$ of positive representations $a_0^4 + a_1^4 + a_2^4 + a_3^4 = n$, the cardinality of $S$
is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n a_0^8 + \mathcal{E}_3(a)) \mathcal{E}_3(a)$ achieved on $S$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_E3_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 3 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h24 : 1 ≤ (a 2 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 :=
      fun i j k ↦ by positivity
    dsimp [X]; linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h4_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
    have h4_le : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 ≤ (n : ℤ) ^ 3 :=
      fun i j k ↦ (three_pos_factors_prod_bounds
        (h4_ge i) (h4_le i) (h4_ge j) (h4_le j) (h4_ge k) (h4_le k)).2
    dsimp [X]; linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- The canonical finite set of ordered positive fourth-power representations of $n$:
$S_4(n) = \{a \in \text{Fin } 4 \to \text{Fin } (n + 1) \mid (\forall i, 0 < a_i) \wedge \sum_{i=0}^3 a_i^4 = n\}$,
whose cardinality is definitionally equal to `representationCount 4 n`. -/
def fourthPowerRepSet (n : ℕ) : Finset (Fin 4 → Fin (n + 1)) :=
  (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)

/-- Every element of `fourthPowerRepSet n` has positive coordinates whose fourth powers sum to `n`. -/
theorem fourthPowerRepSet_spec (n : ℕ) :
    ∀ a ∈ fourthPowerRepSet n, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n :=
  fun _a ha ↦ (Finset.mem_filter.mp ha).2

/-- **Canonical $e_4(a)$-Multiplier Collapse on `fourthPowerRepSet n`**:
For any constants $A, d \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for all
$n \ge 1$ and any integer map $X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying $1 \le X(a) \le A n^d$ on `fourthPowerRepSet n`, the cardinality of `fourthPowerRepSet n`
(i.e. $r_4(n)$) is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 a_3 X(a)$ on `fourthPowerRepSet n`. -/
theorem card_fourthPowerRepSet_le_mul_e4_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ fourthPowerRepSet n, 1 ≤ X a)
      (_hX_le : ∀ a ∈ fourthPowerRepSet n, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) * X a
      ((fourthPowerRepSet n).card : ℝ) ≤
        C * (n : ℝ) ^ ε * (((fourthPowerRepSet n).image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_e4_mul_image A d hA hd ε hε
  exact ⟨C, hC, fun n hn X hX_pos hX_le ↦
    hmeta n hn (fourthPowerRepSet n) (fourthPowerRepSet_spec n) X hX_pos hX_le⟩

/-- **Canonical Three-Coordinate $a_0 a_1 a_2$-Multiplier Collapse on `fourthPowerRepSet n`**:
For any constants $A, d \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for all
$n \ge 1$ and any integer map $X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying $1 \le X(a) \le A n^d$ on `fourthPowerRepSet n`, the cardinality of `fourthPowerRepSet n`
(i.e. $r_4(n)$) is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = a_0 a_1 a_2 X(a)$ on `fourthPowerRepSet n`. -/
theorem card_fourthPowerRepSet_le_mul_three_coord_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ fourthPowerRepSet n, 1 ≤ X a)
      (_hX_le : ∀ a ∈ fourthPowerRepSet n, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * X a
      ((fourthPowerRepSet n).card : ℝ) ≤
        C * (n : ℝ) ^ ε * (((fourthPowerRepSet n).image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ := card_four_fourth_powers_le_mul_three_coord_mul_image A d hA hd ε hε
  exact ⟨C, hC, fun n hn X hX_pos hX_le ↦
    hmeta n hn (fourthPowerRepSet n) (fourthPowerRepSet_spec n) X hX_pos hX_le⟩

/-- **Canonical Anchor-Biquadrate-Pair-Sum $(n a_0^8 + \mathcal{E}_3(a))$-Multiplier Collapse on `fourthPowerRepSet n`**:
For any constants $A, d \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for all
$n \ge 1$ and any integer map $X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying $1 \le X(a) \le A n^d$ on `fourthPowerRepSet n`, the cardinality of `fourthPowerRepSet n`
(i.e. $r_4(n)$) is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (a_0^4 + a_1^4)(a_0^4 + a_2^4)(a_0^4 + a_3^4) X(a)$ on `fourthPowerRepSet n`. -/
theorem card_fourthPowerRepSet_le_mul_zero_biquadrate_pair_sum_prod_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ fourthPowerRepSet n, 1 ≤ X a)
      (_hX_le : ∀ a ∈ fourthPowerRepSet n, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
      ((fourthPowerRepSet n).card : ℝ) ≤
        C * (n : ℝ) ^ ε * (((fourthPowerRepSet n).image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image A d hA hd ε hε
  exact ⟨C, hC, fun n hn X hX_pos hX_le ↦
    hmeta n hn (fourthPowerRepSet n) (fourthPowerRepSet_spec n) X hX_pos hX_le⟩

/-- **214th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $s_8$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the map
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) s_8(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big)(a_0^8 + a_1^8 + a_2^8 + a_3^8)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_s8_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h08 : 1 ≤ (a 0 : ℤ) ^ 8 := by exact_mod_cast Nat.one_le_pow 8 (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 8 := fun i ↦ by positivity
    dsimp [X]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h8_le : ∀ i : Fin 4, (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 2 := by
      intro i
      have h4_le : (a i : ℕ) ^ 4 ≤ n :=
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      have h8_nat : (a i : ℕ) ^ 8 ≤ n ^ 2 := by
        calc (a i : ℕ) ^ 8 = ((a i : ℕ) ^ 4) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h4_le 2
      exact_mod_cast h8_nat
    dsimp [X]; linarith [h8_le 0, h8_le 1, h8_le 2, h8_le 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **215th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $e_1$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the map
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) e_1(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big)(a_0 + a_1 + a_2 + a_3)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_e1_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : 1 ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [X]; linarith
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a _ha
    have h0 : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 0).isLt
    have h1 : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 1).isLt
    have h2 : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 2).isLt
    have h3 : (a 3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 3).isLt
    dsimp [X]; linarith
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **216th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $E_1$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the map
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) E_1(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big)(a_0^2 + a_1^2 + a_2^2 + a_3^2)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_E1_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h02 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 2 := fun i ↦ by positivity
    dsimp [X]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h2_le : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) := by
      intro i
      have h4_le : (a i : ℕ) ^ 4 ≤ n :=
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      have h2_4 : (a i : ℕ) ^ 2 ≤ (a i : ℕ) ^ 4 :=
        Nat.pow_le_pow_right ((hS a ha).1 i) (by decide)
      exact_mod_cast h2_4.trans h4_le
    dsimp [X]; linarith [h2_le 0, h2_le 1, h2_le 2, h2_le 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **217th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $e_2$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the map
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) e_2(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) \sum_{0 \le i < j \le 3} a_i a_j$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_e2_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      6 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) + (a 0 : ℤ) * (a 2 : ℤ) + (a 0 : ℤ) * (a 3 : ℤ) +
    (a 1 : ℤ) * (a 2 : ℤ) + (a 1 : ℤ) * (a 3 : ℤ) + (a 2 : ℤ) * (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) * (a j : ℤ) := fun i j ↦ by positivity
    dsimp [X]; linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((6 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have h_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have h_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_prod2 : ∀ i j : Fin 4, (a i : ℤ) * (a j : ℤ) ≤ (n : ℤ) ^ 2 := by
      intro i j
      have h1 := h_ge i; have h2 := h_le i; have h3 := h_ge j; have h4 := h_le j
      nlinarith
    dsimp [X]; linarith [h_prod2 0 1, h_prod2 0 2, h_prod2 0 3, h_prod2 1 2, h_prod2 1 3, h_prod2 2 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **218th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $e_3$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the map
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) e_3(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big) \sum_{0 \le i < j < k \le 3} a_i a_j a_k$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_e3_image (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) +
         (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
         (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) +
         (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 3 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) +
    (a 0 : ℤ) * (a 1 : ℤ) * (a 3 : ℤ) +
    (a 0 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ) +
    (a 1 : ℤ) * (a 2 : ℤ) * (a 3 : ℤ)
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h01 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) * (a j : ℤ) * (a k : ℤ) :=
      fun i j k ↦ by positivity
    dsimp [X]; linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    have h_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) := fun i ↦ by exact_mod_cast (hS a ha).1 i
    have h_le : ∀ i : Fin 4, (a i : ℤ) ≤ (n : ℤ) :=
      fun i ↦ by exact_mod_cast Nat.le_of_lt_succ (a i).isLt
    have h_prod3 : ∀ i j k : Fin 4, (a i : ℤ) * (a j : ℤ) * (a k : ℤ) ≤ (n : ℤ) ^ 3 :=
      fun i j k ↦ (three_pos_factors_prod_bounds
        (h_ge i) (h_le i) (h_ge j) (h_le j) (h_ge k) (h_le k)).2
    dsimp [X]; linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **Meta-Theorem M (Master Three-Biquadrate-Sum Product Collapse Principle on $S_4(n)$)**:
Because $(a_0^4 + a_1^4 + a_2^4, a_0^4 + a_1^4 + a_3^4, a_0^4 + a_2^4 + a_3^4) = (n - a_3^4, n - a_2^4, n - a_1^4)$
is globally injective on $S_4(n)$, for any constants $A, d \ge 1$ and any $\varepsilon > 0$, there
exists $C > 0$ such that for all $n \ge 1$, any subset $S \subseteq S_4(n)$ of positive fourth-power
representations of $n$, and any integer map $X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying $1 \le X(a) \le A n^d$ on $S$, the product map
$$f(a) = (a_0^4 + a_1^4 + a_2^4)(a_0^4 + a_1^4 + a_3^4)(a_0^4 + a_2^4 + a_3^4) X(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ S, 1 ≤ X a)
      (_hX_le : ∀ a ∈ S, X a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd3_pos : (0 : ℝ) < (d : ℝ) + 3 := by positivity
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_three_prod_mul_image_of_injective (ε / ((d : ℝ) + 3)) (by positivity)
  let C : ℝ := K * (A : ℝ) ^ (ε / ((d : ℝ) + 3))
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hA)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_pos hX_le ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    have hL1 : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 =
        (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 := congrArg Prod.fst hab
    have hL2 : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 =
        (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 := congrArg (Prod.fst ∘ Prod.snd) hab
    have hL3 : (a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 =
        (b 0 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 := congrArg (Prod.snd ∘ Prod.snd) hab
    have hsa := (hS a ha).2
    rw [Fin.sum_univ_four] at hsa
    have hsa_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsa
    have hsb := (hS b hb).2
    rw [Fin.sum_univ_four] at hsb
    have hsb_z : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsb
    have h0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have h1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by linarith
    have h2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by linarith
    have h3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by linarith
    have h0_nat : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast h0_z
    have h1_nat : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast h1_z
    have h2_nat : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast h2_z
    have h3_nat : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast h3_z
    ext i
    fin_cases i
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h0_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h1_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h2_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h3_nat
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * X a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have hL1 : 1 ≤ L₁ a := by
      dsimp [L₁]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have hL2 : 1 ≤ L₂ a := by
      dsimp [L₂]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL3 : 1 ≤ L₃ a := by
      dsimp [L₃]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hX := hX_pos a ha
    have h12 : 1 ≤ L₁ a * L₂ a := by nlinarith
    have h123 : 1 ≤ L₁ a * L₂ a * L₃ a := by nlinarith
    nlinarith
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * X a ≤ ((A * n ^ (d + 3) : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have h0 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have hL1_ge : 1 ≤ L₁ a := by
      dsimp [L₁]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have hL2_ge : 1 ≤ L₂ a := by
      dsimp [L₂]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL3_ge : 1 ≤ L₃ a := by
      dsimp [L₃]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL1_le : L₁ a ≤ (n : ℤ) := by dsimp [L₁]; linarith [show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hL2_le : L₂ a ≤ (n : ℤ) := by dsimp [L₂]; linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity]
    have hL3_le : L₃ a ≤ (n : ℤ) := by dsimp [L₃]; linarith [show 0 ≤ (a 1 : ℤ) ^ 4 by positivity]
    have hL123 := (three_pos_factors_prod_bounds hL1_ge hL1_le hL2_ge hL2_le hL3_ge hL3_le).2
    have hL123_pos := (three_pos_factors_prod_bounds hL1_ge hL1_le hL2_ge hL2_le hL3_ge hL3_le).1
    have hX := hX_le a ha
    have hX_ge := hX_pos a ha
    have hAn_ge : (0 : ℤ) ≤ ((A * n ^ d : ℕ) : ℤ) := by positivity
    calc L₁ a * L₂ a * L₃ a * X a
        ≤ (n : ℤ) ^ 3 * ((A * n ^ d : ℕ) : ℤ) := by nlinarith
      _ = ((A * n ^ (d + 3) : ℕ) : ℤ) := by push_cast; ring
  have hM_pos : 1 ≤ A * n ^ (d + 3) :=
    Nat.mul_pos (Nat.succ_le_iff.mp hA) (Nat.pow_pos (Nat.succ_le_iff.mp hn))
  have hbound := hmeta (A * n ^ (d + 3)) hM_pos S L₁ L₂ L₃ X hinj hpos hle
  have hrpow : ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) =
      (A : ℝ) ^ (ε / ((d : ℝ) + 3)) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) (d + 3), ← Real.rpow_mul (by positivity), Nat.cast_add,
      Nat.cast_ofNat, mul_div_cancel₀ ε (ne_of_gt hd3_pos)]
  calc (S.card : ℝ)
      ≤ K * ((A * n ^ (d + 3) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 3)) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        dsimp [C]; rw [hrpow]; ring

/-- **Meta-Theorem N (Master $S_4$-Symmetric Complement-Biquadrate Multiplier Collapse Principle on $S_4(n)$)**:
For any constants $A, d \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for all
$n \ge 1$, any subset $S \subseteq S_4(n)$ of positive fourth-power representations of $n$, and
any integer map $Y : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying
$1 \le Y(a) \le A n^d$ on $S$, the product map
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) Y(a) = \prod_{i=0}^3 (n - a_i^4) \cdot Y(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (_hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (Y : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hY_pos : ∀ a ∈ S, 1 ≤ Y a)
      (_hY_le : ∀ a ∈ S, Y a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) * Y a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_three_biquadrate_sum_prod_mul_image
      A (d + 1) hA (Nat.le_add_left 1 d) ε hε
  refine ⟨C, hC, fun n hn S hS Y hY_pos hY_le ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * Y a
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have hL0 : 1 ≤ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      linarith [show 0 ≤ (a 2 : ℤ) ^ 4 by positivity, show 0 ≤ (a 3 : ℤ) ^ 4 by positivity]
    have hY := hY_pos a ha
    dsimp [X]; nlinarith
  have hX_le : ∀ a ∈ S, X a ≤ ((A * n ^ (d + 1) : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have hL0_le : (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 ≤ (n : ℤ) := by
      linarith [show 0 ≤ (a 0 : ℤ) ^ 4 by positivity]
    have hL0_ge : 0 ≤ (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by positivity
    have hY := hY_le a ha
    have hY_ge := hY_pos a ha
    have hAn_ge : (0 : ℤ) ≤ ((A * n ^ d : ℕ) : ℤ) := by positivity
    calc X a
        ≤ (n : ℤ) * ((A * n ^ d : ℕ) : ℤ) := by
          change ((a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * Y a ≤
            (n : ℤ) * ((A * n ^ d : ℕ) : ℤ)
          nlinarith
      _ = ((A * n ^ (d + 1) : ℕ) : ℤ) := by push_cast; ring
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **219th Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $\mathcal{E}_2$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) \mathcal{E}_2(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_biquadrate_two_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      1 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 := fun i j ↦ by positivity
    dsimp [Y]; linarith [h_nn 0 2, h_nn 0 3, h_nn 1 2, h_nn 1 3, h_nn 2 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((1 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hs
    have h_sq : 0 ≤ (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8 := by positivity
    have h_id : 2 * Y a + ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8) =
        ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) ^ 2 := by
      dsimp [Y]; ring
    rw [hs_z] at h_id
    have hY_ge := hY_pos a ha
    push_cast
    linarith
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **220th Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $\mathcal{E}_3$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) \mathcal{E}_3(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_biquadrate_three_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
         (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      4 3 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
    (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h04 : 1 ≤ (a 0 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 0 : ℕ) ((hS a ha).1 0)
    have h14 : 1 ≤ (a 1 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 1 : ℕ) ((hS a ha).1 1)
    have h24 : 1 ≤ (a 2 : ℤ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (a 2 : ℕ) ((hS a ha).1 2)
    have h01 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 := by nlinarith
    have h012 : 1 ≤ (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 := by nlinarith
    have h_nn : ∀ i j k : Fin 4, 0 ≤ (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 :=
      fun i j k ↦ by positivity
    dsimp [Y]; linarith [h_nn 0 1 3, h_nn 0 2 3, h_nn 1 2 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ 3 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h4_ge : ∀ i : Fin 4, 1 ≤ (a i : ℤ) ^ 4 :=
      fun i ↦ by exact_mod_cast Nat.one_le_pow 4 (a i : ℕ) ((hS a ha).1 i)
    have h4_le : ∀ i : Fin 4, (a i : ℤ) ^ 4 ≤ (n : ℤ) := by
      intro i
      exact_mod_cast (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
    have h_prod3 : ∀ i j k : Fin 4,
        (a i : ℤ) ^ 4 * (a j : ℤ) ^ 4 * (a k : ℤ) ^ 4 ≤ (n : ℤ) ^ 3 :=
      fun i j k ↦ (three_pos_factors_prod_bounds
        (h4_ge i) (h4_le i) (h4_ge j) (h4_le j) (h4_ge k) (h4_le k)).2
    dsimp [Y]; linarith [h_prod3 0 1 2, h_prod3 0 1 3, h_prod3 0 2 3, h_prod3 1 2 3]
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **221st Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $s_8$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) s_8(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_s8_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      4 2 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 8 + (a 1 : ℤ) ^ 8 + (a 2 : ℤ) ^ 8 + (a 3 : ℤ) ^ 8
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h08 : 1 ≤ (a 0 : ℤ) ^ 8 := by exact_mod_cast Nat.one_le_pow 8 (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 8 := fun i ↦ by positivity
    dsimp [Y]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ 2 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h8_le : ∀ i : Fin 4, (a i : ℤ) ^ 8 ≤ (n : ℤ) ^ 2 := by
      intro i
      have h4_le : (a i : ℕ) ^ 4 ≤ n :=
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      have h8_nat : (a i : ℕ) ^ 8 ≤ n ^ 2 := by
        calc (a i : ℕ) ^ 8 = ((a i : ℕ) ^ 4) ^ 2 := by ring
        _ ≤ n ^ 2 := Nat.pow_le_pow_left h4_le 2
      exact_mod_cast h8_nat
    dsimp [Y]; linarith [h8_le 0, h8_le 1, h8_le 2, h8_le 3]
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **222nd Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $e_1$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) e_1(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_e1_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ))
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ) + (a 3 : ℤ)
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h0 : 1 ≤ (a 0 : ℤ) := by exact_mod_cast (hS a ha).1 0
    have h1 : 1 ≤ (a 1 : ℤ) := by exact_mod_cast (hS a ha).1 1
    have h2 : 1 ≤ (a 2 : ℤ) := by exact_mod_cast (hS a ha).1 2
    have h3 : 1 ≤ (a 3 : ℤ) := by exact_mod_cast (hS a ha).1 3
    dsimp [Y]; linarith
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a _ha
    have h0 : (a 0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 0).isLt
    have h1 : (a 1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 1).isLt
    have h2 : (a 2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 2).isLt
    have h3 : (a 3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ (a 3).isLt
    dsimp [Y]; linarith
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **223rd Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $E_1$ Collapse)**:
For any $\varepsilon > 0$, there exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of
positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big) E_1(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_E1_image
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      4 1 (by decide) (by decide) ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ 2 + (a 1 : ℤ) ^ 2 + (a 2 : ℤ) ^ 2 + (a 3 : ℤ) ^ 2
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h02 : 1 ≤ (a 0 : ℤ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ 2 := fun i ↦ by positivity
    dsimp [Y]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ 1 : ℕ) : ℤ) := by
    intro a ha
    have hs := (hS a ha).2
    have h2_le : ∀ i : Fin 4, (a i : ℤ) ^ 2 ≤ (n : ℤ) := by
      intro i
      have h4_le : (a i : ℕ) ^ 4 ≤ n :=
        (Finset.single_le_sum (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
      have h2_4 : (a i : ℕ) ^ 2 ≤ (a i : ℕ) ^ 4 :=
        Nat.pow_le_pow_right ((hS a ha).1 i) (by decide)
      exact_mod_cast h2_4.trans h4_le
    dsimp [Y]; linarith [h2_le 0, h2_le 1, h2_le 2, h2_le 3]
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **Canonical $S_4$-Symmetric Complement-Biquadrate Multiplier Collapse on `fourthPowerRepSet n`**:
For any constants $A, d \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for all
$n \ge 1$ and any integer map $Y : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying $1 \le Y(a) \le A n^d$ on `fourthPowerRepSet n`, the cardinality of `fourthPowerRepSet n`
(i.e. $r_4(n)$) is at most $C n^\varepsilon$ times the number of distinct values of
$f(a) = (n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)) Y(a)$ on `fourthPowerRepSet n`. -/
theorem card_fourthPowerRepSet_le_mul_complement_biquadrate_prod_mul_image
    (A d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (Y : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hY_pos : ∀ a ∈ fourthPowerRepSet n, 1 ≤ Y a)
      (_hY_le : ∀ a ∈ fourthPowerRepSet n, Y a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) * Y a
      ((fourthPowerRepSet n).card : ℝ) ≤
        C * (n : ℝ) ^ ε * (((fourthPowerRepSet n).image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image A d hA hd ε hε
  exact ⟨C, hC, fun n hn Y hY_pos hY_le ↦
    hmeta n hn (fourthPowerRepSet n) (fourthPowerRepSet_spec n) Y hY_pos hY_le⟩

/-- **Meta-Theorem O (Master Weighted Complement-Biquadrate Multiplier Collapse Principle on $S_4(n)$)**:
For any integer weights $r \ge s \ge 1$, any constants $A, d \ge 1$, and any $\varepsilon > 0$,
there exists $C > 0$ such that for all $n \ge 1$, any subset $S \subseteq S_4(n)$ of positive
fourth-power representations of $n$, and any integer map
$Y : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying $1 \le Y(a) \le A n^d$ on $S$,
the $S_4$-symmetric weighted complement-biquadrate product map
$$f(a) = \prod_{i=0}^3 (r n - s a_i^4) \cdot Y(a) = \big(r^3(r-s) n^4 + r^2 s^2 n^2 \mathcal{E}_2(a) - r s^3 n \mathcal{E}_3(a) + s^4 \mathcal{E}_4(a)\big) Y(a)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_weighted_complement_biquadrate_prod_mul_image
    (r s A d : ℕ) (hs : 1 ≤ s) (hrs : s ≤ r) (hA : 1 ≤ A) (_hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (Y : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hY_pos : ∀ a ∈ S, 1 ≤ Y a)
      (_hY_le : ∀ a ∈ S, Y a ≤ ((A * n ^ d : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4) * Y a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd4_pos : (0 : ℝ) < (d : ℝ) + 4 := by positivity
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_three_prod_mul_image_of_injective (ε / ((d : ℝ) + 4)) (by positivity)
  have hr : 1 ≤ r := hs.trans hrs
  let B : ℕ := r ^ 4 * A
  have hB : 1 ≤ B := Nat.mul_pos (Nat.pow_pos (Nat.succ_le_iff.mp hr)) (Nat.succ_le_iff.mp hA)
  let C : ℝ := K * (B : ℝ) ^ (ε / ((d : ℝ) + 4))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hB)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS Y hY_pos hY_le ↦ ?_⟩
  intro f
  let L₁ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4
  let L₂ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4
  let L₃ : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4
  let H : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) * Y a
  have hs_z : 1 ≤ (s : ℤ) := by exact_mod_cast hs
  have hrs_z : (s : ℤ) ≤ (r : ℤ) := by exact_mod_cast hrs
  have hinj : Set.InjOn (fun a ↦ (L₁ a, L₂ a, L₃ a)) (S : Set (Fin 4 → Fin (n + 1))) := by
    intro a ha b hb hab
    have hL1 : (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4 =
        (r : ℤ) * (n : ℤ) - (s : ℤ) * (b 1 : ℤ) ^ 4 := congrArg Prod.fst hab
    have hL2 : (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4 =
        (r : ℤ) * (n : ℤ) - (s : ℤ) * (b 2 : ℤ) ^ 4 := congrArg (Prod.fst ∘ Prod.snd) hab
    have hL3 : (r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4 =
        (r : ℤ) * (n : ℤ) - (s : ℤ) * (b 3 : ℤ) ^ 4 := congrArg (Prod.snd ∘ Prod.snd) hab
    have hsa := (hS a ha).2
    rw [Fin.sum_univ_four] at hsa
    have hsa_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsa
    have hsb := (hS b hb).2
    rw [Fin.sum_univ_four] at hsb
    have hsb_z : (b 0 : ℤ) ^ 4 + (b 1 : ℤ) ^ 4 + (b 2 : ℤ) ^ 4 + (b 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsb
    have h1_z : (a 1 : ℤ) ^ 4 = (b 1 : ℤ) ^ 4 := by nlinarith only [hL1, hs_z]
    have h2_z : (a 2 : ℤ) ^ 4 = (b 2 : ℤ) ^ 4 := by nlinarith only [hL2, hs_z]
    have h3_z : (a 3 : ℤ) ^ 4 = (b 3 : ℤ) ^ 4 := by nlinarith only [hL3, hs_z]
    have h0_z : (a 0 : ℤ) ^ 4 = (b 0 : ℤ) ^ 4 := by linarith
    have h0_nat : (a 0 : ℕ) ^ 4 = (b 0 : ℕ) ^ 4 := by exact_mod_cast h0_z
    have h1_nat : (a 1 : ℕ) ^ 4 = (b 1 : ℕ) ^ 4 := by exact_mod_cast h1_z
    have h2_nat : (a 2 : ℕ) ^ 4 = (b 2 : ℕ) ^ 4 := by exact_mod_cast h2_z
    have h3_nat : (a 3 : ℕ) ^ 4 = (b 3 : ℕ) ^ 4 := by exact_mod_cast h3_z
    ext i
    fin_cases i
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h0_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h1_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h2_nat
    · exact Nat.pow_left_injective (by decide : 4 ≠ 0) h3_nat
  have hL_bounds : ∀ a ∈ S,
      (∀ i : Fin 4, 1 ≤ (r : ℤ) * (n : ℤ) - (s : ℤ) * (a i : ℤ) ^ 4) ∧
      (∀ i : Fin 4, (r : ℤ) * (n : ℤ) - (s : ℤ) * (a i : ℤ) ^ 4 ≤ (r : ℤ) * (n : ℤ)) := by
    intro a ha
    have hsa := (hS a ha).2
    rw [Fin.sum_univ_four] at hsa
    have hsa_z : (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 = (n : ℤ) := by
      exact_mod_cast hsa
    have h4_ge : ∀ j : Fin 4, 1 ≤ (a j : ℤ) ^ 4 :=
      fun j ↦ by exact_mod_cast Nat.one_le_pow 4 (a j : ℕ) ((hS a ha).1 j)
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h0 := h4_ge 0; have h1 := h4_ge 1; have h2 := h4_ge 2; have h3 := h4_ge 3
      fin_cases i <;> (dsimp; nlinarith only [h0, h1, h2, h3, hsa_z, hs_z, hrs_z])
    · have hi := h4_ge i
      nlinarith only [hi, hs_z]
  have hpos : ∀ a ∈ S, 1 ≤ L₁ a * L₂ a * L₃ a * H a := by
    intro a ha
    have hb := (hL_bounds a ha).1
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
    have hY := hY_pos a ha
    have h12 : 1 ≤ L₁ a * L₂ a := by dsimp [L₁, L₂]; nlinarith only [h1, h2]
    have h123 : 1 ≤ L₁ a * L₂ a * L₃ a := by dsimp [L₃]; nlinarith only [h12, h3]
    have hH : 1 ≤ H a := by dsimp [H]; nlinarith only [h0, hY]
    nlinarith only [h123, hH]
  have hle : ∀ a ∈ S, L₁ a * L₂ a * L₃ a * H a ≤ ((B * n ^ (d + 4) : ℕ) : ℤ) := by
    intro a ha
    have hb1 := (hL_bounds a ha).1
    have hb2 := (hL_bounds a ha).2
    have hL123 := (three_pos_factors_prod_bounds
      (hb1 1) (hb2 1) (hb1 2) (hb2 2) (hb1 3) (hb2 3)).2
    have hL123_pos := (three_pos_factors_prod_bounds
      (hb1 1) (hb2 1) (hb1 2) (hb2 2) (hb1 3) (hb2 3)).1
    have h0_ge := hb1 0
    have h0_le := hb2 0
    have hY := hY_le a ha
    have hY_ge := hY_pos a ha
    have hH_ge : 1 ≤ H a := by dsimp [H]; nlinarith only [h0_ge, hY_ge]
    have hH_le : H a ≤ ((r : ℤ) * (n : ℤ)) * ((A * n ^ d : ℕ) : ℤ) := by
      change ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) * Y a ≤
        ((r : ℤ) * (n : ℤ)) * ((A * n ^ d : ℕ) : ℤ)
      nlinarith only [h0_ge, h0_le, hY, hY_ge]
    have hrn_ge : 0 ≤ ((r : ℤ) * (n : ℤ)) ^ 3 := by positivity
    calc L₁ a * L₂ a * L₃ a * H a
        ≤ ((r : ℤ) * (n : ℤ)) ^ 3 * (((r : ℤ) * (n : ℤ)) * ((A * n ^ d : ℕ) : ℤ)) := by
          nlinarith only [hL123, hL123_pos, hH_ge, hH_le, hrn_ge]
      _ = ((B * n ^ (d + 4) : ℕ) : ℤ) := by dsimp [B]; ring
  have hM_pos : 1 ≤ B * n ^ (d + 4) :=
    Nat.mul_pos (Nat.succ_le_iff.mp hB) (Nat.pow_pos (Nat.succ_le_iff.mp hn))
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ L₁ a * L₂ a * L₃ a * H a
  have hbound : (S.card : ℝ) ≤
      K * ((B * n ^ (d + 4) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 4)) * ((S.image g).card : ℝ) :=
    hmeta (B * n ^ (d + 4)) hM_pos S L₁ L₂ L₃ H hinj hpos hle
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a _ha
    dsimp [g, f, L₁, L₂, L₃, H]; ring
  rw [h_img] at hbound
  have hrpow : ((B * n ^ (d + 4) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 4)) =
      (B : ℝ) ^ (ε / ((d : ℝ) + 4)) * (n : ℝ) ^ ε := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) (d + 4), ← Real.rpow_mul (by positivity), Nat.cast_add,
      Nat.cast_ofNat, mul_div_cancel₀ ε (ne_of_gt hd4_pos)]
  calc (S.card : ℝ)
      ≤ K * ((B * n ^ (d + 4) : ℕ) : ℝ) ^ (ε / ((d : ℝ) + 4)) * ((S.image f).card : ℝ) := hbound
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
        dsimp [C]; rw [hrpow]; ring

/-- **224th Unconditional Fiber Reduction on $S_4(n)$ (Weighted Complement-Biquadrate Product Times $s_m$ Collapse)**:
For any integer weights $r \ge s \ge 1$, any exponent $m \ge 1$, and any $\varepsilon > 0$, there
exists $C > 0$ such that for any subset $S \subseteq S_4(n)$ of positive fourth-power
representations of $n \ge 1$, the $S_4$-symmetric polynomial
$$f(a) = \prod_{i=0}^3 (r n - s a_i^4) \cdot s_m(a) = \prod_{i=0}^3 (r n - s a_i^4) \cdot (a_0^m + a_1^m + a_2^m + a_3^m)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_weighted_complement_biquadrate_prod_mul_power_sum_image
    (r s m : ℕ) (hs : 1 ≤ s) (hrs : s ≤ r) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 0 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 1 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 2 : ℤ) ^ 4) *
        ((r : ℤ) * (n : ℤ) - (s : ℤ) * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_weighted_complement_biquadrate_prod_mul_image
      r s 4 m hs hrs (by decide) hm ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h0m : 1 ≤ (a 0 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ m := fun i ↦ by positivity
    dsimp [Y]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ m : ℕ) : ℤ) := by
    intro a _ha
    have hm_le : ∀ i : Fin 4, (a i : ℤ) ^ m ≤ (n : ℤ) ^ m := by
      intro i
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) m
    dsimp [Y]; linarith [hm_le 0, hm_le 1, hm_le 2, hm_le 3]
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **225th Unconditional Fiber Reduction on $S_4(n)$ ($S_4$-Symmetric Complement-Biquadrate Product Times $s_m$ Collapse)**:
For any exponent $m \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any subset
$S \subseteq S_4(n)$ of positive fourth-power representations of $n \ge 1$, the $S_4$-symmetric
polynomial
$$f(a) = \big(n^2 \mathcal{E}_2(a) - n \mathcal{E}_3(a) + \mathcal{E}_4(a)\big)(a_0^m + a_1^m + a_2^m + a_3^m)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_power_sum_image
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) ^ 2 *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 + (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) -
         (n : ℤ) *
          ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
           (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) +
         (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4) *
        ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_complement_biquadrate_prod_mul_image
      4 m (by decide) hm ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let Y : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m
  have hY_pos : ∀ a ∈ S, 1 ≤ Y a := by
    intro a ha
    have h0m : 1 ≤ (a 0 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ m := fun i ↦ by positivity
    dsimp [Y]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hY_le : ∀ a ∈ S, Y a ≤ ((4 * n ^ m : ℕ) : ℤ) := by
    intro a _ha
    have hm_le : ∀ i : Fin 4, (a i : ℤ) ^ m ≤ (n : ℤ) ^ m := by
      intro i
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) m
    dsimp [Y]; linarith [hm_le 0, hm_le 1, hm_le 2, hm_le 3]
  exact hmeta n hn S hS Y hY_pos hY_le

/-- **226th Unconditional Fiber Reduction on $S_4(n)$ (Anchor-Biquadrate-Pair-Sum Times $s_m$ Collapse)**:
For any exponent $m \ge 1$ and any $\varepsilon > 0$, there exists $C > 0$ such that for any subset
$S \subseteq S_4(n)$ of positive fourth-power representations of $n \ge 1$, the polynomial
$$f(a) = \big(n a_0^8 + \mathcal{E}_3(a)\big)(a_0^m + a_1^m + a_2^m + a_3^m)$$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_first_eighth_plus_E3_mul_power_sum_image
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        ((n : ℤ) * (a 0 : ℤ) ^ 8 +
         ((a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 1 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 0 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4 +
          (a 1 : ℤ) ^ 4 * (a 2 : ℤ) ^ 4 * (a 3 : ℤ) ^ 4)) *
        ((a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m)
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  obtain ⟨C, hC, hmeta⟩ :=
    card_four_fourth_powers_le_mul_zero_biquadrate_pair_sum_prod_mul_image
      4 m (by decide) hm ε hε
  refine ⟨C, hC, fun n hn S hS ↦ ?_⟩
  intro f
  let X : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    (a 0 : ℤ) ^ m + (a 1 : ℤ) ^ m + (a 2 : ℤ) ^ m + (a 3 : ℤ) ^ m
  have hX_pos : ∀ a ∈ S, 1 ≤ X a := by
    intro a ha
    have h0m : 1 ≤ (a 0 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m (a 0 : ℕ) ((hS a ha).1 0)
    have h_nn : ∀ i : Fin 4, 0 ≤ (a i : ℤ) ^ m := fun i ↦ by positivity
    dsimp [X]; linarith [h_nn 1, h_nn 2, h_nn 3]
  have hX_le : ∀ a ∈ S, X a ≤ ((4 * n ^ m : ℕ) : ℤ) := by
    intro a _ha
    have hm_le : ∀ i : Fin 4, (a i : ℤ) ^ m ≤ (n : ℤ) ^ m := by
      intro i
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_of_lt_succ (a i).isLt) m
    dsimp [X]; linarith [hm_le 0, hm_le 1, hm_le 2, hm_le 3]
  let g : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
    ((a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4) *
    ((a 0 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4) * X a
  have hbound : (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image g).card : ℝ) :=
    hmeta n hn S hS X hX_pos hX_le
  have h_img : S.image g = S.image f := by
    apply Finset.image_congr
    intro a ha
    have hs := (hS a (Finset.mem_coe.mp ha)).2
    rw [Fin.sum_univ_four] at hs
    have hs_z : (n : ℤ) = (a 0 : ℤ) ^ 4 + (a 1 : ℤ) ^ 4 + (a 2 : ℤ) ^ 4 + (a 3 : ℤ) ^ 4 := by
      exact_mod_cast hs.symm
    dsimp [g, f, X]; rw [hs_z]; ring
  rwa [h_img] at hbound

/-- **Meta-Theorem P (Universal Multiplicative Ideal Closure of Collapsing Invariants on $S_4(n)$)**:
Whenever a family of integer invariants $B_n : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfies $1 \le B_n(a) \le A_B n^{d_B}$ on $S_4(n)$ and has $O_\delta(n^\delta)$ fibers on all
subsets of $S_4(n)$, then for any constants $A_X, d_X \ge 1$ and any $\varepsilon > 0$, there
exists $C > 0$ such that for all $n \ge 1$, any subset $S \subseteq S_4(n)$, and any integer map
$X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying $1 \le X(a) \le A_X n^{d_X}$
on $S$, the product map $f(a) = B_n(a) X(a)$ satisfies
$|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_prod_of_collapse
    (B : (n : ℕ) → (Fin 4 → Fin (n + 1)) → ℤ)
    (A_B d_B A_X d_X : ℕ) (hAB : 1 ≤ A_B) (hdB : 1 ≤ d_B) (hAX : 1 ≤ A_X) (_hdX : 1 ≤ d_X)
    (hB_collapse : ∀ δ : ℝ, 0 < δ → ∃ C_B > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      (S.card : ℝ) ≤ C_B * (n : ℝ) ^ δ * ((S.image (B n)).card : ℝ))
    (hB_pos : ∀ (n : ℕ) (_hn : 1 ≤ n) (a : Fin 4 → Fin (n + 1)),
      ((∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) → 1 ≤ B n a)
    (hB_le : ∀ (n : ℕ) (_hn : 1 ≤ n) (a : Fin 4 → Fin (n + 1)),
      ((∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n) → B n a ≤ ((A_B * n ^ d_B : ℕ) : ℤ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_pos : ∀ a ∈ S, 1 ≤ X a)
      (_hX_le : ∀ a ∈ S, X a ≤ ((A_X * n ^ d_X : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ B n a * X a
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d_B : ℝ) + (d_X : ℝ) := by
    have : (1 : ℝ) ≤ (d_B : ℝ) := by exact_mod_cast hdB
    positivity
  obtain ⟨C_B, hCB, hB_sub_all⟩ := hB_collapse (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_prod_image_of_subset_bound ((ε / 2) / ((d_B : ℝ) + (d_X : ℝ))) (by positivity)
  let A_tot : ℕ := A_B * A_X
  have hAtot : 1 ≤ A_tot := Nat.mul_pos (Nat.succ_le_iff.mp hAB) (Nat.succ_le_iff.mp hAX)
  have hAtot_pos : (0 : ℝ) < (A_tot : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hAtot)
  let C : ℝ := C_B * K * (A_tot : ℝ) ^ ((ε / 2) / ((d_B : ℝ) + (d_X : ℝ)))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_pos hX_le ↦ ?_⟩
  intro f
  have hB_sub : ∀ F ⊆ S,
      (F.card : ℝ) ≤ (C_B * (n : ℝ) ^ (ε / 2)) * ((F.image (B n)).card : ℝ) :=
    fun F hFS ↦ hB_sub_all n hn F (fun a ha ↦ hS a (hFS ha))
  have hpos : ∀ a ∈ S, 1 ≤ X a ∧ 1 ≤ B n a :=
    fun a ha ↦ ⟨hX_pos a ha, hB_pos n hn a (hS a ha)⟩
  have hle : ∀ a ∈ S, X a * B n a ≤ ((A_tot * n ^ (d_B + d_X) : ℕ) : ℤ) := by
    intro a ha
    have h1 := hX_pos a ha
    have h2 := hX_le a ha
    have h3 := hB_pos n hn a (hS a ha)
    have h4 := hB_le n hn a (hS a ha)
    have h5 : (0 : ℤ) ≤ ((A_B * n ^ d_B : ℕ) : ℤ) := by positivity
    calc X a * B n a
        ≤ ((A_X * n ^ d_X : ℕ) : ℤ) * ((A_B * n ^ d_B : ℕ) : ℤ) :=
          mul_le_mul h2 h4 (by linarith) (by linarith [h1, h2])
      _ = ((A_tot * n ^ (d_B + d_X) : ℕ) : ℤ) := by dsimp [A_tot]; ring
  have hM_pos : 1 ≤ A_tot * n ^ (d_B + d_X) :=
    Nat.mul_pos (Nat.succ_le_iff.mp hAtot) (Nat.pow_pos (Nat.succ_le_iff.mp hn))
  have hbound := hmeta (A_tot * n ^ (d_B + d_X)) hM_pos S X (B n)
    (C_B * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hpos hle
  have hf_eq : (fun a ↦ X a * B n a) = f := by
    funext a; dsimp [f]; ring
  rw [hf_eq] at hbound
  have hM_rpow : ((A_tot * n ^ (d_B + d_X) : ℕ) : ℝ) ^ ((ε / 2) / ((d_B : ℝ) + (d_X : ℝ))) =
      (A_tot : ℝ) ^ ((ε / 2) / ((d_B : ℝ) + (d_X : ℝ))) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) (d_B + d_X), ← Real.rpow_mul (by positivity), Nat.cast_add,
      mul_div_cancel₀ (ε / 2) (ne_of_gt hd_pos)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
      ≤ C_B * (n : ℝ) ^ (ε / 2) * K *
          ((A_tot * n ^ (d_B + d_X) : ℕ) : ℝ) ^ ((ε / 2) / ((d_B : ℝ) + (d_X : ℝ))) *
          ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **Meta-Theorem Q (Universal Binary-Quadratic Norm Closure of Collapsing Invariants on $S_4(n)$)**:
Whenever a family of integer invariants $B_n : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
has $O_\delta(n^\delta)$ fibers on all subsets of $S_4(n)$, then for any $d \in \{1, 2, 3\}$, any
constants $A, m \ge 1$, and any $\varepsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$,
any subset $S \subseteq S_4(n)$, and any integer map
$X : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$ satisfying
$X(a)^2 + d B_n(a)^2 \le A n^m$ on $S$, the binary-quadratic norm map
$f(a) = X(a)^2 + d B_n(a)^2$ satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_sq_add_norm_of_collapse
    (B : (n : ℕ) → (Fin 4 → Fin (n + 1)) → ℤ)
    (d A m : ℕ) (hd : d = 1 ∨ d = 2 ∨ d = 3) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hB_collapse : ∀ δ : ℝ, 0 < δ → ∃ C_B > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      (S.card : ℝ) ≤ C_B * (n : ℝ) ^ δ * ((S.image (B n)).card : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (X : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hX_le : ∀ a ∈ S, X a ^ 2 + (d : ℤ) * B n a ^ 2 ≤ ((A * n ^ m : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦ X a ^ 2 + (d : ℤ) * B n a ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  obtain ⟨C_B, hCB, hB_sub_all⟩ := hB_collapse (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_sq_add_norm_image_of_subset_bound ((ε / 2) / (m : ℝ)) (by positivity)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hA)
  let C : ℝ := C_B * K * (A : ℝ) ^ ((ε / 2) / (m : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS X hX_le ↦ ?_⟩
  intro f
  have hB_sub : ∀ F ⊆ S,
      (F.card : ℝ) ≤ (C_B * (n : ℝ) ^ (ε / 2)) * ((F.image (B n)).card : ℝ) :=
    fun F hFS ↦ hB_sub_all n hn F (fun a ha ↦ hS a (hFS ha))
  have hM_pos : 1 ≤ A * n ^ m :=
    Nat.mul_pos (Nat.succ_le_iff.mp hA) (Nat.pow_pos (Nat.succ_le_iff.mp hn))
  have hbound := hmeta d (A * n ^ m) hd hM_pos S X (B n)
    (C_B * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hX_le
  have hM_rpow : ((A * n ^ m : ℕ) : ℝ) ^ ((ε / 2) / (m : ℝ)) =
      (A : ℝ) ^ ((ε / 2) / (m : ℝ)) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ (ε / 2) (ne_of_gt hm_pos)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
      ≤ C_B * (n : ℝ) ^ (ε / 2) * K *
          ((A * n ^ m : ℕ) : ℝ) ^ ((ε / 2) / (m : ℝ)) *
          ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

/-- **Meta-Theorem R (Universal Three-Square-Difference Closure of Collapsing Invariants on $S_4(n)$)**:
Whenever a family of integer invariants $B_n : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
has $O_\delta(n^\delta)$ fibers on all subsets of $S_4(n)$, then for any constants $A, m \ge 1$
and any $\varepsilon > 0$, there exists $C > 0$ such that for all $n \ge 1$, any subset
$S \subseteq S_4(n)$, and any two integer maps $A_1, A_2 : (\text{Fin } 4 \to \text{Fin } (n + 1)) \to \mathbb{Z}$
satisfying
$1 \le (B_n(a)^2 - A_1(a)^2)^2 + (A_1(a)^2 - A_2(a)^2)^2 + (A_2(a)^2 - B_n(a)^2)^2 \le A n^m$ on $S$,
the three-square-difference form
$f(a) = (B_n(a)^2 - A_1(a)^2)^2 + (A_1(a)^2 - A_2(a)^2)^2 + (A_2(a)^2 - B_n(a)^2)^2$
satisfies $|S| \le C n^\varepsilon |S.\text{image } f|$. -/
theorem card_four_fourth_powers_le_mul_three_sq_diff_of_collapse
    (B : (n : ℕ) → (Fin 4 → Fin (n + 1)) → ℤ)
    (A m : ℕ) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hB_collapse : ∀ δ : ℝ, 0 < δ → ∃ C_B > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n),
      (S.card : ℝ) ≤ C_B * (n : ℝ) ^ δ * ((S.image (B n)).card : ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (_hn : 1 ≤ n)
      (S : Finset (Fin 4 → Fin (n + 1)))
      (_hS : ∀ a ∈ S, (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)
      (A₁ A₂ : (Fin 4 → Fin (n + 1)) → ℤ)
      (_hpos : ∀ a ∈ S,
        1 ≤ (B n a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B n a ^ 2) ^ 2)
      (_hle : ∀ a ∈ S,
        (B n a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B n a ^ 2) ^ 2 ≤
          ((A * n ^ m : ℕ) : ℤ)),
      let f : (Fin 4 → Fin (n + 1)) → ℤ := fun a ↦
        (B n a ^ 2 - A₁ a ^ 2) ^ 2 + (A₁ a ^ 2 - A₂ a ^ 2) ^ 2 + (A₂ a ^ 2 - B n a ^ 2) ^ 2
      (S.card : ℝ) ≤ C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hm)
  obtain ⟨C_B, hCB, hB_sub_all⟩ := hB_collapse (ε / 2) (by positivity)
  obtain ⟨K, hK, hmeta⟩ :=
    card_le_mul_three_sq_diff_image_of_subset_bound ((ε / 2) / (m : ℝ)) (by positivity)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hA)
  let C : ℝ := C_B * K * (A : ℝ) ^ ((ε / 2) / (m : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn S hS A₁ A₂ hpos hle ↦ ?_⟩
  intro f
  have hB_sub : ∀ F ⊆ S,
      (F.card : ℝ) ≤ (C_B * (n : ℝ) ^ (ε / 2)) * ((F.image (B n)).card : ℝ) :=
    fun F hFS ↦ hB_sub_all n hn F (fun a ha ↦ hS a (hFS ha))
  have hM_pos : 1 ≤ A * n ^ m :=
    Nat.mul_pos (Nat.succ_le_iff.mp hA) (Nat.pow_pos (Nat.succ_le_iff.mp hn))
  have hbound := hmeta (A * n ^ m) hM_pos S (B n) A₁ A₂
    (C_B * (n : ℝ) ^ (ε / 2)) (by positivity) hB_sub hpos hle
  have hM_rpow : ((A * n ^ m : ℕ) : ℝ) ^ ((ε / 2) / (m : ℝ)) =
      (A : ℝ) ^ ((ε / 2) / (m : ℝ)) * (n : ℝ) ^ (ε / 2) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast (n : ℝ) m, ← Real.rpow_mul (by positivity),
      mul_div_cancel₀ (ε / 2) (ne_of_gt hm_pos)]
  have hn_rpow : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by positivity), add_halves]
  calc (S.card : ℝ)
      ≤ C_B * (n : ℝ) ^ (ε / 2) * K *
          ((A * n ^ m : ℕ) : ℝ) ^ ((ε / 2) / (m : ℝ)) *
          ((S.image f).card : ℝ) := hbound
    _ = C * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) * ((S.image f).card : ℝ) := by
        rw [hM_rpow]; dsimp [C]; ring
    _ = C * (n : ℝ) ^ ε * ((S.image f).card : ℝ) := by rw [hn_rpow]

end Erdos322
