import FormalConjecturesUtil

/-!
# Shifted Dyadic Cubes and the Global Dubins Upcrossing Automaton on `ℤ_{2^M}`

This module develops purely finite-combinatorial dyadic cube decompositions on `ℤ_{2^M}`
(represented as `Finset.range (2 ^ M)`), the global Dubins `(1/16, α)` upcrossing automaton
with its `16 |S|` contraction bound and local reset alignment theorem, and the discrete
good-shift set `BGood` with its `2^(M-1) - 96 |S|` cardinality bound.
-/

namespace Erdos120Disproof

/- ## 1. Shifted Dyadic Cubes on `ℤ_{2^M}` -/

/-- Shifted dyadic cube at level `m` and index `u` with shift `γ` inside `ℤ_{2^M}`. -/
def dyadicCube (M m γ u : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (M - m))).image (fun i ↦ (γ + u * 2 ^ (M - m) + i) % (2 ^ M))

theorem mem_dyadicCube_lt {M m γ u x : ℕ} (hx : x ∈ dyadicCube M m γ u) : x < 2 ^ M := by
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  exact Nat.mod_lt _ (by positivity)

theorem dyadicCube_subset_range (M m γ u : ℕ) : dyadicCube M m γ u ⊆ Finset.range (2 ^ M) := by
  intro x hx
  exact Finset.mem_range.mpr (mem_dyadicCube_lt hx)

private theorem add_mod_eq_ite {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (x + y) % N = if x + y < N then x + y else x + y - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem add_mod_inj_on_lt {N a i₁ i₂ : ℕ} (hi₁ : i₁ < N) (hi₂ : i₂ < N)
    (heq : (a + i₁) % N = (a + i₂) % N) : i₁ = i₂ := by
  have hN : 0 < N := by omega
  have ha : a % N < N := Nat.mod_lt a hN
  have h1 : (a % N + i₁) % N = (a % N + i₂) % N := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt hi₁] at heq
    rwa [Nat.add_mod (a), Nat.mod_eq_of_lt hi₂] at heq
  rw [add_mod_eq_ite ha hi₁, add_mod_eq_ite ha hi₂] at h1
  split_ifs at h1 <;> omega

theorem card_dyadicCube {M m : ℕ} (hm : m ≤ M) (γ u : ℕ) :
    (dyadicCube M m γ u).card = 2 ^ (M - m) := by
  unfold dyadicCube
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i₁ hi₁ i₂ hi₂ heq
  have hle : 2 ^ (M - m) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
  exact add_mod_inj_on_lt
    (lt_of_lt_of_le (Finset.mem_range.mp hi₁) hle)
    (lt_of_lt_of_le (Finset.mem_range.mp hi₂) hle) heq

theorem dyadicCube_mod {M m : ℕ} (hm : m ≤ M) (γ u : ℕ) :
    dyadicCube M m γ (u % 2 ^ m) = dyadicCube M m γ u := by
  unfold dyadicCube
  congr 1
  ext i
  have hpow : 2 ^ m * 2 ^ (M - m) = 2 ^ M := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hu : u = 2 ^ m * (u / 2 ^ m) + u % 2 ^ m := (Nat.div_add_mod u (2 ^ m)).symm
  conv_rhs => rw [hu]
  have hmul : (2 ^ m * (u / 2 ^ m) + u % 2 ^ m) * 2 ^ (M - m) =
      (u / 2 ^ m) * 2 ^ M + (u % 2 ^ m) * 2 ^ (M - m) := by
    calc (2 ^ m * (u / 2 ^ m) + u % 2 ^ m) * 2 ^ (M - m)
        = (u / 2 ^ m) * (2 ^ m * 2 ^ (M - m)) + (u % 2 ^ m) * 2 ^ (M - m) := by ring
      _ = (u / 2 ^ m) * 2 ^ M + (u % 2 ^ m) * 2 ^ (M - m) := by rw [hpow]
  rw [hmul]
  have hrearr : γ + ((u / 2 ^ m) * 2 ^ M + (u % 2 ^ m) * 2 ^ (M - m)) + i =
      (γ + (u % 2 ^ m) * 2 ^ (M - m) + i) + 2 ^ M * (u / 2 ^ m) := by ring
  rw [hrearr, Nat.add_mul_mod_self_left]

theorem dyadicCube_zero_eq_Ico {M m : ℕ} (hm : m ≤ M) {u : ℕ} (hu : u < 2 ^ m) :
    dyadicCube M m 0 u = Finset.Ico (u * 2 ^ (M - m)) ((u + 1) * 2 ^ (M - m)) := by
  have hpow : 2 ^ m * 2 ^ (M - m) = 2 ^ M := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hub : (u + 1) * 2 ^ (M - m) ≤ 2 ^ M := by
    rw [← hpow]
    exact Nat.mul_le_mul_right _ (by omega)
  ext x
  simp only [dyadicCube, zero_add, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hlt : u * 2 ^ (M - m) + i < 2 ^ M := by
      have : u * 2 ^ (M - m) + i < (u + 1) * 2 ^ (M - m) := by
        calc u * 2 ^ (M - m) + i < u * 2 ^ (M - m) + 2 ^ (M - m) := by omega
          _ = (u + 1) * 2 ^ (M - m) := by ring
      omega
    rw [Nat.mod_eq_of_lt hlt]
    refine ⟨by omega, ?_⟩
    calc u * 2 ^ (M - m) + i < u * 2 ^ (M - m) + 2 ^ (M - m) := by omega
      _ = (u + 1) * 2 ^ (M - m) := by ring
  · rintro ⟨hx1, hx2⟩
    refine ⟨x - u * 2 ^ (M - m), ?_, ?_⟩
    · have : (u + 1) * 2 ^ (M - m) = u * 2 ^ (M - m) + 2 ^ (M - m) := by ring
      omega
    · rw [Nat.add_sub_of_le hx1]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hx2 hub)

theorem dyadicCube_eq_union_children {M m : ℕ} (hm : m < M) (γ u : ℕ) :
    dyadicCube M m γ u =
      dyadicCube M (m + 1) γ (2 * u) ∪ dyadicCube M (m + 1) γ (2 * u + 1) := by
  have hsub : M - m = (M - (m + 1)) + 1 := by omega
  ext x
  simp only [dyadicCube, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [hsub, pow_succ] at hi ⊢
    by_cases hlt : i < 2 ^ (M - (m + 1))
    · left
      refine ⟨i, hlt, ?_⟩
      congr 1
      ring
    · right
      refine ⟨i - 2 ^ (M - (m + 1)), by omega, ?_⟩
      congr 1
      have : i = 2 ^ (M - (m + 1)) + (i - 2 ^ (M - (m + 1))) := by omega
      conv_rhs => rw [this]
      ring
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · refine ⟨i, ?_, ?_⟩
      · rw [hsub, pow_succ]
        omega
      · rw [hsub, pow_succ]
        congr 1
        ring
    · refine ⟨2 ^ (M - (m + 1)) + i, ?_, ?_⟩
      · rw [hsub, pow_succ]
        omega
      · rw [hsub, pow_succ]
        congr 1
        ring

theorem disjoint_dyadicCube_children {M m : ℕ} (hm : m < M) (γ u : ℕ) :
    Disjoint (dyadicCube M (m + 1) γ (2 * u)) (dyadicCube M (m + 1) γ (2 * u + 1)) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  have hunion := dyadicCube_eq_union_children hm γ u
  have hcard_p := card_dyadicCube (Nat.le_of_lt hm) γ u
  have hcard_0 := card_dyadicCube (by omega : m + 1 ≤ M) γ (2 * u)
  have hcard_1 := card_dyadicCube (by omega : m + 1 ≤ M) γ (2 * u + 1)
  have hsum := Finset.card_union_add_card_inter
    (dyadicCube M (m + 1) γ (2 * u)) (dyadicCube M (m + 1) γ (2 * u + 1))
  rw [← hunion, hcard_p, hcard_0, hcard_1] at hsum
  have hpow : 2 ^ (M - m) = 2 ^ (M - (m + 1)) + 2 ^ (M - (m + 1)) := by
    have : M - m = (M - (m + 1)) + 1 := by omega
    rw [this, pow_succ]
    omega
  omega

theorem disjoint_dyadicCube {M m : ℕ} (hm : m ≤ M) (γ : ℕ) {u₁ u₂ : ℕ}
    (hu₁ : u₁ < 2 ^ m) (hu₂ : u₂ < 2 ^ m) (hne : u₁ ≠ u₂) :
    Disjoint (dyadicCube M m γ u₁) (dyadicCube M m γ u₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨i₁, hi₁, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨i₂, hi₂, heq⟩
  rw [Finset.mem_range] at hi₁ hi₂
  have hpow : 2 ^ m * 2 ^ (M - m) = 2 ^ M := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hk₁ : u₁ * 2 ^ (M - m) + i₁ < 2 ^ M := by
    calc u₁ * 2 ^ (M - m) + i₁ < (u₁ + 1) * 2 ^ (M - m) := by
          calc u₁ * 2 ^ (M - m) + i₁ < u₁ * 2 ^ (M - m) + 2 ^ (M - m) := by omega
            _ = (u₁ + 1) * 2 ^ (M - m) := by ring
      _ ≤ 2 ^ m * 2 ^ (M - m) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ M := hpow
  have hk₂ : u₂ * 2 ^ (M - m) + i₂ < 2 ^ M := by
    calc u₂ * 2 ^ (M - m) + i₂ < (u₂ + 1) * 2 ^ (M - m) := by
          calc u₂ * 2 ^ (M - m) + i₂ < u₂ * 2 ^ (M - m) + 2 ^ (M - m) := by omega
            _ = (u₂ + 1) * 2 ^ (M - m) := by ring
      _ ≤ 2 ^ m * 2 ^ (M - m) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ M := hpow
  have heq' : (γ + (u₂ * 2 ^ (M - m) + i₂)) % 2 ^ M =
      (γ + (u₁ * 2 ^ (M - m) + i₁)) % 2 ^ M := by
    simpa [Nat.add_assoc] using heq
  have hkeq := add_mod_inj_on_lt hk₂ hk₁ heq'
  have hpos : 0 < 2 ^ (M - m) := by positivity
  have hdiv₁ : (u₁ * 2 ^ (M - m) + i₁) / 2 ^ (M - m) = u₁ := by
    rw [Nat.mul_comm u₁, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi₁, add_zero]
  have hdiv₂ : (u₂ * 2 ^ (M - m) + i₂) / 2 ^ (M - m) = u₂ := by
    rw [Nat.mul_comm u₂, Nat.mul_add_div hpos, Nat.div_eq_of_lt hi₂, add_zero]
  exact hne (by rw [← hdiv₁, ← hdiv₂, hkeq])

theorem pairwiseDisjoint_dyadicCube {M m : ℕ} (hm : m ≤ M) (γ : ℕ) :
    (Finset.range (2 ^ m) : Set ℕ).PairwiseDisjoint (dyadicCube M m γ) := by
  intro u₁ hu₁ u₂ hu₂ hne
  exact disjoint_dyadicCube hm γ (Finset.mem_range.mp hu₁) (Finset.mem_range.mp hu₂) hne

theorem biUnion_dyadicCube {M m : ℕ} (hm : m ≤ M) (γ : ℕ) :
    (Finset.range (2 ^ m)).biUnion (dyadicCube M m γ) = Finset.range (2 ^ M) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨u, _, hxu⟩
    exact dyadicCube_subset_range M m γ u hxu
  · rw [Finset.card_biUnion (pairwiseDisjoint_dyadicCube hm γ), Finset.card_range]
    simp_rw [card_dyadicCube hm γ]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add, Nat.add_sub_of_le hm]

private theorem dyadicCube_eq_biUnion_add (M γ : ℕ) :
    ∀ (k m₁ u : ℕ), m₁ + k ≤ M →
      dyadicCube M m₁ γ u =
        (Finset.Ico (u * 2 ^ k) ((u + 1) * 2 ^ k)).biUnion (dyadicCube M (m₁ + k) γ) := by
  intro k
  induction k with
  | zero =>
    intro m₁ u _
    simp
  | succ k ih =>
    intro m₁ u hmk
    have hm₁lt : m₁ < M := by omega
    rw [dyadicCube_eq_union_children hm₁lt γ u,
      ih (m₁ + 1) (2 * u) (by omega),
      ih (m₁ + 1) (2 * u + 1) (by omega),
      ← Finset.union_biUnion]
    have hunion :
        Finset.Ico (2 * u * 2 ^ k) ((2 * u + 1) * 2 ^ k) ∪
          Finset.Ico ((2 * u + 1) * 2 ^ k) ((2 * u + 1 + 1) * 2 ^ k) =
        Finset.Ico (u * 2 ^ (k + 1)) ((u + 1) * 2 ^ (k + 1)) := by
      have h1 : 2 * u * 2 ^ k = u * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have h2 : (2 * u + 1 + 1) * 2 ^ k = (u + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring
      have hle1 : 2 * u * 2 ^ k ≤ (2 * u + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
      have hle2 : (2 * u + 1) * 2 ^ k ≤ (2 * u + 1 + 1) * 2 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Finset.Ico_union_Ico_eq_Ico hle1 hle2, h1, h2]
    have hassoc : m₁ + (k + 1) = m₁ + 1 + k := by omega
    rw [hassoc, hunion]

theorem dyadicCube_eq_biUnion_subcubes {M m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ M)
    (γ u : ℕ) :
    dyadicCube M m₁ γ u =
      (Finset.Ico (u * 2 ^ (m₂ - m₁)) ((u + 1) * 2 ^ (m₂ - m₁))).biUnion
        (dyadicCube M m₂ γ) := by
  have h := dyadicCube_eq_biUnion_add M γ (m₂ - m₁) m₁ u (by omega)
  rwa [Nat.add_sub_of_le hm₁₂] at h

theorem dyadicCube_subset_ancestor {M m₁ m₂ : ℕ} (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ M)
    (γ u : ℕ) :
    dyadicCube M m₂ γ u ⊆ dyadicCube M m₁ γ (u / 2 ^ (m₂ - m₁)) := by
  rw [dyadicCube_eq_biUnion_subcubes hm₁₂ hm₂ γ (u / 2 ^ (m₂ - m₁))]
  intro x hx
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_Ico.mpr ?_, hx⟩
  have hpos : 0 < 2 ^ (m₂ - m₁) := by positivity
  have hmod := Nat.div_add_mod u (2 ^ (m₂ - m₁))
  have hlt := Nat.mod_lt u hpos
  constructor
  · calc (u / 2 ^ (m₂ - m₁)) * 2 ^ (m₂ - m₁)
        = 2 ^ (m₂ - m₁) * (u / 2 ^ (m₂ - m₁)) := by ring
      _ ≤ 2 ^ (m₂ - m₁) * (u / 2 ^ (m₂ - m₁)) + u % 2 ^ (m₂ - m₁) := Nat.le_add_right _ _
      _ = u := hmod
  · calc u = 2 ^ (m₂ - m₁) * (u / 2 ^ (m₂ - m₁)) + u % 2 ^ (m₂ - m₁) := hmod.symm
      _ < 2 ^ (m₂ - m₁) * (u / 2 ^ (m₂ - m₁)) + 2 ^ (m₂ - m₁) := by omega
      _ = (u / 2 ^ (m₂ - m₁) + 1) * 2 ^ (m₂ - m₁) := by ring

/-- Rational density of `S : Finset ℕ` on `dyadicCube M m γ u`. -/
def cubeDens (M : ℕ) (S : Finset ℕ) (m γ u : ℕ) : ℚ :=
  ((S ∩ dyadicCube M m γ u).card : ℚ) / (2 ^ (M - m) : ℚ)

theorem cubeDens_eq_avg_children {M : ℕ} (S : Finset ℕ) {m : ℕ} (hm : m < M) (γ u : ℕ) :
    cubeDens M S m γ u =
      (cubeDens M S (m + 1) γ (2 * u) + cubeDens M S (m + 1) γ (2 * u + 1)) / 2 := by
  unfold cubeDens
  have hunion := dyadicCube_eq_union_children hm γ u
  have hdisj := disjoint_dyadicCube_children hm γ u
  have hinter : S ∩ dyadicCube M m γ u =
      (S ∩ dyadicCube M (m + 1) γ (2 * u)) ∪ (S ∩ dyadicCube M (m + 1) γ (2 * u + 1)) := by
    rw [hunion, Finset.inter_union_distrib_left]
  have hdisj' : Disjoint (S ∩ dyadicCube M (m + 1) γ (2 * u))
      (S ∩ dyadicCube M (m + 1) γ (2 * u + 1)) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  have hcard : ((S ∩ dyadicCube M m γ u).card : ℚ) =
      ((S ∩ dyadicCube M (m + 1) γ (2 * u)).card : ℚ) +
        ((S ∩ dyadicCube M (m + 1) γ (2 * u + 1)).card : ℚ) := by
    rw [hinter, Finset.card_union_of_disjoint hdisj']
    push_cast
    rfl
  have hpow : (2 ^ (M - m) : ℚ) = 2 * (2 ^ (M - (m + 1)) : ℚ) := by
    have : M - m = (M - (m + 1)) + 1 := by omega
    rw [this, pow_succ]
    ring
  have hne : (2 ^ (M - (m + 1)) : ℚ) ≠ 0 := by positivity
  rw [hcard, hpow]
  field_simp

/- ## 2. Global Dubins `(1/16, α)` Upcrossing Automaton -/

/-- State of the global Dubins `(1/16, α)` upcrossing automaton (`true` = HIGH, `false` = LOW). -/
def dubinsHigh (M : ℕ) (S : Finset ℕ) (α : ℚ) (γ : ℕ) : ℕ → ℕ → Bool
  | 0, u => decide (cubeDens M S 0 γ u > α)
  | m + 1, u =>
    if dubinsHigh M S α γ m (u / 2) then
      !decide (cubeDens M S (m + 1) γ u ≤ 1 / 16)
    else
      decide (cubeDens M S (m + 1) γ u > α)

/-- Indicator (`Bool`) that `(m, u)` is a Dubins upcrossing cube in shift `γ`. -/
def dubinsUpcross (M : ℕ) (S : Finset ℕ) (α : ℚ) (γ : ℕ) : ℕ → ℕ → Bool
  | 0, u => decide (cubeDens M S 0 γ u > α)
  | m + 1, u =>
    (!dubinsHigh M S α γ m (u / 2)) && decide (cubeDens M S (m + 1) γ u > α)

/-- Local reset property: whenever `cubeDens M S m₀ γ u₀ ≤ 1 / 16` and `1 / 8 ≤ α`,
the Dubins automaton at `(m₀, u₀)` is in the LOW (`false`) state. -/
theorem dubinsHigh_eq_false_of_cubeDens_le {M : ℕ} {S : Finset ℕ} {α : ℚ} {γ m₀ u₀ : ℕ}
    (hα : 1 / 8 ≤ α) (hdens : cubeDens M S m₀ γ u₀ ≤ 1 / 16) :
    dubinsHigh M S α γ m₀ u₀ = false := by
  cases m₀ with
  | zero =>
    unfold dubinsHigh
    rw [decide_eq_false_iff_not, not_lt]
    linarith
  | succ m =>
    unfold dubinsHigh
    split_ifs
    · rw [decide_eq_true hdens]
      rfl
    · rw [decide_eq_false_iff_not, not_lt]
      linarith

/-- **Theorem 1A (Local Reset Alignment):** If `cubeDens M S m₀ γ u₀ ≤ 1 / 16` (with `1 / 8 ≤ α`),
then for any subcube `u` at level `m₀ + σ` (`1 ≤ σ`, `u / 2 ^ σ = u₀`) whose strict intermediate
ancestors after `m₀` all have density `≤ α` while `(m₀ + σ, u)` itself has density `> α`,
`(m₀ + σ, u)` is guaranteed to be a Dubins upcrossing (`dubinsUpcross = true`). -/
theorem dubins_local_reset_alignment {M : ℕ} {S : Finset ℕ} {α : ℚ} {γ m₀ u₀ σ u : ℕ}
    (hα : 1 / 8 ≤ α) (hdens₀ : cubeDens M S m₀ γ u₀ ≤ 1 / 16)
    (hσ : 1 ≤ σ) (hu : u / 2 ^ σ = u₀)
    (hinter : ∀ τ : ℕ, 1 ≤ τ → τ < σ → cubeDens M S (m₀ + τ) γ (u / 2 ^ (σ - τ)) ≤ α)
    (hup : cubeDens M S (m₀ + σ) γ u > α) :
    dubinsUpcross M S α γ (m₀ + σ) u = true := by
  have hlow : ∀ τ : ℕ, τ < σ → dubinsHigh M S α γ (m₀ + τ) (u / 2 ^ (σ - τ)) = false := by
    intro τ
    induction τ with
    | zero =>
      intro _
      simp only [Nat.add_zero, Nat.sub_zero, hu]
      exact dubinsHigh_eq_false_of_cubeDens_le hα hdens₀
    | succ τ ih =>
      intro hτlt
      have hprev := ih (by omega)
      have hdiv : (u / 2 ^ (σ - (τ + 1))) / 2 = u / 2 ^ (σ - τ) := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
        congr 2
        omega
      have hm : m₀ + (τ + 1) = (m₀ + τ) + 1 := by omega
      rw [hm, dubinsHigh, hdiv, hprev]
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      rw [← hm]
      exact hinter (τ + 1) (by omega) hτlt
  have hlast := hlow (σ - 1) (by omega)
  have hsub1 : σ - (σ - 1) = 1 := by omega
  rw [hsub1, pow_one] at hlast
  have hmσ : m₀ + σ = (m₀ + (σ - 1)) + 1 := by omega
  rw [hmσ, dubinsUpcross, hlast]
  rw [← hmσ, decide_eq_true hup]
  rfl

/-- Recursive subtree sum of upcrossing cube lengths for bottom-up Lyapunov analysis. -/
private def dubinsSubtreeSum (M : ℕ) (S : Finset ℕ) (α : ℚ) (γ : ℕ) :
    ℕ → Bool → ℕ → ℕ → ℚ
  | 0, prev, m, u =>
    if (!prev) && decide (cubeDens M S m γ u > α) then (2 ^ (M - m) : ℚ) else 0
  | d + 1, prev, m, u =>
    let curUp := if (!prev) && decide (cubeDens M S m γ u > α) then (2 ^ (M - m) : ℚ) else 0
    let nextState :=
      if prev then !decide (cubeDens M S m γ u ≤ 1 / 16)
      else decide (cubeDens M S m γ u > α)
    curUp + dubinsSubtreeSum M S α γ d nextState (m + 1) (2 * u) +
      dubinsSubtreeSum M S α γ d nextState (m + 1) (2 * u + 1)

private theorem dubinsSubtreeSum_eq_sum (M : ℕ) (S : Finset ℕ) (α : ℚ) (γ : ℕ) :
    ∀ (d m u : ℕ),
      dubinsSubtreeSum M S α γ d
          (if m = 0 then false else dubinsHigh M S α γ (m - 1) (u / 2)) m u =
        ∑ k ∈ Finset.range (d + 1),
          ∑ _v ∈ (Finset.Ico (u * 2 ^ k) ((u + 1) * 2 ^ k)).filter
              (fun v ↦ dubinsUpcross M S α γ (m + k) v),
            (2 ^ (M - (m + k)) : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro m u
    unfold dubinsSubtreeSum
    rw [Finset.range_one, Finset.sum_singleton]
    simp only [add_zero, pow_zero, mul_one, Nat.Ico_succ_singleton]
    have hup_eq : ((!if m = 0 then false else dubinsHigh M S α γ (m - 1) (u / 2)) &&
        decide (cubeDens M S m γ u > α)) = dubinsUpcross M S α γ m u := by
      cases m with
      | zero => simp [dubinsUpcross]
      | succ m' => simp [dubinsUpcross]
    rw [hup_eq]
    by_cases h : dubinsUpcross M S α γ m u = true
    · simp [Finset.filter_singleton, h]
    · simp [Finset.filter_singleton, h]
  | succ d ih =>
    intro m u
    rw [Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one, Nat.Ico_succ_singleton]
    have hup_eq : ((!if m = 0 then false else dubinsHigh M S α γ (m - 1) (u / 2)) &&
        decide (cubeDens M S m γ u > α)) = dubinsUpcross M S α γ m u := by
      cases m with
      | zero => simp [dubinsUpcross]
      | succ m' => simp [dubinsUpcross]
    have hnext_eq :
        (if (if m = 0 then false else dubinsHigh M S α γ (m - 1) (u / 2)) = true then
          !decide (cubeDens M S m γ u ≤ 1 / 16)
        else decide (cubeDens M S m γ u > α)) = dubinsHigh M S α γ m u := by
      cases m with
      | zero => simp [dubinsHigh]
      | succ m' => simp [dubinsHigh]
    have hcur :
        (if ((!if m = 0 then false else dubinsHigh M S α γ (m - 1) (u / 2)) &&
            decide (cubeDens M S m γ u > α)) = true then (2 ^ (M - m) : ℚ) else 0) =
          ∑ _v ∈ ({u} : Finset ℕ).filter (fun v ↦ dubinsUpcross M S α γ m v),
            (2 ^ (M - m) : ℚ) := by
      rw [hup_eq]
      by_cases h : dubinsUpcross M S α γ m u = true
      · simp [Finset.filter_singleton, h]
      · simp [Finset.filter_singleton, h]
    have hdiv0 : (2 * u) / 2 = u := by omega
    have hdiv1 : (2 * u + 1) / 2 = u := by omega
    have ih0 := ih (m + 1) (2 * u)
    have ih1 := ih (m + 1) (2 * u + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, hdiv0, hdiv1] at ih0 ih1
    simp only [dubinsSubtreeSum]
    rw [hnext_eq, hcur, ih0, ih1]
    have hsplit : ∀ k : ℕ,
        ∑ _v ∈ (Finset.Ico (2 * u * 2 ^ k) ((2 * u + 1) * 2 ^ k)).filter
            (fun v ↦ dubinsUpcross M S α γ (m + 1 + k) v), (2 ^ (M - (m + 1 + k)) : ℚ) +
          ∑ _v ∈ (Finset.Ico ((2 * u + 1) * 2 ^ k) ((2 * u + 1 + 1) * 2 ^ k)).filter
            (fun v ↦ dubinsUpcross M S α γ (m + 1 + k) v), (2 ^ (M - (m + 1 + k)) : ℚ) =
        ∑ _v ∈ (Finset.Ico (u * 2 ^ (k + 1)) ((u + 1) * 2 ^ (k + 1))).filter
            (fun v ↦ dubinsUpcross M S α γ (m + (k + 1)) v), (2 ^ (M - (m + (k + 1))) : ℚ) := by
      intro k
      have hm_assoc : m + 1 + k = m + (k + 1) := by omega
      rw [hm_assoc, ← Finset.sum_union]
      · congr 1
        rw [← Finset.filter_union]
        congr 1
        have h1 : 2 * u * 2 ^ k = u * 2 ^ (k + 1) := by rw [pow_succ]; ring
        have h2 : (2 * u + 1 + 1) * 2 ^ k = (u + 1) * 2 ^ (k + 1) := by rw [pow_succ]; ring
        have hle1 : 2 * u * 2 ^ k ≤ (2 * u + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        have hle2 : (2 * u + 1) * 2 ^ k ≤ (2 * u + 1 + 1) * 2 ^ k :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Finset.Ico_union_Ico_eq_Ico hle1 hle2, h1, h2]
      · refine Finset.disjoint_filter_filter ?_
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        rw [Finset.mem_Ico] at hv1 hv2
        omega
    rw [add_assoc, ← Finset.sum_add_distrib]
    simp_rw [hsplit]
    ring

private theorem dubinsSubtreeSum_lyapunov (M : ℕ) (S : Finset ℕ) {α : ℚ} (hα : 1 / 8 ≤ α)
    (γ : ℕ) :
    ∀ (d m u : ℕ), m + d = M →
      dubinsSubtreeSum M S α γ d false m u ≤
          16 * ((S ∩ dyadicCube M m γ u).card : ℚ) ∧
        dubinsSubtreeSum M S α γ d true m u ≤
          min (16 * ((S ∩ dyadicCube M m γ u).card : ℚ)) (2 ^ (M - m) : ℚ) := by
  intro d
  induction d with
  | zero =>
    intro m u hmd
    have hmM : m = M := by omega
    subst hmM
    simp only [dubinsSubtreeSum, Nat.sub_self, pow_zero]
    have hnn : (0 : ℚ) ≤ ((S ∩ dyadicCube m m γ u).card : ℚ) := Nat.cast_nonneg _
    constructor
    · by_cases hgt : cubeDens m S m γ u > α
      · rw [decide_eq_true hgt]
        simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
        unfold cubeDens at hgt
        simp only [Nat.sub_self, pow_zero, div_one] at hgt
        linarith
      · rw [decide_eq_false hgt]
        simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        linarith
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, le_min_iff]
      exact ⟨by linarith, by norm_num⟩
  | succ d ih =>
    intro m u hmd
    have hmlt : m < M := by omega
    have hmd' : (m + 1) + d = M := by omega
    obtain ⟨ih0_f, ih0_t⟩ := ih (m + 1) (2 * u) hmd'
    obtain ⟨ih1_f, ih1_t⟩ := ih (m + 1) (2 * u + 1) hmd'
    have hunion := dyadicCube_eq_union_children hmlt γ u
    have hdisj := disjoint_dyadicCube_children hmlt γ u
    have hs_eq : ((S ∩ dyadicCube M m γ u).card : ℚ) =
        ((S ∩ dyadicCube M (m + 1) γ (2 * u)).card : ℚ) +
          ((S ∩ dyadicCube M (m + 1) γ (2 * u + 1)).card : ℚ) := by
      have hinter : S ∩ dyadicCube M m γ u =
          (S ∩ dyadicCube M (m + 1) γ (2 * u)) ∪ (S ∩ dyadicCube M (m + 1) γ (2 * u + 1)) := by
        rw [hunion, Finset.inter_union_distrib_left]
      have hdisj' : Disjoint (S ∩ dyadicCube M (m + 1) γ (2 * u))
          (S ∩ dyadicCube M (m + 1) γ (2 * u + 1)) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hinter, Finset.card_union_of_disjoint hdisj']
      push_cast
      rfl
    have hL_eq : (2 ^ (M - m) : ℚ) =
        (2 ^ (M - (m + 1)) : ℚ) + (2 ^ (M - (m + 1)) : ℚ) := by
      have : M - m = (M - (m + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hL_pos : (0 : ℚ) < (2 ^ (M - m) : ℚ) := by positivity
    constructor
    · unfold dubinsSubtreeSum
      by_cases hgt : cubeDens M S m γ u > α
      · rw [decide_eq_true hgt]
        simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        have hs_gt : (1 / 8) * (2 ^ (M - m) : ℚ) < ((S ∩ dyadicCube M m γ u).card : ℚ) := by
          have : α * (2 ^ (M - m) : ℚ) < ((S ∩ dyadicCube M m γ u).card : ℚ) := by
            unfold cubeDens at hgt
            exact (lt_div_iff₀ hL_pos).mp hgt
          nlinarith
        have h0_L := le_trans ih0_t (min_le_right _ _)
        have h1_L := le_trans ih1_t (min_le_right _ _)
        linarith
      · rw [decide_eq_false hgt]
        simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        linarith
    · unfold dubinsSubtreeSum
      by_cases hle : cubeDens M S m γ u ≤ 1 / 16
      · rw [decide_eq_true hle]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, zero_add,
          le_min_iff]
        have hs_le : 16 * ((S ∩ dyadicCube M m γ u).card : ℚ) ≤ (2 ^ (M - m) : ℚ) := by
          unfold cubeDens at hle
          have := (div_le_iff₀ hL_pos).mp hle
          linarith
        exact ⟨by linarith, by linarith⟩
      · rw [decide_eq_false hle]
        simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.not_false,
          ↓reduceIte, zero_add, le_min_iff]
        have h0_s := le_trans ih0_t (min_le_left _ _)
        have h1_s := le_trans ih1_t (min_le_left _ _)
        have h0_L := le_trans ih0_t (min_le_right _ _)
        have h1_L := le_trans ih1_t (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩

/-- **Theorem 1B (Global `16 |S|` Contraction Bound):** For any `S : Finset ℕ`, shift `γ : ℕ`,
and threshold `α ≥ 1 / 8`, the total length of all Dubins upcrossing cubes across all levels
`0 ≤ m ≤ M` is at most `16 * |S|`. -/
theorem dubins_contraction_bound (M : ℕ) (S : Finset ℕ) {α : ℚ} (hα : 1 / 8 ≤ α) (γ : ℕ) :
    ∑ m ∈ Finset.range (M + 1),
      ∑ _u ∈ (Finset.range (2 ^ m)).filter (fun u ↦ dubinsUpcross M S α γ m u),
        (2 ^ (M - m) : ℚ) ≤ 16 * (S.card : ℚ) := by
  have hsum := dubinsSubtreeSum_eq_sum M S α γ M 0 0
  simp only [↓reduceIte, zero_mul, zero_add, one_mul, Nat.Ico_zero_eq_range] at hsum
  rw [← hsum]
  have hlyap := (dubinsSubtreeSum_lyapunov M S hα γ M 0 0 (by omega)).1
  have hsub : ((S ∩ dyadicCube M 0 γ 0).card : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  linarith

/-- When `|S| ≤ (1 / 16) * 2 ^ M` and `1 / 8 ≤ α`, the root cube `(0, u)` never upcrosses. -/
theorem dubinsUpcross_zero_eq_false {M : ℕ} {S : Finset ℕ}
    (hcard : (S.card : ℚ) ≤ (1 / 16) * (2 ^ M : ℚ)) {α : ℚ} (hα : 1 / 8 ≤ α) (γ u : ℕ) :
    dubinsUpcross M S α γ 0 u = false := by
  unfold dubinsUpcross
  rw [decide_eq_false_iff_not, not_lt]
  unfold cubeDens
  rw [Nat.sub_zero]
  have hsub : ((S ∩ dyadicCube M 0 γ u).card : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast Finset.card_le_card Finset.inter_subset_left
  have hpos : (0 : ℚ) < (2 ^ M : ℚ) := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith

/- ## 3. Discrete Good Shift Set `BGood` -/

/-- Predicate that all forward dyadic-length intervals `[b + 2^r, b + 2 * 2^r)` mod `2^M`
(`0 ≤ r ≤ M`) have `S`-density at most `1 / 16`. -/
def IsGoodShift (M : ℕ) (S : Finset ℕ) (b : ℕ) : Prop :=
  ∀ r ∈ Finset.range (M + 1),
    ((S ∩ (Finset.range (2 ^ r)).image (fun i ↦ (b + 2 ^ r + i) % (2 ^ M))).card : ℚ) ≤
      (1 / 16) * (2 ^ r : ℚ)

instance instDecidableIsGoodShift (M : ℕ) (S : Finset ℕ) (b : ℕ) :
    Decidable (IsGoodShift M S b) := by
  unfold IsGoodShift
  infer_instance

/-- The discrete good-shift set in `[2^(M-2), 3 * 2^(M-2))` where `IsGoodShift M S` holds. -/
def BGood (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ (M - 2)) (3 * 2 ^ (M - 2))).filter (IsGoodShift M S)

/-- Alignment bridge: if `b ∈ BGood M S`, `m₀ ≤ M`, and `γ % 2^(M - m₀) = b % 2^(M - m₀)`,
there exists a cube index `u₀ < 2^m₀` such that `dyadicCube M m₀ γ u₀` is the forward
interval `[b + 2^(M - m₀), b + 2 * 2^(M - m₀))` mod `2^M` and has `cubeDens ≤ 1 / 16`. -/
theorem mem_BGood_exists_dyadicCube_le {M : ℕ} {S : Finset ℕ} {b : ℕ}
    (hb : b ∈ BGood M S) {m₀ : ℕ} (hm₀ : m₀ ≤ M) {γ : ℕ}
    (hγ : γ % 2 ^ (M - m₀) = b % 2 ^ (M - m₀)) :
    ∃ u₀ < 2 ^ m₀,
      dyadicCube M m₀ γ u₀ =
        (Finset.range (2 ^ (M - m₀))).image (fun i ↦ (b + 2 ^ (M - m₀) + i) % (2 ^ M)) ∧
      cubeDens M S m₀ γ u₀ ≤ 1 / 16 := by
  set r := M - m₀
  have hr : r ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  unfold BGood at hb
  have hb_good := (Finset.mem_filter.mp hb).2 r hr
  have hpow : 2 ^ m₀ * 2 ^ r = 2 ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hdvdM : 2 ^ r ∣ 2 ^ M := ⟨2 ^ m₀, by rw [mul_comm, hpow]⟩
  set δ := (b + 2 ^ r + 2 ^ M - γ % 2 ^ M) % 2 ^ M
  have hδ_lt : δ < 2 ^ M := Nat.mod_lt _ (by positivity)
  have hγ_lt : γ % 2 ^ M < 2 ^ M := Nat.mod_lt _ (by positivity)
  have hγ_mod_r : (γ % 2 ^ M) % 2 ^ r = b % 2 ^ r := by
    rw [Nat.mod_mod_of_dvd _ hdvdM]
    exact hγ
  have hδ_mod_r : δ % 2 ^ r = 0 := by
    rw [Nat.mod_mod_of_dvd _ hdvdM]
    have hle : γ % 2 ^ M ≤ 2 ^ M := Nat.le_of_lt hγ_lt
    have h1 : b + 2 ^ r + 2 ^ M - γ % 2 ^ M = b + 2 ^ r + (2 ^ M - γ % 2 ^ M) := by omega
    rw [h1]
    have hsub_mod : (b + (2 ^ M - γ % 2 ^ M)) % 2 ^ r = 0 := by
      have hM_eq : 2 ^ M = 2 ^ r * 2 ^ m₀ := by rw [mul_comm, hpow]
      have hγ_eq : γ % 2 ^ M = 2 ^ r * ((γ % 2 ^ M) / 2 ^ r) + (γ % 2 ^ M) % 2 ^ r :=
        (Nat.div_add_mod _ _).symm
      have hb_eq : b = 2 ^ r * (b / 2 ^ r) + b % 2 ^ r := (Nat.div_add_mod _ _).symm
      have hdiv_le : (γ % 2 ^ M) / 2 ^ r < 2 ^ m₀ := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        omega
      have hrew : b + (2 ^ M - γ % 2 ^ M) =
          2 ^ r * (b / 2 ^ r + (2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1) := by
        have hq : 2 ^ m₀ = (2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1 + (γ % 2 ^ M) / 2 ^ r := by
          omega
        have h2M : 2 ^ M = 2 ^ r * ((2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1) +
            2 ^ r * ((γ % 2 ^ M) / 2 ^ r) := by
          calc 2 ^ M = 2 ^ r * 2 ^ m₀ := hM_eq
            _ = 2 ^ r * ((2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1 + (γ % 2 ^ M) / 2 ^ r) := by
              rw [← hq]
            _ = _ := by ring
        have hdist : 2 ^ r * (b / 2 ^ r + (2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1) =
            2 ^ r * (b / 2 ^ r) + 2 ^ r * ((2 ^ m₀ - 1 - (γ % 2 ^ M) / 2 ^ r) + 1) := by ring
        rw [hγ_mod_r] at hγ_eq
        omega
      rw [hrew, Nat.mul_mod_right]
    have h2 : b + 2 ^ r + (2 ^ M - γ % 2 ^ M) = (b + (2 ^ M - γ % 2 ^ M)) + 2 ^ r * 1 := by ring
    rw [h2, Nat.add_mul_mod_self_left, hsub_mod]
  set u₀ := δ / 2 ^ r
  have hu₀_lt : u₀ < 2 ^ m₀ := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  have hu₀_mul : u₀ * 2 ^ r = δ := by
    have := Nat.div_add_mod δ (2 ^ r)
    rw [hδ_mod_r, add_zero, mul_comm] at this
    exact this
  have hcube_eq : dyadicCube M m₀ γ u₀ =
      (Finset.range (2 ^ r)).image (fun i ↦ (b + 2 ^ r + i) % (2 ^ M)) := by
    unfold dyadicCube
    congr 1
    ext i
    show (γ + u₀ * 2 ^ r + i) % 2 ^ M = (b + 2 ^ r + i) % 2 ^ M
    rw [hu₀_mul]
    have hγδ : (γ + δ) % 2 ^ M = (b + 2 ^ r) % 2 ^ M := by
      have h1 : (γ + δ) % 2 ^ M = (γ % 2 ^ M + (b + 2 ^ r + 2 ^ M - γ % 2 ^ M)) % 2 ^ M := by
        rw [Nat.add_mod, Nat.mod_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [h1]
      have h2 : γ % 2 ^ M + (b + 2 ^ r + 2 ^ M - γ % 2 ^ M) = (b + 2 ^ r) + 2 ^ M * 1 := by omega
      rw [h2, Nat.add_mul_mod_self_left]
    calc (γ + δ + i) % 2 ^ M
        = ((γ + δ) % 2 ^ M + i % 2 ^ M) % 2 ^ M := Nat.add_mod _ _ _
      _ = ((b + 2 ^ r) % 2 ^ M + i % 2 ^ M) % 2 ^ M := by rw [hγδ]
      _ = (b + 2 ^ r + i) % 2 ^ M := (Nat.add_mod _ _ _).symm
  refine ⟨u₀, hu₀_lt, hcube_eq, ?_⟩
  unfold cubeDens
  rw [hcube_eq, div_le_iff₀ (by positivity)]
  exact hb_good

/-- Standard dyadic cube `(m, u)` (`γ = 0`) is maximal with `cubeDens > 1 / 32`. -/
private def IsMaxBadCube (M : ℕ) (S : Finset ℕ) (m u : ℕ) : Prop :=
  cubeDens M S m 0 u > 1 / 32 ∧
    ∀ m' ∈ Finset.range m, cubeDens M S m' 0 (u / 2 ^ (m - m')) ≤ 1 / 32

private instance instDecidableIsMaxBadCube (M : ℕ) (S : Finset ℕ) (m u : ℕ) :
    Decidable (IsMaxBadCube M S m u) := by
  unfold IsMaxBadCube
  infer_instance

private def badShadow (M m u : ℕ) : Finset ℕ :=
  (Finset.range (3 * 2 ^ (M - m))).image
    (fun k ↦ (u * 2 ^ (M - m) + 2 ^ M - 2 * 2 ^ (M - m) + k) % (2 ^ M))

private theorem exists_maxBadCube_ancestor {M : ℕ} {S : Finset ℕ} :
    ∀ {m u : ℕ}, m ≤ M → u < 2 ^ m → cubeDens M S m 0 u > 1 / 32 →
      ∃ m' ≤ m, IsMaxBadCube M S m' (u / 2 ^ (m - m')) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hm hu hdens
    by_cases hall : ∀ m' ∈ Finset.range m, cubeDens M S m' 0 (u / 2 ^ (m - m')) ≤ 1 / 32
    · refine ⟨m, le_rfl, ?_⟩
      simp only [Nat.sub_self, pow_zero, Nat.div_one]
      exact ⟨hdens, hall⟩
    · push Not at hall
      rcases hall with ⟨m₁, hm₁_mem, hdens₁⟩
      have hm₁lt : m₁ < m := Finset.mem_range.mp hm₁_mem
      have hu₁ : u / 2 ^ (m - m₁) < 2 ^ m₁ := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        have : m₁ + (m - m₁) = m := by omega
        rwa [this]
      rcases ih m₁ hm₁lt (by omega) hu₁ hdens₁ with ⟨m', hm'le, hmax⟩
      refine ⟨m', by omega, ?_⟩
      have hdiv : (u / 2 ^ (m - m₁)) / 2 ^ (m₁ - m') = u / 2 ^ (m - m') := by
        rw [Nat.div_div_eq_div_mul, ← pow_add]
        congr 2
        omega
      rwa [hdiv] at hmax

private theorem disjoint_maxBadCubes {M : ℕ} {S : Finset ℕ} {p₁ p₂ : ℕ × ℕ}
    (hm₁ : p₁.1 ≤ M) (hu₁ : p₁.2 < 2 ^ p₁.1) (hmax₁ : IsMaxBadCube M S p₁.1 p₁.2)
    (hm₂ : p₂.1 ≤ M) (hu₂ : p₂.2 < 2 ^ p₂.1) (hmax₂ : IsMaxBadCube M S p₂.1 p₂.2)
    (hne : p₁ ≠ p₂) :
    Disjoint (dyadicCube M p₁.1 0 p₁.2) (dyadicCube M p₂.1 0 p₂.2) := by
  rcases lt_trichotomy p₁.1 p₂.1 with hlt | heq | hgt
  · have hanc : p₂.2 / 2 ^ (p₂.1 - p₁.1) < 2 ^ p₁.1 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : p₁.1 + (p₂.1 - p₁.1) = p₂.1 := by omega
      rwa [this]
    have hne_u : p₁.2 ≠ p₂.2 / 2 ^ (p₂.1 - p₁.1) := by
      intro heq_u
      have hle := hmax₂.2 p₁.1 (Finset.mem_range.mpr hlt)
      rw [← heq_u] at hle
      linarith [hmax₁.1]
    exact (disjoint_dyadicCube hm₁ 0 hu₁ hanc hne_u).mono_right
      (dyadicCube_subset_ancestor (Nat.le_of_lt hlt) hm₂ 0 p₂.2)
  · have hne_u : p₁.2 ≠ p₂.2 := by
      intro hu_eq
      exact hne (Prod.ext heq hu_eq)
    rw [← heq] at hu₂ ⊢
    exact disjoint_dyadicCube hm₁ 0 hu₁ hu₂ hne_u
  · have hanc : p₁.2 / 2 ^ (p₁.1 - p₂.1) < 2 ^ p₂.1 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : p₂.1 + (p₁.1 - p₂.1) = p₁.1 := by omega
      rwa [this]
    have hne_u : p₂.2 ≠ p₁.2 / 2 ^ (p₁.1 - p₂.1) := by
      intro heq_u
      have hle := hmax₁.2 p₂.1 (Finset.mem_range.mpr hgt)
      rw [← heq_u] at hle
      linarith [hmax₂.1]
    exact ((disjoint_dyadicCube hm₂ 0 hu₂ hanc hne_u).mono_right
      (dyadicCube_subset_ancestor (Nat.le_of_lt hgt) hm₁ 0 p₁.2)).symm

private theorem shift_interval_subset_two_dyadicCubes {M r : ℕ} (hr : r ≤ M) (b : ℕ) :
    (Finset.range (2 ^ r)).image (fun i ↦ (b + 2 ^ r + i) % (2 ^ M)) ⊆
      dyadicCube M (M - r) 0 (((b + 2 ^ r) % (2 ^ M)) / 2 ^ r) ∪
        dyadicCube M (M - r) 0 (((b + 2 * 2 ^ r) % (2 ^ M)) / 2 ^ r) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
  rw [Finset.mem_range] at hi
  rw [Finset.mem_union]
  have hsub : M - (M - r) = r := by omega
  have hpow : 2 ^ (M - r) * 2 ^ r = 2 ^ M := by
    rw [← pow_add]
    congr 1
    omega
  have hdvd : 2 ^ r ∣ 2 ^ M := ⟨2 ^ (M - r), by rw [mul_comm, hpow]⟩
  set x₁ := (b + 2 ^ r) % 2 ^ M
  have hx₁_lt : x₁ < 2 ^ M := Nat.mod_lt _ (by positivity)
  have hx₁_div : x₁ = (x₁ / 2 ^ r) * 2 ^ r + x₁ % 2 ^ r := by
    rw [mul_comm]
    exact (Nat.div_add_mod x₁ (2 ^ r)).symm
  have hrem_lt : x₁ % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  by_cases hcase : x₁ % 2 ^ r + i < 2 ^ r
  · left
    unfold dyadicCube
    rw [hsub]
    refine Finset.mem_image.mpr ⟨x₁ % 2 ^ r + i, Finset.mem_range.mpr hcase, ?_⟩
    simp only [zero_add]
    have hsum : (x₁ / 2 ^ r) * 2 ^ r + (x₁ % 2 ^ r + i) = x₁ + i := by omega
    rw [hsum]
    calc (x₁ + i) % 2 ^ M
        = ((b + 2 ^ r) % 2 ^ M + i % 2 ^ M) % 2 ^ M := by rw [Nat.add_mod, Nat.mod_mod]
      _ = (b + 2 ^ r + i) % 2 ^ M := (Nat.add_mod _ _ _).symm
  · right
    set x₂ := (b + 2 * 2 ^ r) % 2 ^ M
    have hx₂_lt : x₂ < 2 ^ M := Nat.mod_lt _ (by positivity)
    have hx₂_mod_r : x₂ % 2 ^ r = x₁ % 2 ^ r := by
      simp only [x₁, x₂, Nat.mod_mod_of_dvd _ hdvd]
      have : b + 2 * 2 ^ r = (b + 2 ^ r) + 2 ^ r * 1 := by ring
      rw [this, Nat.add_mul_mod_self_left]
    unfold dyadicCube
    rw [hsub]
    refine Finset.mem_image.mpr ⟨x₁ % 2 ^ r + i - 2 ^ r, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [zero_add]
    have hx₂_div : x₂ = (x₂ / 2 ^ r) * 2 ^ r + x₁ % 2 ^ r := by
      rw [← hx₂_mod_r, mul_comm]
      exact (Nat.div_add_mod x₂ (2 ^ r)).symm
    have hsum : (x₂ / 2 ^ r) * 2 ^ r + (x₁ % 2 ^ r + i - 2 ^ r) = x₂ + i - 2 ^ r := by omega
    rw [hsum]
    by_cases hx₁_ub : x₁ + 2 ^ r < 2 ^ M
    · have hx₂_eq : x₂ = x₁ + 2 ^ r := by
        have h1 : (b + 2 * 2 ^ r) % 2 ^ M = (x₁ + 2 ^ r % 2 ^ M) % 2 ^ M := by
          have : b + 2 * 2 ^ r = (b + 2 ^ r) + 2 ^ r := by ring
          rw [this, Nat.add_mod]
        have hr_lt : 2 ^ r < 2 ^ M := by omega
        rw [Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hx₁_ub] at h1
        exact h1
      have hrew : x₂ + i - 2 ^ r = x₁ + i := by omega
      rw [hrew]
      calc (x₁ + i) % 2 ^ M
          = ((b + 2 ^ r) % 2 ^ M + i % 2 ^ M) % 2 ^ M := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (b + 2 ^ r + i) % 2 ^ M := (Nat.add_mod _ _ _).symm
    · have hr_le : 2 ^ r ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hr
      have hx₂_eq : x₂ = x₁ + 2 ^ r - 2 ^ M := by
        have h1 : x₂ = (x₁ + 2 ^ r) % 2 ^ M := by
          show (b + 2 * 2 ^ r) % 2 ^ M = ((b + 2 ^ r) % 2 ^ M + 2 ^ r) % 2 ^ M
          have : b + 2 * 2 ^ r = (b + 2 ^ r) + 2 ^ r := by ring
          rw [this, Nat.add_mod]
          conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
        rw [h1, Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      have hrew : x₁ + i = (x₂ + i - 2 ^ r) + 2 ^ M * 1 := by omega
      calc (x₂ + i - 2 ^ r) % 2 ^ M
          = ((x₂ + i - 2 ^ r) + 2 ^ M * 1) % 2 ^ M := (Nat.add_mul_mod_self_left _ _ _).symm
        _ = (x₁ + i) % 2 ^ M := by rw [← hrew]
        _ = ((b + 2 ^ r) % 2 ^ M + i % 2 ^ M) % 2 ^ M := by rw [Nat.add_mod, Nat.mod_mod]
        _ = (b + 2 ^ r + i) % 2 ^ M := (Nat.add_mod _ _ _).symm

/-- Predicate wrapper for `(m, u)` pairs representing maximal bad standard dyadic cubes. -/
private def IsMaxBadPair (M : ℕ) (S : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  IsMaxBadCube M S p.1 p.2

private instance instDecidableIsMaxBadPair (M : ℕ) (S : Finset ℕ) (p : ℕ × ℕ) :
    Decidable (IsMaxBadPair M S p) := by
  unfold IsMaxBadPair
  infer_instance

/-- **Discrete Hardy-Littlewood Lower Bound on `BGood`:** For `M ≥ 2` and any `S : Finset ℕ`,
at least `2 ^ (M - 1) - 96 * |S|` shifts in `[2^(M-2), 3 * 2^(M-2))` belong to `BGood M S`. -/
theorem card_BGood_ge {M : ℕ} (hM : 2 ≤ M) (S : Finset ℕ) :
    (2 ^ (M - 1) : ℚ) - 96 * (S.card : ℚ) ≤ ((BGood M S).card : ℚ) := by
  by_cases hlarge : (1 / 32) * (2 ^ M : ℚ) < (S.card : ℚ)
  · have hpow : (2 ^ M : ℚ) = 2 * (2 ^ (M - 1) : ℚ) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpos : (0 : ℚ) ≤ (2 ^ (M - 1) : ℚ) := by positivity
    have hb_nn : (0 : ℚ) ≤ ((BGood M S).card : ℚ) := Nat.cast_nonneg _
    linarith
  push Not at hlarge
  set Imid := Finset.Ico (2 ^ (M - 2)) (3 * 2 ^ (M - 2))
  have hImid_card : Imid.card = 2 ^ (M - 1) := by
    simp only [Imid, Nat.card_Ico]
    have : M - 1 = (M - 2) + 1 := by omega
    rw [this, pow_succ]
    omega
  set maxCubes :=
    ((Finset.range (M + 1)).biUnion (fun m ↦
      (Finset.range (2 ^ m)).image (fun u ↦ (m, u)))).filter
      (IsMaxBadPair M S)
  have hmem_maxCubes : ∀ p ∈ maxCubes,
      p.1 ≤ M ∧ p.2 < 2 ^ p.1 ∧ IsMaxBadCube M S p.1 p.2 ∧ 1 ≤ p.1 := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_in, hp_max⟩
    rcases Finset.mem_biUnion.mp hp_in with ⟨m, hm, hp_u⟩
    rcases Finset.mem_image.mp hp_u with ⟨u, hu, rfl⟩
    rw [Finset.mem_range] at hm hu
    unfold IsMaxBadPair at hp_max
    refine ⟨by omega, hu, hp_max, ?_⟩
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have hgt := hp_max.1
    unfold cubeDens at hgt
    rw [Nat.sub_zero] at hgt
    have hpos : (0 : ℚ) < (2 ^ M : ℚ) := by positivity
    have h1 := (lt_div_iff₀ hpos).mp hgt
    have hsub : ((S ∩ dyadicCube M 0 0 u).card : ℚ) ≤ (S.card : ℚ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    linarith
  have hbad_subset : Imid \ BGood M S ⊆ maxCubes.biUnion (fun p ↦ badShadow M p.1 p.2) := by
    intro b hb
    rcases Finset.mem_sdiff.mp hb with ⟨hb_in, hb_not⟩
    have hb_lt : b < 2 ^ M := by
      have hb_hi := (Finset.mem_Ico.mp hb_in).2
      have h4 : 4 * 2 ^ (M - 2) = 2 ^ M := by
        have : M = (M - 2) + 2 := by omega
        conv_rhs => rw [this, pow_add]
        ring
      omega
    have hnot_good : ¬ IsGoodShift M S b := by
      intro hall
      exact hb_not (Finset.mem_filter.mpr ⟨hb_in, hall⟩)
    unfold IsGoodShift at hnot_good
    push Not at hnot_good
    rcases hnot_good with ⟨r, hr_mem, hr_gt⟩
    have hr_le : r ≤ M := by
      rw [Finset.mem_range] at hr_mem
      omega
    have hr_lt_M : r < M := by
      by_contra hr_eq
      have hrM : r = M := by omega
      subst hrM
      have hsub : ((S ∩ (Finset.range (2 ^ r)).image
          (fun i ↦ (b + 2 ^ r + i) % (2 ^ r))).card : ℚ) ≤ (S.card : ℚ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      linarith
    set m := M - r
    have hm_le : m ≤ M := by omega
    have hcov := shift_interval_subset_two_dyadicCubes hr_le b
    set u₁ := ((b + 2 ^ r) % 2 ^ M) / 2 ^ r
    set u₂ := ((b + 2 * 2 ^ r) % 2 ^ M) / 2 ^ r
    have hpow_mr : 2 ^ m * 2 ^ r = 2 ^ M := by
      rw [← pow_add]
      congr 1
      omega
    have hu₁_lt : u₁ < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), hpow_mr]
      exact Nat.mod_lt _ (by positivity)
    have hu₂_lt : u₂ < 2 ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), hpow_mr]
      exact Nat.mod_lt _ (by positivity)
    have hcard_cov :
        ((S ∩ (Finset.range (2 ^ r)).image (fun i ↦ (b + 2 ^ r + i) % 2 ^ M)).card : ℚ) ≤
          ((S ∩ dyadicCube M m 0 u₁).card : ℚ) + ((S ∩ dyadicCube M m 0 u₂).card : ℚ) := by
      have hsub_inter : S ∩ (Finset.range (2 ^ r)).image (fun i ↦ (b + 2 ^ r + i) % 2 ^ M) ⊆
          (S ∩ dyadicCube M m 0 u₁) ∪ (S ∩ dyadicCube M m 0 u₂) := by
        rw [← Finset.inter_union_distrib_left]
        exact Finset.inter_subset_inter_left hcov
      have hle_nat := le_trans (Finset.card_le_card hsub_inter) (Finset.card_union_le _ _)
      exact_mod_cast hle_nat
    have hor : cubeDens M S m 0 u₁ > 1 / 32 ∨ cubeDens M S m 0 u₂ > 1 / 32 := by
      by_contra hnor
      push Not at hnor
      unfold cubeDens at hnor
      have hsub_mr : M - m = r := by omega
      rw [hsub_mr] at hnor
      have hpos : (0 : ℚ) < (2 ^ r : ℚ) := by positivity
      have h1 := (div_le_iff₀ hpos).mp hnor.1
      have h2 := (div_le_iff₀ hpos).mp hnor.2
      linarith
    have hr_pos : 0 < 2 ^ r := by positivity
    have hpoint : ∃ (u : ℕ) (t : ℕ),
        u < 2 ^ m ∧ cubeDens M S m 0 u > 1 / 32 ∧ 1 ≤ t ∧ t ≤ 2 * 2 ^ r ∧
          (b + t) % 2 ^ M ∈ dyadicCube M m 0 u := by
      have hsub_mr : M - m = r := by omega
      rcases hor with hd₁ | hd₂
      · refine ⟨u₁, 2 ^ r, hu₁_lt, hd₁, by omega, by omega, ?_⟩
        rw [dyadicCube_zero_eq_Ico hm_le hu₁_lt, hsub_mr, Finset.mem_Ico]
        have hmod := Nat.div_add_mod ((b + 2 ^ r) % 2 ^ M) (2 ^ r)
        have hlt := Nat.mod_lt ((b + 2 ^ r) % 2 ^ M) hr_pos
        constructor
        · calc u₁ * 2 ^ r = 2 ^ r * u₁ := by ring
            _ ≤ 2 ^ r * u₁ + ((b + 2 ^ r) % 2 ^ M) % 2 ^ r := Nat.le_add_right _ _
            _ = (b + 2 ^ r) % 2 ^ M := hmod
        · calc (b + 2 ^ r) % 2 ^ M = 2 ^ r * u₁ + ((b + 2 ^ r) % 2 ^ M) % 2 ^ r := hmod.symm
            _ < 2 ^ r * u₁ + 2 ^ r := by omega
            _ = (u₁ + 1) * 2 ^ r := by ring
      · refine ⟨u₂, 2 * 2 ^ r, hu₂_lt, hd₂, by omega, le_rfl, ?_⟩
        rw [dyadicCube_zero_eq_Ico hm_le hu₂_lt, hsub_mr, Finset.mem_Ico]
        have hmod := Nat.div_add_mod ((b + 2 * 2 ^ r) % 2 ^ M) (2 ^ r)
        have hlt := Nat.mod_lt ((b + 2 * 2 ^ r) % 2 ^ M) hr_pos
        constructor
        · calc u₂ * 2 ^ r = 2 ^ r * u₂ := by ring
            _ ≤ 2 ^ r * u₂ + ((b + 2 * 2 ^ r) % 2 ^ M) % 2 ^ r := Nat.le_add_right _ _
            _ = (b + 2 * 2 ^ r) % 2 ^ M := hmod
        · calc (b + 2 * 2 ^ r) % 2 ^ M
              = 2 ^ r * u₂ + ((b + 2 * 2 ^ r) % 2 ^ M) % 2 ^ r := hmod.symm
            _ < 2 ^ r * u₂ + 2 ^ r := by omega
            _ = (u₂ + 1) * 2 ^ r := by ring
    rcases hpoint with ⟨u, t, hu_lt, hdens_u, ht_lo, ht_hi, hmem_u⟩
    rcases exists_maxBadCube_ancestor hm_le hu_lt hdens_u with ⟨m', hm'_le, hmax_m'⟩
    set u' := u / 2 ^ (m - m')
    have hu'_lt : u' < 2 ^ m' := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      have : m' + (m - m') = m := by omega
      rwa [this]
    have hp_mem : (m', u') ∈ maxCubes := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m', ?_, ?_⟩, hmax_m'⟩
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_image.mpr ⟨u', Finset.mem_range.mpr hu'_lt, rfl⟩
    have hm'_ge1 : 1 ≤ m' := (hmem_maxCubes (m', u') hp_mem).2.2.2
    have hmem_anc := dyadicCube_subset_ancestor hm'_le hm_le 0 u hmem_u
    rw [dyadicCube_zero_eq_Ico (by omega) hu'_lt, Finset.mem_Ico] at hmem_anc
    set r' := M - m'
    have hr_le_r' : r ≤ r' := by omega
    have h2r_le : 2 ^ r ≤ 2 ^ r' := Nat.pow_le_pow_right (by omega) hr_le_r'
    have ht_le_r' : t ≤ 2 * 2 ^ r' := by omega
    have h2r'_le_M : 2 * 2 ^ r' ≤ 2 ^ M := by
      have : M = r' + m' := by omega
      have h1 : 2 ^ (r' + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : 2 * 2 ^ r' = 2 ^ (r' + 1) := by rw [pow_succ]; ring
      omega
    set j := (b + t) % 2 ^ M - u' * 2 ^ r'
    have hj_lt : j < 2 ^ r' := by
      have : (u' + 1) * 2 ^ r' = u' * 2 ^ r' + 2 ^ r' := by ring
      omega
    have hbt_eq : (b + t) % 2 ^ M = u' * 2 ^ r' + j := by omega
    refine Finset.mem_biUnion.mpr ⟨(m', u'), hp_mem, ?_⟩
    show b ∈ badShadow M m' u'
    unfold badShadow
    change b ∈ (Finset.range (3 * 2 ^ r')).image
      (fun k ↦ (u' * 2 ^ r' + 2 ^ M - 2 * 2 ^ r' + k) % 2 ^ M)
    refine Finset.mem_image.mpr ⟨j + (2 * 2 ^ r' - t), Finset.mem_range.mpr (by omega), ?_⟩
    have hrew : u' * 2 ^ r' + 2 ^ M - 2 * 2 ^ r' + (j + (2 * 2 ^ r' - t)) =
        (b + t) % 2 ^ M + 2 ^ M - t := by omega
    rw [hrew]
    have ht_le_M : t ≤ 2 ^ M := by omega
    by_cases hbt_lt : b + t < 2 ^ M
    · rw [Nat.mod_eq_of_lt hbt_lt]
      have : b + t + 2 ^ M - t = b + 2 ^ M * 1 := by omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb_lt]
    · have hmod_sub : (b + t) % 2 ^ M = b + t - 2 ^ M := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_sub]
      have : b + t - 2 ^ M + 2 ^ M - t = b := by omega
      rw [this, Nat.mod_eq_of_lt hb_lt]
  have hbad_card : ((Imid \ BGood M S).card : ℚ) ≤
      ∑ p ∈ maxCubes, 3 * (2 ^ (M - p.1) : ℚ) := by
    have h1 : (Imid \ BGood M S).card ≤
        ∑ p ∈ maxCubes, (badShadow M p.1 p.2).card :=
      le_trans (Finset.card_le_card hbad_subset) Finset.card_biUnion_le
    have h2 : ∑ p ∈ maxCubes, (badShadow M p.1 p.2).card ≤
        ∑ p ∈ maxCubes, 3 * 2 ^ (M - p.1) := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      unfold badShadow
      exact le_trans Finset.card_image_le (by simp)
    exact_mod_cast le_trans h1 h2
  have hdisj_max : (maxCubes : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ S ∩ dyadicCube M p.1 0 p.2) := by
    intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨hm₁, hu₁, hmax₁, _⟩ := hmem_maxCubes p₁ hp₁
    obtain ⟨hm₂, hu₂, hmax₂, _⟩ := hmem_maxCubes p₂ hp₂
    exact (disjoint_maxBadCubes hm₁ hu₁ hmax₁ hm₂ hu₂ hmax₂ hne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsum_inter : ∑ p ∈ maxCubes, ((S ∩ dyadicCube M p.1 0 p.2).card : ℚ) ≤ (S.card : ℚ) := by
    have hnat : ∑ p ∈ maxCubes, (S ∩ dyadicCube M p.1 0 p.2).card ≤ S.card := by
      rw [← Finset.card_biUnion hdisj_max]
      refine Finset.card_le_card fun x hx ↦ ?_
      rcases Finset.mem_biUnion.mp hx with ⟨p, _, hxp⟩
      exact (Finset.mem_inter.mp hxp).1
    exact_mod_cast hnat
  have hsum_cubes : ∑ p ∈ maxCubes, (2 ^ (M - p.1) : ℚ) ≤ 32 * (S.card : ℚ) := by
    have hle_each : ∀ p ∈ maxCubes,
        (2 ^ (M - p.1) : ℚ) ≤ 32 * ((S ∩ dyadicCube M p.1 0 p.2).card : ℚ) := by
      intro p hp
      obtain ⟨_, _, hmax, _⟩ := hmem_maxCubes p hp
      have hgt := hmax.1
      unfold cubeDens at hgt
      have hpos : (0 : ℚ) < (2 ^ (M - p.1) : ℚ) := by positivity
      have := (lt_div_iff₀ hpos).mp hgt
      linarith
    calc ∑ p ∈ maxCubes, (2 ^ (M - p.1) : ℚ)
        ≤ ∑ p ∈ maxCubes, 32 * ((S ∩ dyadicCube M p.1 0 p.2).card : ℚ) :=
          Finset.sum_le_sum hle_each
      _ = 32 * ∑ p ∈ maxCubes, ((S ∩ dyadicCube M p.1 0 p.2).card : ℚ) := by
          rw [← Finset.mul_sum]
      _ ≤ 32 * (S.card : ℚ) := by linarith
  have hsum_3 : ∑ p ∈ maxCubes, 3 * (2 ^ (M - p.1) : ℚ) =
      3 * ∑ p ∈ maxCubes, (2 ^ (M - p.1) : ℚ) := by rw [← Finset.mul_sum]
  have hpart : (Imid \ BGood M S).card + (BGood M S).card = Imid.card := by
    have hsub : BGood M S ⊆ Imid := Finset.filter_subset (IsGoodShift M S) Imid
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hpart_q : ((Imid \ BGood M S).card : ℚ) + ((BGood M S).card : ℚ) = (2 ^ (M - 1) : ℚ) := by
    rw [hImid_card] at hpart
    exact_mod_cast hpart
  linarith

end Erdos120Disproof
