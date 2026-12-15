import FormalConjecturesUtil

/-!
# Finite Incidence Combinatorics and Dyadic Pigeonhole for Erdős Problem 1083

This module proves reusable finite incidence bounds and dyadic pigeonholing in `Erdos1083`:
1. `sum_incidences_comm`: Fubini / double-counting identity for bipartite incidences.
2. `kovari_sos_turan_two_nat`, `incidences_le_of_k2_free`, `kovari_sos_turan_two`:
   $K_{2, t}$-free Kővári–Sós–Turán bounds in polynomial, `Real.sqrt`, and `rpow` forms.
3. `card_mul_richness_le_of_k2_free`, `card_rich_le_of_k2_free`:
   Guth Proposition 3.2 bound on $r$-rich points under $K_{2, t}$-freeness.
4. `kovari_sos_turan_sub_one`, `kovari_sos_turan`, `kovari_sos_turan_lt`:
   general $K_{s, t}$-free Kővári–Sós–Turán bound via falling factorials and Jensen's inequality.
5. `exists_dyadic_bucket`: weighted dyadic pigeonhole principle on $[1, M]$.
-/

open scoped Finset

namespace Erdos1083

section Incidences

variable {α β : Type*}

/-- Double-counting incidences between `P` and `L`. -/
theorem sum_incidences_comm (P : Finset α) (L : Finset β) (I : α → β → Prop) [DecidableRel I] :
    ∑ p ∈ P, #{l ∈ L | I p l} = ∑ l ∈ L, #{p ∈ P | I p l} := by
  simp_rw [Finset.card_filter]
  exact Finset.sum_comm

/-- Double-counting cherries in a $K_{2, t}$-free bipartite incidence graph:
$\sum_{l \in L} d(l)(d(l) - 1) \le t \cdot \#P \cdot (\#P - 1)$. -/
theorem sum_deg_mul_pred_le_of_k2_free (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ)
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    ∑ l ∈ L, #{p ∈ P | I p l} * (#{p ∈ P | I p l} - 1) ≤ t * (#P * (#P - 1)) := by
  classical
  have h_cherry : ∀ l ∈ L,
      #{p ∈ P | I p l} * (#{p ∈ P | I p l} - 1) =
        ∑ p₁ ∈ P, ∑ p₂ ∈ P.erase p₁, if I p₁ l ∧ I p₂ l then 1 else 0 := by
    intro l _hl
    let P_l : Finset α := {p ∈ P | I p l}
    have h_card : ∑ p₁ ∈ P_l, (#P_l - 1) = #P_l * (#P_l - 1) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [← h_card]
    rw [Finset.sum_filter (p := fun p₁ ↦ I p₁ l) (s := P) (f := fun _ ↦ #P_l - 1)]
    refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
    by_cases hp₁l : I p₁ l
    · simp only [hp₁l, ↓reduceIte, true_and]
      have hp₁_mem : p₁ ∈ P_l := Finset.mem_filter.mpr ⟨hp₁, hp₁l⟩
      rw [← Finset.card_erase_of_mem hp₁_mem, ← Finset.card_filter]
      congr 1
      ext p₂
      simp [P_l, Finset.mem_erase, Finset.mem_filter, and_assoc]
    · simp [hp₁l]
  calc ∑ l ∈ L, #{p ∈ P | I p l} * (#{p ∈ P | I p l} - 1)
      = ∑ l ∈ L, ∑ p₁ ∈ P, ∑ p₂ ∈ P.erase p₁, if I p₁ l ∧ I p₂ l then 1 else 0 :=
        Finset.sum_congr rfl h_cherry
    _ = ∑ p₁ ∈ P, ∑ l ∈ L, ∑ p₂ ∈ P.erase p₁, if I p₁ l ∧ I p₂ l then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P.erase p₁, ∑ l ∈ L, if I p₁ l ∧ I p₂ l then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ p₁ ∈ P, ∑ p₂ ∈ P.erase p₁, #{l ∈ L | I p₁ l ∧ I p₂ l} := by
        simp_rw [Finset.card_filter]
    _ ≤ ∑ p₁ ∈ P, ∑ _p₂ ∈ P.erase p₁, t := by
        refine Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
        obtain ⟨hne, hp₂P⟩ := Finset.mem_erase.mp hp₂
        exact hI p₁ hp₁ p₂ hp₂P hne.symm
    _ = t * (#P * (#P - 1)) := by
        have h_inner : ∀ p₁ ∈ P, (∑ _p₂ ∈ P.erase p₁, t) = (#P - 1) * t := by
          intro p₁ hp₁
          simp [Finset.card_erase_of_mem hp₁]
        rw [Finset.sum_congr rfl h_inner, Finset.sum_const, smul_eq_mul]
        ring

private lemma nat_sq_eq_mul_pred_add (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n with
  | zero => rfl
  | succ m => simp; ring

/-- Algebraic / natural-number form of the $K_{2, t}$-free Kővári–Sós–Turán bound:
$E(E - \#L) \le t \cdot \#L \cdot \#P(\#P - 1)$. -/
theorem kovari_sos_turan_two_nat (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ)
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (∑ p ∈ P, #{l ∈ L | I p l}) * (∑ p ∈ P, #{l ∈ L | I p l} - #L) ≤
      t * #L * (#P * (#P - 1)) := by
  let d : β → ℕ := fun l ↦ #{p ∈ P | I p l}
  let E : ℕ := ∑ p ∈ P, #{l ∈ L | I p l}
  have hE : E = ∑ l ∈ L, d l := sum_incidences_comm P L I
  change E * (E - #L) ≤ t * #L * (#P * (#P - 1))
  by_cases hEL : E ≤ #L
  · simp [Nat.sub_eq_zero_of_le hEL]
  · have hLE : #L ≤ E := Nat.le_of_lt (Nat.lt_of_not_ge hEL)
    have hcs : E ^ 2 ≤ #L * ∑ l ∈ L, d l ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq L (fun _ ↦ (1 : ℕ)) d
      simpa [hE] using h
    have hsum_sq : ∑ l ∈ L, d l ^ 2 = (∑ l ∈ L, d l * (d l - 1)) + E := by
      calc ∑ l ∈ L, d l ^ 2
          = ∑ l ∈ L, (d l * (d l - 1) + d l) :=
            Finset.sum_congr rfl fun l _ ↦ nat_sq_eq_mul_pred_add (d l)
        _ = (∑ l ∈ L, d l * (d l - 1)) + ∑ l ∈ L, d l := Finset.sum_add_distrib
        _ = (∑ l ∈ L, d l * (d l - 1)) + E := by rw [hE]
    have hcherry := sum_deg_mul_pred_le_of_k2_free P L I t hI
    have hineq : E * (E - #L) + E * #L ≤ t * #L * (#P * (#P - 1)) + E * #L := by
      calc E * (E - #L) + E * #L
          = E * (E - #L + #L) := (Nat.mul_add _ _ _).symm
        _ = E ^ 2 := by rw [Nat.sub_add_cancel hLE, sq]
        _ ≤ #L * ∑ l ∈ L, d l ^ 2 := hcs
        _ = #L * (∑ l ∈ L, d l * (d l - 1)) + E * #L := by rw [hsum_sq]; ring
        _ ≤ #L * (t * (#P * (#P - 1))) + E * #L :=
            Nat.add_le_add_right (Nat.mul_le_mul_left #L hcherry) (E * #L)
        _ = t * #L * (#P * (#P - 1)) + E * #L := by ring
    exact Nat.le_of_add_le_add_right hineq

/-- Real-number `Real.sqrt` form of the $K_{2, t}$-free Kővári–Sós–Turán incidence bound. -/
theorem incidences_le_of_k2_free (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ)
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
      Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ) + (#L : ℝ) := by
  let E : ℕ := ∑ p ∈ P, #{l ∈ L | I p l}
  have hE_cast : (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) = (E : ℝ) := (Nat.cast_sum _ _).symm
  rw [hE_cast]
  let B : ℝ := Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ)
  have hB_nonneg : 0 ≤ B := by positivity
  by_cases hEL : E ≤ #L
  · have hEL_r : (E : ℝ) ≤ (#L : ℝ) := by exact_mod_cast hEL
    linarith
  · have hLE : #L ≤ E := Nat.le_of_lt (Nat.lt_of_not_ge hEL)
    have hnat : E * (E - #L) ≤ t * #L * (#P ^ 2) := by
      refine (kovari_sos_turan_two_nat P L I t hI).trans ?_
      refine Nat.mul_le_mul_left (t * #L) ?_
      rw [sq]
      exact Nat.mul_le_mul_left #P (Nat.sub_le #P 1)
    have hreal : (E : ℝ) * ((E : ℝ) - (#L : ℝ)) ≤ (t : ℝ) * (#L : ℝ) * (#P : ℝ) ^ 2 := by
      have hcast : ((E * (E - #L) : ℕ) : ℝ) ≤ ((t * #L * (#P ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_mul, Nat.cast_sub hLE, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at hcast
    have hsub_nonneg : 0 ≤ (E : ℝ) - (#L : ℝ) := by
      have : (#L : ℝ) ≤ (E : ℝ) := by exact_mod_cast hLE
      linarith
    have hsq_B : B ^ 2 = (t : ℝ) * (#L : ℝ) * (#P : ℝ) ^ 2 := by
      dsimp only [B]
      calc (Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ)) ^ 2
          = Real.sqrt (t : ℝ) ^ 2 * (#P : ℝ) ^ 2 * Real.sqrt (#L : ℝ) ^ 2 := by ring
        _ = (t : ℝ) * (#P : ℝ) ^ 2 * (#L : ℝ) := by
            rw [Real.sq_sqrt (Nat.cast_nonneg t), Real.sq_sqrt (Nat.cast_nonneg #L)]
        _ = (t : ℝ) * (#L : ℝ) * (#P : ℝ) ^ 2 := by ring
    have hsq_le : ((E : ℝ) - (#L : ℝ)) ^ 2 ≤ B ^ 2 := by
      have hL_nonneg : (0 : ℝ) ≤ (#L : ℝ) := Nat.cast_nonneg #L
      calc ((E : ℝ) - (#L : ℝ)) ^ 2
          ≤ (E : ℝ) * ((E : ℝ) - (#L : ℝ)) := by nlinarith
        _ ≤ (t : ℝ) * (#L : ℝ) * (#P : ℝ) ^ 2 := hreal
        _ = B ^ 2 := hsq_B.symm
    nlinarith

/-- Real-number `rpow` form of the $K_{2, t}$-free Kővári–Sós–Turán incidence bound. -/
theorem kovari_sos_turan_two (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ)
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
      (t : ℝ) ^ ((1 : ℝ) / 2) * (#P : ℝ) * (#L : ℝ) ^ ((1 : ℝ) / 2) + (#L : ℝ) := by
  simpa only [← Real.sqrt_eq_rpow] using incidences_le_of_k2_free P L I t hI

/-- Guth Proposition 3.2 general richness inequality: if every point in `P` is incident to at least
`r` elements of `L` in a $K_{2, t}$-free incidence relation, then
`#P * r ≤ √t * #P * √#L + #L`. -/
theorem card_mul_richness_le_of_k2_free (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ) (r : ℝ)
    (hr : ∀ p ∈ P, r ≤ (#{l ∈ L | I p l} : ℝ))
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (#P : ℝ) * r ≤ Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ) + (#L : ℝ) := by
  calc (#P : ℝ) * r
      = ∑ _p ∈ P, r := by simp
    _ ≤ ∑ p ∈ P, (#{l ∈ L | I p l} : ℝ) := Finset.sum_le_sum hr
    _ ≤ Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ) + (#L : ℝ) :=
        incidences_le_of_k2_free P L I t hI

/-- Guth Proposition 3.2 high-richness bound (non-strict threshold `2 * √(t * #L) ≤ r`, `0 < r`):
the number of `r`-rich points is at most `2 * #L / r`. -/
theorem card_rich_le_of_k2_free' (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ) (r : ℝ) (hr_pos : 0 < r)
    (hr_high : 2 * Real.sqrt ((t : ℝ) * (#L : ℝ)) ≤ r)
    (hr : ∀ p ∈ P, r ≤ (#{l ∈ L | I p l} : ℝ))
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (#P : ℝ) ≤ 2 * (#L : ℝ) / r := by
  have hgen := card_mul_richness_le_of_k2_free P L I t r hr hI
  have hsqrt : Real.sqrt ((t : ℝ) * (#L : ℝ)) = Real.sqrt (t : ℝ) * Real.sqrt (#L : ℝ) :=
    Real.sqrt_mul (Nat.cast_nonneg t) (#L : ℝ)
  have hhalf : Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ) ≤ (#P : ℝ) * (r / 2) := by
    have hP_nonneg : (0 : ℝ) ≤ (#P : ℝ) := Nat.cast_nonneg #P
    have h1 : Real.sqrt (t : ℝ) * Real.sqrt (#L : ℝ) ≤ r / 2 := by linarith [hsqrt]
    calc Real.sqrt (t : ℝ) * (#P : ℝ) * Real.sqrt (#L : ℝ)
        = (#P : ℝ) * (Real.sqrt (t : ℝ) * Real.sqrt (#L : ℝ)) := by ring
      _ ≤ (#P : ℝ) * (r / 2) := mul_le_mul_of_nonneg_left h1 hP_nonneg
  rw [le_div_iff₀ hr_pos]
  linarith

/-- Guth Proposition 3.2 high-richness bound (`2 * √(t * #L) < r`):
the number of `r`-rich points is at most `2 * #L / r`. -/
theorem card_rich_le_of_k2_free (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (t : ℕ) (r : ℝ)
    (hr_high : 2 * Real.sqrt ((t : ℝ) * (#L : ℝ)) < r)
    (hr : ∀ p ∈ P, r ≤ (#{l ∈ L | I p l} : ℝ))
    (hI : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → #{l ∈ L | I p₁ l ∧ I p₂ l} ≤ t) :
    (#P : ℝ) ≤ 2 * (#L : ℝ) / r := by
  have hnonneg : 0 ≤ Real.sqrt ((t : ℝ) * (#L : ℝ)) := Real.sqrt_nonneg _
  exact card_rich_le_of_k2_free' P L I t r (by linarith) hr_high.le hr hI

private lemma sub_pow_succ_le_descFactorial (d : ℕ) :
    ∀ k : ℕ, (d - k) ^ (k + 1) ≤ d.descFactorial (k + 1)
  | 0 => by simp
  | k + 1 => by
    rw [Nat.descFactorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (d - (k + 1)) ?_
    have hsub : d - (k + 1) ≤ d - k := Nat.sub_le_sub_left (Nat.le_succ k) d
    exact (Nat.pow_le_pow_left hsub (k + 1)).trans (sub_pow_succ_le_descFactorial d k)

private lemma descFactorial_le_pow (n : ℕ) : ∀ s : ℕ, n.descFactorial s ≤ n ^ s
  | 0 => by simp
  | s + 1 => by
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n s) (descFactorial_le_pow n s)

/-- Double-counting $s$-tuples in a $K_{s, t}$-free bipartite incidence graph:
$\sum_{l \in L} \binom{d(l)}{s} \le t \cdot \binom{\#P}{s}$. -/
theorem sum_choose_deg_le_of_ks_free (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (s t : ℕ)
    (hI : ∀ S ⊆ P, #S = s → #{l ∈ L | ∀ p ∈ S, I p l} ≤ t) :
    ∑ l ∈ L, (#{p ∈ P | I p l}).choose s ≤ t * (#P).choose s := by
  have h_sub : ∀ l : β,
      ({p ∈ P | I p l}).powersetCard s =
        (P.powersetCard s).filter (fun S ↦ ∀ p ∈ S, I p l) := by
    intro l
    ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
    constructor
    · rintro ⟨hSP, hcard⟩
      exact ⟨⟨fun _ hp ↦ (hSP hp).1, hcard⟩, fun _ hp ↦ (hSP hp).2⟩
    · rintro ⟨⟨hSP, hcard⟩, hIl⟩
      exact ⟨fun p hp ↦ ⟨hSP hp, hIl p hp⟩, hcard⟩
  calc ∑ l ∈ L, (#{p ∈ P | I p l}).choose s
      = ∑ l ∈ L, #((P.powersetCard s).filter (fun S ↦ ∀ p ∈ S, I p l)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← Finset.card_powersetCard, h_sub l]
    _ = ∑ l ∈ L, ∑ S ∈ P.powersetCard s, if ∀ p ∈ S, I p l then 1 else 0 := by
        simp_rw [Finset.card_filter]
    _ = ∑ S ∈ P.powersetCard s, ∑ l ∈ L, if ∀ p ∈ S, I p l then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ S ∈ P.powersetCard s, #{l ∈ L | ∀ p ∈ S, I p l} := by
        simp_rw [Finset.card_filter]
    _ ≤ ∑ _S ∈ P.powersetCard s, t := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        obtain ⟨hSP, hcard⟩ := Finset.mem_powersetCard.mp hS
        exact hI S hSP hcard
    _ = t * (#P).choose s := by
        simp [mul_comm]

/-- Sharp general $K_{s, t}$-free Kővári–Sós–Turán bound (with additive term $(s - 1)\#L$):
if $s \ge 1$ and every $s$-element subset of $P$ is incident to at most $t$ elements of $L$, then
$\#I \le t^{1/s} (\#P) (\#L)^{1 - 1/s} + (s - 1)\#L$. -/
theorem kovari_sos_turan_sub_one (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (s t : ℕ) (hs : 1 ≤ s)
    (hI : ∀ S ⊆ P, #S = s → #{l ∈ L | ∀ p ∈ S, I p l} ≤ t) :
    (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
      (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#P : ℝ) *
        (#L : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (s : ℝ)) + ((s : ℝ) - 1) * (#L : ℝ) := by
  by_cases hL0 : #L = 0
  · have hL_empty : L = ∅ := Finset.card_eq_zero.mp hL0
    subst hL_empty
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero,
      mul_zero, add_zero]
    positivity
  · have hL_pos_nat : 0 < #L := Nat.pos_of_ne_zero hL0
    have hL_pos : (0 : ℝ) < (#L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    let d : β → ℕ := fun l ↦ #{p ∈ P | I p l}
    let z : β → ℝ := fun l ↦ ((d l - (s - 1) : ℕ) : ℝ)
    have hz_nonneg : ∀ l ∈ L, 0 ≤ z l := fun l _ ↦ Nat.cast_nonneg _
    have hE_le : (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
        (∑ l ∈ L, z l) + ((s : ℝ) - 1) * (#L : ℝ) := by
      have h_nat : ∑ p ∈ P, #{l ∈ L | I p l} ≤
          (∑ l ∈ L, (d l - (s - 1))) + (s - 1) * #L := by
        rw [sum_incidences_comm]
        calc ∑ l ∈ L, d l
            ≤ ∑ l ∈ L, ((d l - (s - 1)) + (s - 1)) :=
              Finset.sum_le_sum fun l _ ↦ by omega
          _ = (∑ l ∈ L, (d l - (s - 1))) + (s - 1) * #L := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      have h_cast : ((∑ p ∈ P, #{l ∈ L | I p l} : ℕ) : ℝ) ≤
          (((∑ l ∈ L, (d l - (s - 1))) + (s - 1) * #L : ℕ) : ℝ) := by
        exact_mod_cast h_nat
      simpa only [z, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one]
        using h_cast
    -- Apply Jensen (`convexOn_rpow`) with `p = s`
    let w : β → ℝ := fun _ ↦ (1 : ℝ) / (#L : ℝ)
    have hw_nonneg : ∀ l ∈ L, 0 ≤ w l := fun _ _ ↦ by positivity
    have hw_sum : ∑ l ∈ L, w l = 1 := by
      simp [w, hL_pos.ne']
    have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hjensen := (convexOn_rpow hs_ge1).map_sum_le hw_nonneg hw_sum hz_nonneg
    simp only [smul_eq_mul] at hjensen
    have hjensen_pow : ((∑ l ∈ L, z l) / (#L : ℝ)) ^ s ≤
        (1 / (#L : ℝ)) * ∑ l ∈ L, z l ^ s := by
      have h_lhs : (∑ l ∈ L, w l * z l) ^ (s : ℝ) = ((∑ l ∈ L, z l) / (#L : ℝ)) ^ s := by
        rw [Real.rpow_natCast]
        congr 1
        rw [← Finset.mul_sum, one_div_mul_eq_div]
      have h_rhs : (∑ l ∈ L, w l * z l ^ (s : ℝ)) = (1 / (#L : ℝ)) * ∑ l ∈ L, z l ^ s := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Real.rpow_natCast]
      rwa [h_lhs, h_rhs] at hjensen
    -- Bound `∑ l ∈ L, z l ^ s ≤ t * (#P) ^ s` via falling factorials
    have hsum_zs_nat : ∑ l ∈ L, (d l - (s - 1)) ^ s ≤ t * (#P) ^ s := by
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      simp only [Nat.add_sub_cancel]
      calc ∑ l ∈ L, (d l - k) ^ (k + 1)
          ≤ ∑ l ∈ L, (d l).descFactorial (k + 1) :=
            Finset.sum_le_sum fun l _ ↦ sub_pow_succ_le_descFactorial (d l) k
        _ = ∑ l ∈ L, (k + 1).factorial * (d l).choose (k + 1) := by
            simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = (k + 1).factorial * ∑ l ∈ L, (d l).choose (k + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ (k + 1).factorial * (t * (#P).choose (k + 1)) :=
            Nat.mul_le_mul_left _ (sum_choose_deg_le_of_ks_free P L I (k + 1) t hI)
        _ = t * ((k + 1).factorial * (#P).choose (k + 1)) := by ring
        _ = t * (#P).descFactorial (k + 1) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ t * (#P) ^ (k + 1) :=
            Nat.mul_le_mul_left t (descFactorial_le_pow #P (k + 1))
    have hsum_zs : ∑ l ∈ L, z l ^ s ≤ (t : ℝ) * (#P : ℝ) ^ s := by
      have hcast : ((∑ l ∈ L, (d l - (s - 1)) ^ s : ℕ) : ℝ) ≤ ((t * (#P) ^ s : ℕ) : ℝ) := by
        exact_mod_cast hsum_zs_nat
      simpa only [z, Nat.cast_sum, Nat.cast_pow, Nat.cast_mul] using hcast
    have hsum_z_pow : (∑ l ∈ L, z l) ^ s ≤
        (t : ℝ) * (#P : ℝ) ^ s * (#L : ℝ) ^ (s - 1) := by
      have hL_pow_pos : 0 < (#L : ℝ) ^ s := pow_pos hL_pos s
      have h1 : (∑ l ∈ L, z l) ^ s / (#L : ℝ) ^ s ≤
          (1 / (#L : ℝ)) * ((t : ℝ) * (#P : ℝ) ^ s) := by
        rw [← div_pow]
        exact hjensen_pow.trans (mul_le_mul_of_nonneg_left hsum_zs (by positivity))
      rw [div_le_iff₀ hL_pow_pos] at h1
      have hL_split : (#L : ℝ) ^ s = (#L : ℝ) * (#L : ℝ) ^ (s - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
      calc (∑ l ∈ L, z l) ^ s
          ≤ 1 / (#L : ℝ) * ((t : ℝ) * (#P : ℝ) ^ s) * (#L : ℝ) ^ s := h1
        _ = 1 / (#L : ℝ) * ((t : ℝ) * (#P : ℝ) ^ s) * ((#L : ℝ) * (#L : ℝ) ^ (s - 1)) := by
            rw [hL_split]
        _ = ((#L : ℝ) / (#L : ℝ)) * ((t : ℝ) * (#P : ℝ) ^ s * (#L : ℝ) ^ (s - 1)) := by ring
        _ = (t : ℝ) * (#P : ℝ) ^ s * (#L : ℝ) ^ (s - 1) := by
            rw [div_self hL_pos.ne', one_mul]
    -- Take `(1 / s)`-th power on both sides
    have hsum_z_nonneg : 0 ≤ ∑ l ∈ L, z l := Finset.sum_nonneg hz_nonneg
    have hrpow := Real.rpow_le_rpow (pow_nonneg hsum_z_nonneg s) hsum_z_pow
      (by positivity : 0 ≤ (1 : ℝ) / (s : ℝ))
    have hlhs_rpow : ((∑ l ∈ L, z l) ^ s) ^ ((1 : ℝ) / (s : ℝ)) = ∑ l ∈ L, z l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsum_z_nonneg,
        mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    have hrhs_rpow :
        ((t : ℝ) * (#P : ℝ) ^ s * (#L : ℝ) ^ (s - 1)) ^ ((1 : ℝ) / (s : ℝ)) =
          (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#P : ℝ) *
            (#L : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (s : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (Nat.cast_nonneg t) (by positivity)]
      have hP_rpow : ((#P : ℝ) ^ s) ^ ((1 : ℝ) / (s : ℝ)) = (#P : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg #P),
          mul_one_div_cancel hs_pos.ne', Real.rpow_one]
      have hL_rpow : ((#L : ℝ) ^ (s - 1)) ^ ((1 : ℝ) / (s : ℝ)) =
          (#L : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (s : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
        congr 1
        rw [Nat.cast_sub hs, Nat.cast_one]
        field_simp [hs_pos.ne']
      rw [hP_rpow, hL_rpow]
    rw [hlhs_rpow, hrhs_rpow] at hrpow
    linarith

/-- General $K_{s, t}$-free Kővári–Sós–Turán bound:
for any $s \ge 1$, if every $s$-element subset $S \subseteq P$ is incident to at most $t$ elements
of $L$, then $\#I \le t^{1/s} (\#P) (\#L)^{1 - 1/s} + s \cdot \#L$. -/
theorem kovari_sos_turan (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (s t : ℕ) (hs : 1 ≤ s)
    (hI : ∀ S ⊆ P, #S = s → #{l ∈ L | ∀ p ∈ S, I p l} ≤ t) :
    (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
      (t : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#P : ℝ) *
        (#L : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (s : ℝ)) + (s : ℝ) * (#L : ℝ) := by
  have h := kovari_sos_turan_sub_one P L I s t hs hI
  have hL_nonneg : (0 : ℝ) ≤ (#L : ℝ) := Nat.cast_nonneg #L
  linarith

/-- Strict-$t$ variant of `kovari_sos_turan` (assuming `< t`, i.e., $K_{s, t}$-free in the strict
graph-theoretic convention where $t$ common neighbors are forbidden). -/
theorem kovari_sos_turan_lt (P : Finset α) (L : Finset β) (I : α → β → Prop)
    [DecidableRel I] (s t : ℕ) (hs : 1 ≤ s)
    (hI : ∀ S ⊆ P, #S = s → #{l ∈ L | ∀ p ∈ S, I p l} < t) :
    (∑ p ∈ P, (#{l ∈ L | I p l} : ℝ)) ≤
      ((t - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (s : ℝ)) * (#P : ℝ) *
        (#L : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (s : ℝ)) + (s : ℝ) * (#L : ℝ) := by
  refine kovari_sos_turan P L I s (t - 1) hs fun S hSP hcard ↦ ?_
  have hlt := hI S hSP hcard
  omega

end Incidences

section DyadicPigeonhole

/-- Weighted Dyadic Pigeonhole Principle: given `f : α → ℕ` taking values in `[1, M]` on `S`
(with `1 ≤ M`), there is a dyadic bucket `[2 ^ k, 2 ^ (k + 1))` with `2 ^ k ≤ M` capturing at
least a `1 / (Nat.log 2 M + 1)` fraction of the total weight `∑ x ∈ S, w x`. -/
theorem exists_dyadic_bucket {α : Type*} (S : Finset α) (w : α → ℝ) (f : α → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M) :
    ∃ k : ℕ, 2 ^ k ≤ M ∧
      (∑ x ∈ S, w x) / (Nat.log 2 M + 1 : ℝ) ≤
        ∑ x ∈ S.filter (fun x ↦ 2 ^ k ≤ f x ∧ f x < 2 ^ (k + 1)), w x := by
  let K : ℕ := Nat.log 2 M
  let T : Finset ℕ := Finset.range (K + 1)
  have hT_nonempty : T.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  have h_maps : ∀ x ∈ S, Nat.log 2 (f x) ∈ T := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (hf x hx).2
  have h_card : (#T : ℝ) = (Nat.log 2 M + 1 : ℝ) := by
    simp [T, K]
  have h_avg : #T • ((∑ x ∈ S, w x) / (Nat.log 2 M + 1 : ℝ)) ≤ ∑ x ∈ S, w x := by
    rw [nsmul_eq_mul, h_card, mul_div_cancel₀]
    positivity
  obtain ⟨k, hkT, hk_le⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum h_maps hT_nonempty h_avg
  have hk_le_K : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkT)
  have h2k_le_M : 2 ^ k ≤ M :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hk_le_K).trans
      (Nat.pow_log_le_self 2 (by omega : M ≠ 0))
  refine ⟨k, h2k_le_M, hk_le.trans_eq ?_⟩
  congr 1
  ext x
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hxS
  have hfx_ne : f x ≠ 0 := by have := (hf x hxS).1; omega
  exact Nat.log_eq_iff (Or.inr ⟨by decide, hfx_ne⟩)

/-- Unweighted cardinality corollary of `exists_dyadic_bucket`. -/
theorem exists_dyadic_bucket_card {α : Type*} (S : Finset α) (f : α → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hf : ∀ x ∈ S, 1 ≤ f x ∧ f x ≤ M) :
    ∃ k : ℕ, 2 ^ k ≤ M ∧
      (#S : ℝ) / (Nat.log 2 M + 1 : ℝ) ≤
        (#(S.filter (fun x ↦ 2 ^ k ≤ f x ∧ f x < 2 ^ (k + 1))) : ℝ) := by
  obtain ⟨k, hkM, hsum⟩ := exists_dyadic_bucket S (fun _ ↦ (1 : ℝ)) f M hM hf
  refine ⟨k, hkM, ?_⟩
  simpa using hsum

end DyadicPigeonhole

end Erdos1083
