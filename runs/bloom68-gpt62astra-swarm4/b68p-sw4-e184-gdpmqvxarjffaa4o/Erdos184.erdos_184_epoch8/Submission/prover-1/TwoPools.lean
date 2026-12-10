import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two small pools hitting a polynomial family of tests

`EG.twoPools` gives two disjoint subpools of a finset `S`. Each retains at least
a fraction `1 / (2*q)` of every test with `S.card ≤ A.card^p`, while their
combined size is at most `2*S.card/q`. The ambient type need not be finite.
`EG.twoPools_rpow` uses the equivalent real-exponent largeness condition.

The finite estimate `EG.twoPools_of_sum_lt_one` colors all vertices with `q`
colors. If `k` of the `m` vertices of a test receive a particular color, use
weight `(1 + 1/(2*q))^m / 2^k`. Its mean under uniform colorings is exactly
`twoPoolsRate q ^ m`. If the sum of the means is less than one, some coloring
has *every* weight less than one. Finally take the lightest adjacent pair of
colors in the cyclic order on `Fin q`.
-/

namespace EG

open Finset
open scoped BigOperators

noncomputable section

private def delta (r : ℕ) : ℝ := 1 / (2 * (r : ℝ))

/-- Exponential decay factor for the finite `q`-color estimate. -/
def twoPoolsRate (q : ℕ) : ℝ := 1 - (1 / (2 * (q : ℝ))) ^ 2

private theorem rate_eq (q : ℕ) : twoPoolsRate q = (1 + delta q) * (1 - delta q) := by
  unfold twoPoolsRate delta
  ring

private theorem delta_pos {r : ℕ} (hr : 0 < r) : 0 < delta r := by
  unfold delta
  positivity

private theorem rate_bounds {r : ℕ} (hr : 0 < r) : 0 ≤ twoPoolsRate r ∧ twoPoolsRate r < 1 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hd := delta_pos hr
  have hd' : delta r ≤ 1 := (div_le_one (by positivity : 0 < 2 * (r : ℝ))).2 (by linarith)
  rw [rate_eq]
  exact ⟨mul_nonneg (by linarith) (by linarith), by nlinarith [sq_pos_of_pos hd]⟩

/-- Bernoulli's inequality gives `(1 + delta r)^(2*r) ≥ 2`. -/
private theorem size_of_penalty_lt_one {r m k : ℕ} (hr : 0 < r)
    (h : (1 + delta r) ^ m * (1 / 2 : ℝ) ^ k < 1) : m ≤ (2 * r) * k := by
  have hd := delta_pos hr
  have hb : (2 : ℝ) ≤ (1 + delta r) ^ (2 * r) := by
    have h' := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ delta r) (2 * r)
    have hmul : ((2 * r : ℕ) : ℝ) * delta r = 1 := by
      push_cast
      unfold delta
      field_simp
    linarith
  by_contra! hlt
  have h₂ : (2 : ℝ) ^ k ≤ (1 + delta r) ^ m := calc
    (2 : ℝ) ^ k ≤ ((1 + delta r) ^ (2 * r)) ^ k := pow_le_pow_left₀ (by norm_num) hb _
    _ = _ ^ ((2 * r) * k) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hlt.le
  rw [div_pow, one_pow, ← div_eq_mul_one_div, div_lt_one (by positivity)] at h
  exact h.not_ge h₂

/-- Independence of coordinates, by expanding an ordinary finite product of sums. -/
private theorem expect_color_prod {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
    (g : ι → C → ℝ) :
    (𝔼 f : ι → C, ∏ v, g v (f v)) = ∏ v, (𝔼 j : C, g v j) := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  congr 1
  simpa only [Fintype.piFinset_univ] using
    (prod_univ_sum (fun _ : ι ↦ (univ : Finset C)) g).symm

private theorem expect_coin {C : Type*} [Fintype C] [Nonempty C] [DecidableEq C] (c : C) :
    (𝔼 j : C, if j = c then (1 / 2 : ℝ) else 1) = 1 - delta (Fintype.card C) := by
  have he (j : C) : (if j = c then (1 / 2 : ℝ) else 1) = 1 - (if j = c then 1 / 2 else 0) := by
    split <;> norm_num
  simp_rw [Fintype.expect_eq_sum_div_card, he, sum_sub_distrib]
  simp [delta]
  field_simp

private def colorPenalty {ι C : Type*} [Fintype C] [DecidableEq C]
    (A : Finset ι) (c : C) (f : ι → C) : ℝ :=
  (1 + delta (Fintype.card C)) ^ A.card * (1 / 2 : ℝ) ^ (A.filter (fun v ↦ f v = c)).card

private theorem expect_colorPenalty {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
    [Nonempty C] [DecidableEq C] (A : Finset ι) (c : C) :
    (𝔼 f : ι → C, colorPenalty A c f) = twoPoolsRate (Fintype.card C) ^ A.card := by
  classical
  let g (v : ι) (j : C) : ℝ := if v ∈ A then (if j = c then 1 / 2 else 1) else 1
  have hcount (f : ι → C) : (1 / 2 : ℝ) ^ (A.filter (fun v ↦ f v = c)).card = ∏ v, g v (f v) := by
    dsimp [g]
    rw [Fintype.prod_ite_mem, prod_ite]
    simp
  have hcoin (v : ι) : (𝔼 j : C, g v j) = if v ∈ A then 1 - delta (Fintype.card C) else 1 := by
    by_cases hv : v ∈ A
    · simpa only [g, if_pos hv] using expect_coin c
    · simp [g, hv]
  simp_rw [colorPenalty, hcount, ← mul_expect, expect_color_prod, hcoin]
  rw [Fintype.prod_ite_mem, prod_const, ← mul_pow, ← rate_eq]

private theorem simultaneous_coloring {ι J : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) (F : Finset J) (A : J → Finset ι)
    (hsum : (∑ j ∈ F, (q : ℝ) * twoPoolsRate q ^ (A j).card) < 1) :
    ∃ f : ι → Fin q, ∀ j ∈ F, ∀ c : Fin q,
      (A j).card ≤ (2 * q) * ((A j).filter fun v ↦ f v = c).card := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  have hE : (𝔼 f : ι → Fin q, ∑ j ∈ F, ∑ c : Fin q, colorPenalty (A j) c f) < 1 := by
    simpa only [expect_sum_comm, expect_colorPenalty, Fintype.card_fin, sum_const, card_univ,
      nsmul_eq_mul] using hsum
  obtain ⟨f, _, hf⟩ := exists_lt_of_expect_lt univ_nonempty hE
  refine ⟨f, fun j hj c ↦ ?_⟩
  have hnn (i : J) (d : Fin q) : 0 ≤ colorPenalty (A i) d f := by
    unfold colorPenalty delta
    positivity
  have hc : colorPenalty (A j) c f ≤ ∑ d, colorPenalty (A j) d f :=
    single_le_sum (fun d _ ↦ hnn j d) (mem_univ c)
  have hj' : (∑ d, colorPenalty (A j) d f) ≤ ∑ i ∈ F, ∑ d, colorPenalty (A i) d f :=
    single_le_sum (fun i _ ↦ sum_nonneg (fun d _ ↦ hnn i d)) hj
  have hsmall := (hc.trans hj').trans_lt hf
  simpa only [Fintype.card_fin] using size_of_penalty_lt_one (r := Fintype.card (Fin q))
    Fintype.card_pos hsmall

/-- The sum of the sizes of all cyclically adjacent pairs counts each color twice. -/
private theorem small_color_pair {q : ℕ} (hq : 2 ≤ q) (s : Fin q → ℕ) :
    ∃ c d : Fin q, c ≠ d ∧ q * (s c + s d) ≤ 2 * ∑ i, s i := by
  have : NeZero q := ⟨by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  have hj : j ≠ 0 := by intro e; exact Nat.one_ne_zero (congrArg Fin.val e)
  let k (i : Fin q) := s i + s (i + j)
  obtain ⟨c, _, hc⟩ := exists_min_image univ k univ_nonempty
  refine ⟨c, c + j, ?_, ?_⟩
  · intro he
    have h : c + j = c + 0 := by simpa using he.symm
    exact hj (add_left_cancel h)
  · calc
      q * (s c + s (c + j)) = ∑ _i : Fin q, k c := by simp [k]
      _ ≤ ∑ i : Fin q, k i := sum_le_sum hc
      _ = 2 * ∑ i : Fin q, s i := by
        simp only [k, sum_add_distrib, two_mul]
        have h := Equiv.sum_comp (Equiv.addRight j) s
        exact congrArg (fun m ↦ (∑ i, s i) + m) h

/-- A finite sufficient condition, with no asymptotic parameters and no minimum
size assumption. The summand accounts for all `q` colors of a single test. -/
theorem twoPools_of_sum_lt_one {q : ℕ} (hq : 2 ≤ q) {V : Type*} [DecidableEq V]
    (S : Finset V) (F : Finset (Finset V)) (hsub : ∀ A ∈ F, A ⊆ S)
    (hsum : (∑ A ∈ F, (q : ℝ) * twoPoolsRate q ^ A.card) < 1) :
    ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
      q * (B₁.card + B₂.card) ≤ 2 * S.card ∧
      ∀ A ∈ F, A.card ≤ (2 * q) * (A ∩ B₁).card ∧ A.card ≤ (2 * q) * (A ∩ B₂).card := by
  classical
  let T (A : Finset V) : Finset S := A.subtype (· ∈ S)
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  have hmap (A : Finset V) (hA : A ∈ F) : (T A).map e = A := subtype_map_of_mem (hsub A hA)
  have hcard (A : Finset V) (hA : A ∈ F) : (T A).card = A.card := by
    simpa only [card_map] using congrArg card (hmap A hA)
  have hs : (∑ A ∈ F, (q : ℝ) * twoPoolsRate q ^ (T A).card) < 1 := by
    exact (sum_congr rfl fun A hA ↦ by rw [hcard A hA]).trans_lt hsum
  obtain ⟨f, hf⟩ := simultaneous_coloring (by omega : 0 < q) F T hs
  let P (c : Fin q) : Finset S := univ.filter fun x ↦ f x = c
  have htotal : ∑ c, (P c).card = S.card := by
    simpa only [P, card_univ, Fintype.card_coe] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset S)) (t := (univ : Finset (Fin q)))
        (f := f) (fun _ _ ↦ mem_univ _)).symm
  obtain ⟨c, d, hcd, hsize⟩ := small_color_pair hq (fun c ↦ (P c).card)
  have hps (j : Fin q) : (P j).map e ⊆ S := fun _ hx ↦ (P j).property_of_mem_map_subtype hx
  refine ⟨(P c).map e, (P d).map e, hps _, hps _, (disjoint_map e).2 ?_, ?_, ?_⟩
  · refine disjoint_left.mpr fun x h₁ h₂ ↦ hcd ?_
    exact ((mem_filter.mp h₁).2).symm.trans (mem_filter.mp h₂).2
  · simpa only [card_map, htotal] using hsize
  · intro A hA
    have hit (j : Fin q) : A.card ≤ (2 * q) * (A ∩ (P j).map e).card := by
      conv_rhs =>
        rw [← hmap A hA, ← map_inter, card_map]
        dsimp only [P]
        rw [inter_filter, inter_univ]
      simpa only [hcard A hA] using hf A hA j
    exact ⟨hit c, hit d⟩

/-- One threshold in `n`, independent of the actual test size `m`. -/
private theorem polynomial_threshold (q t p : ℕ) (hq : 0 < q) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m ^ p →
      (n : ℝ) ^ t * ((q : ℝ) * twoPoolsRate q ^ m) < 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hr, hr'⟩ := rate_bounds hq
  have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (p * t) hr hr'
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hlim.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (q : ℝ)))
  refine ⟨M ^ p + 1, fun n m hn hnm ↦ ?_⟩
  have hm : M ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_left h.le p
    omega
  have hle : n ^ t ≤ m ^ (p * t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hnm t
  have hle' : (n : ℝ) ^ t ≤ (m : ℝ) ^ (p * t) := by exact_mod_cast hle
  calc
    _ ≤ (m : ℝ) ^ (p * t) * ((q : ℝ) * twoPoolsRate q ^ m) :=
      mul_le_mul_of_nonneg_right hle' (mul_nonneg hq'.le (pow_nonneg hr _))
    _ = ((m : ℝ) ^ (p * t) * twoPoolsRate q ^ m) * (q : ℝ) := by ring
    _ < 1 := (lt_div_iff₀ hq').1 (hM m hm)

/-- For fixed `q ≥ 2` and natural exponents `t,p`, there is a uniform threshold
above which two small, disjoint pools each retain at least a fraction
`1 / (2*q)` of every large test. Only tests `A` with `S.card ≤ A.card^p` must be hit; the
others may be present in the same family. Neither the threshold nor the
retention factor depends on the ambient type, the vertex set or the family. -/
theorem twoPools (q t p : ℕ) (hq : 2 ≤ q) :
    ∃ N : ℕ, ∀ {V : Type*} [DecidableEq V] (S : Finset V) (F : Finset (Finset V)),
      N ≤ S.card → F.card ≤ S.card ^ t → (∀ A ∈ F, A ⊆ S) →
      ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
        q * (B₁.card + B₂.card) ≤ 2 * S.card ∧
        ∀ A ∈ F, S.card ≤ A.card ^ p →
          A.card ≤ (2 * q) * (A ∩ B₁).card ∧ A.card ≤ (2 * q) * (A ∩ B₂).card := by
  obtain ⟨N, hN⟩ := polynomial_threshold q t p (by omega)
  refine ⟨N, ?_⟩
  intro V _ S F hn hF hsub
  classical
  let L := F.filter (fun A ↦ S.card ≤ A.card ^ p)
  have hcnt : L.card ≤ S.card ^ t := (card_filter_le F _).trans hF
  have hsum : (∑ A ∈ L, (q : ℝ) * twoPoolsRate q ^ A.card) < 1 := by
    by_cases hL : L.Nonempty
    · obtain ⟨A, hA, hmin⟩ := exists_min_image L card hL
      obtain ⟨hr, hr'⟩ := rate_bounds (by omega : 0 < q)
      have hqn : (0 : ℝ) ≤ q := by positivity
      calc
        _ ≤ ∑ _X ∈ L, (q : ℝ) * twoPoolsRate q ^ A.card :=
          sum_le_sum fun X hX ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hr hr'.le (hmin X hX)) hqn
        _ = (L.card : ℝ) * ((q : ℝ) * twoPoolsRate q ^ A.card) := by simp
        _ ≤ (S.card : ℝ) ^ t * ((q : ℝ) * twoPoolsRate q ^ A.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (mul_nonneg hqn (pow_nonneg hr _))
        _ < 1 := hN S.card A.card hn (mem_filter.mp hA).2
    · simp [not_nonempty_iff_eq_empty.mp hL]
  obtain ⟨B₁, B₂, h₁, h₂, hd, hs, hh⟩ := twoPools_of_sum_lt_one hq S L
    (fun A hA ↦ hsub A (mem_filter.mp hA).1) hsum
  exact ⟨B₁, B₂, h₁, h₂, hd, hs, fun A hA hlarge ↦ hh A (mem_filter.mpr ⟨hA, hlarge⟩)⟩

/-- The real-exponent version: largeness means exactly `|S|^a ≤ |A|`, for
any fixed `a > 0`. The same explicit retention factor `2*q` works. -/
theorem twoPools_rpow (q t : ℕ) (hq : 2 ≤ q) {a : ℝ} (ha : 0 < a) :
    ∃ N : ℕ, ∀ {V : Type*} [DecidableEq V] (S : Finset V) (F : Finset (Finset V)),
      N ≤ S.card → F.card ≤ S.card ^ t → (∀ A ∈ F, A ⊆ S) →
      ∃ B₁ B₂ : Finset V, B₁ ⊆ S ∧ B₂ ⊆ S ∧ Disjoint B₁ B₂ ∧
        q * (B₁.card + B₂.card) ≤ 2 * S.card ∧
        ∀ A ∈ F, (S.card : ℝ) ^ a ≤ A.card →
          A.card ≤ (2 * q) * (A ∩ B₁).card ∧ A.card ≤ (2 * q) * (A ∩ B₂).card := by
  obtain ⟨p, hp⟩ := exists_nat_ge (1 / a)
  have hap : 1 ≤ a * (p : ℝ) := by simpa [mul_comm] using (div_le_iff₀ ha).1 hp
  obtain ⟨N, hN⟩ := twoPools q t p hq
  refine ⟨max N 1, ?_⟩
  intro V _ S F hn hF hsub
  obtain ⟨B₁, B₂, h₁, h₂, hd, hs, hh⟩ := hN S F ((le_max_left ..).trans hn) hF hsub
  refine ⟨B₁, B₂, h₁, h₂, hd, hs, fun A hA hlarge ↦ hh A hA ?_⟩
  have hn' : (1 : ℝ) ≤ S.card := by exact_mod_cast (le_max_right N 1).trans hn
  have hnA : (S.card : ℝ) ≤ (A.card : ℝ) ^ p := calc
    (S.card : ℝ) = (S.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (S.card : ℝ) ^ (a * (p : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn' hap
    _ = ((S.card : ℝ) ^ a) ^ p := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hlarge _
  exact_mod_cast hnA

end
end EG

namespace EG
open Finset
open scoped BigOperators

/-- Finite-color experiment behind `twoPools_of_sum_lt_one`. Exposing the
individual failure estimate allows linear combinations of losses, not just a
union bound insisting that all tests succeed. -/
theorem poolExperiment {q : ℕ} (hq : 2 ≤ q) {V : Type*} [DecidableEq V] (S : Finset V) :
    ∃ P : (S → Fin q) → Fin q → Finset V,
      (∀ f c, P f c ⊆ S) ∧
      (∀ f, ∃ c d, Disjoint (P f c) (P f d) ∧ q*((P f c).card + (P f d).card) ≤ 2*S.card) ∧
      ∀ A ⊆ S, ∀ c, (𝔼 f : S → Fin q,
        if A.card ≤ (2*q)*(A ∩ P f c).card then (0 : ℝ) else 1) ≤ twoPoolsRate q ^ A.card := by
  classical
  have : NeZero q := ⟨by omega⟩
  let e : S ↪ V := Function.Embedding.subtype (· ∈ S)
  let C (f : S → Fin q) (c : Fin q) := univ.filter (fun x ↦ f x = c)
  refine ⟨fun f c ↦ (C f c).map e, fun f c _ h ↦ (C f c).property_of_mem_map_subtype h, ?_, ?_⟩
  · intro f
    have hs : ∑ c, (C f c).card = S.card := by
      simpa only [C, card_univ, Fintype.card_coe] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ ↦ mem_univ _)).symm
    obtain ⟨c,d,hcd,h⟩ := small_color_pair hq fun c ↦ (C f c).card
    refine ⟨c,d,(disjoint_map e).2 (disjoint_left.2 fun x hc hd ↦ hcd ?_), ?_⟩
    · exact ((mem_filter.1 hc).2).symm.trans (mem_filter.1 hd).2
    · simpa only [card_map, hs] using h
  · intro A hA c
    let T := A.subtype (· ∈ S)
    have he : T.map e = A := subtype_map_of_mem hA
    have hc : T.card = A.card := by simpa only [card_map] using congrArg card he
    calc
      _ ≤ 𝔼 f : S → Fin q, colorPenalty T c f := by
        apply expect_le_expect
        intro f _
        split_ifs with h
        · unfold colorPenalty delta
          positivity
        · by_contra! hp
          apply h
          have hl := size_of_penalty_lt_one (r := q) (by omega) (by
            simpa only [colorPenalty, Fintype.card_fin] using hp)
          rw [← he, ← map_inter, card_map, card_map]
          simpa only [C, inter_filter, inter_univ] using hl
      _ = _ := by rw [expect_colorPenalty, Fintype.card_fin, hc]

end EG
