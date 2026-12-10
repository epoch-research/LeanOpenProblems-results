import FormalConjecturesUtil
import Submission.Erdos138Growth

/-!
# Erdős Problem 138

*References:*
- [erdosproblems.com/138](https://www.erdosproblems.com/138)
- [Be68] Berlekamp, E. R., A construction for partitions which avoid long arithmetic progressions. Canad. Math. Bull. (1968), 409-414.
- [Er80] Erdős, Paul, A survey of problems in combinatorial number theory. Ann. Discrete Math. (1980), 89-115.
- [Er81] Erdős, P., On the combinatorial problems which I would most like to see solved. Combinatorica (1981), 25-42.
- [Go01] Gowers, W. T., A new proof of Szemerédi's theorem. Geom. Funct. Anal. (2001), 465-588.
-/

open Nat Filter

namespace Erdos138

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

/--
The **van der Waerden number**, is the smallest integer `N` such that any `r`-coloring of
`{1, ..., N}` is guaranteed to contain a monochromatic arithmetic progression of
length `k`. It is defined as the infimum of the (non-empty) set of all such numbers `N`.
-/
noncomputable def monoAPNumber (r k : ℕ) : ℕ := sInf (monoAP_guarantee_set r k)

/--
An abbreviation for the van der Waerden number for 2 colors, commonly written as `W(k)`.
This represents the smallest integer `N` such that any 2-coloring of `{1, ..., N}`
must contain a monochromatic arithmetic progression of length `k`.
-/
noncomputable abbrev W : ℕ → ℕ := monoAPNumber 2

namespace Reduction

/-- The range of an ordinary positive-step progression has the *exact* ENat
cardinality and set description required by `IsAPOfLengthWith`. -/
lemma isAPOfLengthWith_range {k a d : ℕ} (hd : 0 < d) :
    (Set.range fun i : Fin k => a + (i : ℕ) * d).IsAPOfLengthWith k a d := by
  let f : Fin k → ℕ := fun i => a + (i : ℕ) * d
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))
  constructor
  · calc
      ENat.card (Set.range f) = ENat.card (Fin k) :=
        ENat.card_congr (Equiv.ofInjective f hf).symm
      _ = k := by simp
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(i : ℕ), ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, by simp⟩

/-- Bundle affine, equally colored points into the AP predicate from the Spec. -/
lemma containsMonoAP_of_points {M : Set ℕ} {κ : Type} [Finite κ]
    {k a d : ℕ} {C : M → κ} {col : κ} (p : Fin k → M) (hd : 0 < d)
    (hp : ∀ i, (p i : ℕ) = a + (i : ℕ) * d) (hc : ∀ i, C (p i) = col) :
    ContainsMonoAPofLength C k := by
  refine ⟨col, Set.range p, ⟨a, d, ?_⟩, ?_⟩
  · have h : Subtype.val '' Set.range p = Set.range (fun i : Fin k => a + (i : ℕ) * d) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext hp)
    rw [h]
    exact isAPOfLengthWith_range hd
  · rintro _ ⟨i, rfl⟩
    exact hc i

/-- Equivalence with ordinary affine points, valid even at lengths zero and one.
In the degenerate case `d = 0`, exact cardinality forces `k ≤ 1`, so the
same points can be represented with step one instead. -/
theorem containsMonoAP_iff_points {M : Set ℕ} {κ : Type} [Finite κ]
    (C : M → κ) (k : ℕ) : ContainsMonoAPofLength C k ↔
    ∃ (a d : ℕ) (col : κ) (p : Fin k → M), 0 < d ∧
      (∀ i, (p i : ℕ) = a + (i : ℕ) * d) ∧ ∀ i, C (p i) = col := by
  constructor
  · rintro ⟨col, s, ⟨a, d, hcard, heq⟩, hcol⟩
    have hx (i : Fin k) : ∃ x ∈ s, (x : ℕ) = a + (i : ℕ) * d := by
      change a + (i : ℕ) * d ∈ Subtype.val '' s
      rw [heq]
      exact ⟨(i : ℕ), ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
    choose p hps hp using hx
    by_cases hd : 0 < d
    · exact ⟨a, d, col, p, hd, hp, fun i => hcol _ (hps i)⟩
    · obtain rfl := Nat.eq_zero_of_not_pos hd
      have hs : Subtype.val '' s ⊆ {a} := by
        rw [heq]
        rintro _ ⟨i, hi, rfl⟩
        simp
      have hk : k ≤ 1 := by
        have h := Set.encard_mono hs
        rw [Set.encard_singleton, Set.encard, hcard] at h
        exact_mod_cast h
      refine ⟨a, 1, col, p, zero_lt_one, fun i => ?_, fun i => hcol _ (hps i)⟩
      have hi := i.isLt
      have hz : (i : ℕ) = 0 := by omega
      simp [hp i, hz]
  · rintro ⟨a, d, col, p, hd, hp, hcol⟩
    exact containsMonoAP_of_points p hd hp hcol

/-- Truncate an AP by taking its first `j` points. -/
lemma containsMonoAP_mono_length {M : Set ℕ} {κ : Type} [Finite κ] {C : M → κ}
    {j k : ℕ} (hjk : j ≤ k) (h : ContainsMonoAPofLength C k) : ContainsMonoAPofLength C j := by
  obtain ⟨a, d, col, p, hd, hp, hcol⟩ := (containsMonoAP_iff_points C k).1 h
  exact containsMonoAP_of_points (fun i : Fin j => p (i.castLE hjk)) hd
    (fun i => hp (i.castLE hjk)) (fun i => hcol (i.castLE hjk))

/-- Digit sum sends a Hales–Jewett line to an arithmetic progression whose
positive difference counts its variable coordinates. -/
private lemma line_sum_affine {ι : Type} [Fintype ι] {k : ℕ}
    (l : Combinatorics.Line (Fin k) ι) :
    ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, 1 + ∑ i, (l j i : ℕ) = a + (j : ℕ) * d := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  let b : ι → ℕ := fun i => ((l.idxFun i).map Fin.val).getD 0
  refine ⟨1 + ∑ i ∈ sᶜ, b i, s.card, Finset.card_pos.mpr ?_, ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro j
    have hvar : ∑ i ∈ s, (l j i : ℕ) = s.card * (j : ℕ) := by
      calc
        _ = ∑ _i ∈ s, (j : ℕ) := Finset.sum_congr rfl fun i hi => by
            have he : l.idxFun i = none := (Finset.mem_filter.mp hi).2
            simp [he]
        _ = _ := by simp
    have hfixed : ∑ i ∈ sᶜ, (l j i : ℕ) = ∑ i ∈ sᶜ, b i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have he : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp he
      simp [b, ← hx]
    rw [← Finset.sum_add_sum_compl s (fun i => (l j i : ℕ)), hvar, hfixed]
    ac_rfl

/-- Finite van der Waerden on the literal interval `[1,N]` of the Spec, for
all numbers of colors and lengths. The dimension is chosen before the coloring. -/
theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N : ℕ := 1 + ∑ _i : ι, k
  refine ⟨N, ?_⟩
  intro C
  let x : (ι → Fin k) → Finset.Icc 1 N := fun v =>
    ⟨1 + ∑ i, (v i : ℕ), Finset.mem_Icc.mpr
      ⟨Nat.le_add_right 1 _, Nat.add_le_add_left
        (Finset.sum_le_sum fun i _ => (v i).isLt.le) 1⟩⟩
  obtain ⟨l, col, hcol⟩ := hι fun v => C (x v)
  obtain ⟨a, d, hd, hl⟩ := line_sum_affine l
  exact containsMonoAP_of_points (fun j => x (l j)) hd hl hcol

/-- A guarantee persists when the interval grows, by restriction of colorings. -/
theorem guarantee_mono {r k M N : ℕ} (hMN : M ≤ N) (hM : M ∈ monoAP_guarantee_set r k) :
    N ∈ monoAP_guarantee_set r k := by
  intro C
  let inc : Finset.Icc 1 M → Finset.Icc 1 N := fun x =>
    ⟨x.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.property).1,
      (Finset.mem_Icc.mp x.property).2.trans hMN⟩⟩
  obtain ⟨col, s, hs, hcol⟩ := hM (C ∘ inc)
  refine ⟨col, inc '' s, ?_, ?_⟩
  · rw [← Set.image_comp]
    exact hs
  · rintro _ ⟨x, hx, rfl⟩
    exact hcol x hx

/-- The infimum is a member (the guarantee set is nonempty). -/
theorem monoAPNumber_mem (r k : ℕ) : monoAPNumber r k ∈ monoAP_guarantee_set r k :=
  Nat.sInf_mem (guarantee_nonempty r k)

theorem mem_guarantee_iff {r k N : ℕ} : N ∈ monoAP_guarantee_set r k ↔ monoAPNumber r k ≤ N :=
  ⟨Nat.sInf_le, fun h => guarantee_mono h (monoAPNumber_mem r k)⟩

/-- Monotonicity in the desired progression length (in particular for `W`). -/
theorem monoAPNumber_monotone (r : ℕ) : Monotone (monoAPNumber r) := by
  intro j k hjk
  apply mem_guarantee_iff.mp
  intro C
  exact containsMonoAP_mono_length hjk (monoAPNumber_mem r k C)

theorem W_monotone : Monotone W := monoAPNumber_monotone 2

/-- A single bad coloring yields a *strict* lower bound on the van der Waerden number. -/
theorem lt_monoAPNumber_of_bad {r k N : ℕ} {C : Finset.Icc 1 N → Fin r}
    (h : ¬ ContainsMonoAPofLength C k) : N < monoAPNumber r k :=
  lt_of_not_ge fun hle => h ((mem_guarantee_iff.mpr hle) C)

theorem lt_W_of_bad {k N : ℕ} {C : Finset.Icc 1 N → Fin 2}
    (h : ¬ ContainsMonoAPofLength C k) : N < W k := lt_monoAPNumber_of_bad h

/-- An arithmetic-only certificate for a total coloring, tested only on `[1,N]`:
every positive-step `k`-term progression has a term unlike its first. -/
def BreaksAPs {κ : Type} (C : ℕ → κ) (N k : ℕ) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
    ∃ i < k, C (a + i * d) ≠ C a

/-- For positive lengths this arithmetic certificate is exactly badness of the
restriction to the coloring domain used in the Spec. -/
theorem breaksAPs_iff_bad_restriction {κ : Type} [Finite κ] {C : ℕ → κ} {N k : ℕ}
    (hk : 0 < k) : BreaksAPs C N k ↔
    ¬ ContainsMonoAPofLength (fun x : Finset.Icc 1 N => C x.val) k := by
  constructor
  · intro h hm
    obtain ⟨a, d, col, p, hd, hp, hcol⟩ := (containsMonoAP_iff_points _ _).1 hm
    let first : Fin k := ⟨0, hk⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    have ha : 1 ≤ a := by simpa [hp, first] using (Finset.mem_Icc.mp (p first).property).1
    have hend : a + (k - 1) * d ≤ N := by
      simpa [hp, last] using (Finset.mem_Icc.mp (p last).property).2
    have h0 : C a = col := by simpa [hp, first] using hcol first
    obtain ⟨i, hik, hi⟩ := h a d ha hd hend
    apply hi
    calc
      C (a + i * d) = C (p ⟨i, hik⟩).val := congrArg C (hp ⟨i, hik⟩).symm
      _ = col := hcol _
      _ = C a := h0.symm
  · intro h a d ha hd hend
    by_contra! hsame
    let p : Fin k → Finset.Icc 1 N := fun i =>
      ⟨a + (i : ℕ) * d, Finset.mem_Icc.mpr ⟨ha.trans (Nat.le_add_right _ _),
        (Nat.add_le_add_left (Nat.mul_le_mul_right d (by have := i.isLt; omega)) a).trans hend⟩⟩
    exact h (containsMonoAP_of_points p hd (fun _ => rfl) (fun i => hsame i i.isLt))

/-- The analytic step is independent of coloring: eventual domination of every
fixed-base exponential makes the real `k`th roots tend to `atTop`. -/
theorem tendsto_roots_of_pow_le {F : ℕ → ℕ}
    (h : ∀ B : ℕ, 2 ≤ B → ∀ᶠ k : ℕ in atTop, B ^ k ≤ F k) :
    atTop.Tendsto (fun k => (F k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  refine tendsto_atTop.2 fun t => ?_
  obtain ⟨b, hb⟩ := exists_nat_ge t
  let B : ℕ := max 2 b
  have htB : t ≤ (B : ℝ) := hb.trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [h B (le_max_left _ _), eventually_gt_atTop (0 : ℕ)] with k hpow hk
  calc
    t ≤ (B : ℝ) := htB
    _ = ((B : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hk.ne']
    _ ≤ (F k : ℝ) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpow) (by positivity)

/-- Translate `[0,N)` to the Spec's `Icc 1 N` via `n ↦ n - 1`.
A coloring taking both Boolean values on every progression gives `N < W k`. -/
theorem lt_W_of_zeroBased_coloring {N k : ℕ} (hk : 0 < k) {c : ℕ → Bool}
    (hc : ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a + i.val * d < N) →
      ∀ v : Bool, ∃ i : Fin k, c (a + i.val * d) = v) : N < W k := by
  let C : ℕ → Fin 2 := fun n => finTwoEquiv.symm (c (n - 1))
  apply lt_W_of_bad (C := fun x : Finset.Icc 1 N => C x.val)
  apply (breaksAPs_iff_bad_restriction hk).mp
  intro a d ha hd hend
  have hshift (i : ℕ) : a + i * d - 1 = a - 1 + i * d := by omega
  have hbound (i : Fin k) : a - 1 + i.val * d < N := by
    have hi := Nat.mul_le_mul_right d (Nat.le_sub_one_of_lt i.isLt)
    omega
  obtain ⟨i, hi⟩ := hc (a - 1) d hd hbound (!(c (a - 1)))
  exact ⟨i.val, i.isLt, by simp [C, hshift, hi]⟩

/-- Colorings of `[0, 2^(C*t^20))` suffice even though their progression
lengths are only twentieth powers: take `t` to be the integer twentieth root
of `k` and absorb the gap to `(t+1)^20` in the choice of `C`. -/
theorem tendsto_of_pow20_colorings
    (bad : ∀ C : ℕ, 0 < C → ∀ᶠ t : ℕ in atTop,
      ∃ c : ℕ → Bool, ∀ a d : ℕ, 0 < d →
        (∀ i : Fin (t ^ 20), a + i.val * d < 2 ^ (C * t ^ 20)) →
        ∀ v : Bool, ∃ i : Fin (t ^ 20), c (a + i.val * d) = v) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  apply tendsto_roots_of_pow_le
  intro B hB
  let C : ℕ := B * 2 ^ 20
  have hC : 0 < C := Nat.mul_pos (by omega) (by decide)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (bad C hC)
  refine eventually_atTop.mpr ⟨(T + 1) ^ 20, fun k hk => ?_⟩
  let t := Nat.nthRoot 20 k
  have h20 : (20 : ℕ) ≠ 0 := by decide
  have ht : T + 1 ≤ t := (Nat.le_nthRoot_iff h20).mpr hk
  obtain ⟨c, hc⟩ := hT t (by omega)
  have htk : t ^ 20 ≤ k := Nat.pow_nthRoot_le (Or.inl h20)
  have hkt : k ≤ 2 ^ 20 * t ^ 20 := calc
    k ≤ (t + 1) ^ 20 := (Nat.lt_pow_nthRoot_add_one h20 k).le
    _ ≤ (2 * t) ^ 20 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 20 * t ^ 20 := mul_pow _ _ _
  calc
    B ^ k ≤ (2 ^ B) ^ k := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = 2 ^ (B * k) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (C * t ^ 20) := Nat.pow_le_pow_right (by decide) (by
      rw [show C * t ^ 20 = B * (2 ^ 20 * t ^ 20) from Nat.mul_assoc ..]
      exact Nat.mul_le_mul_left B hkt)
    _ ≤ W (t ^ 20) := (lt_W_of_zeroBased_coloring (pow_pos (by omega : 0 < t) _) hc).le
    _ ≤ W k := W_monotone htk

end Reduction

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact Reduction.tendsto_of_pow20_colorings Param.all_colors

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
