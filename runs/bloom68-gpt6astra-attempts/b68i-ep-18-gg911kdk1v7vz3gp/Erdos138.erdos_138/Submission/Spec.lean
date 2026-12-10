import FormalConjecturesUtil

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

/- Auxiliary finite-AP and asymptotic reductions. -/

/-- The set representation of a finite AP, with precisely `k` distinct terms. -/
theorem natAP_range_card (a d k : ℕ) (hd : 0 < d) :
    ENat.card (Set.range (fun i : Fin k => a + i.val * d)) = k := by
  have hinj : Function.Injective (fun i : Fin k => a + i.val * d) := by
    intro i j hij
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  calc
    _ = ENat.card (Fin k) := (ENat.card_congr (Equiv.ofInjective _ hinj)).symm
    _ = k := by simp

/-- The set-builder in `IsAPOfLengthWith` uses `nsmul` and an `ENat` bound. -/
theorem natAP_range_eq (a d k : ℕ) :
    Set.range (fun i : Fin k => a + i.val * d) =
      {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, nsmul_eq_mul, ENat.natCast_lt_natCast]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩,
    fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩

/-- Exact positive-step characterization, including the empty and singleton APs.
The cardinality conjunct is essential: it excludes zero steps when `k ≥ 2`. -/
theorem nat_isAPOfLength_iff {s : Set ℕ} {k : ℕ} :
    s.IsAPOfLength k ↔
      ∃ a d : ℕ, 0 < d ∧ s = Set.range (fun i : Fin k => a + i.val * d) := by
  constructor
  · intro hs
    rcases k with _ | k
    · refine ⟨0, 1, by omega, ?_⟩
      simpa using Set.IsAPOfLength.zero.mp hs
    rcases k with _ | k
    · obtain ⟨a, ha⟩ := Set.IsAPOfLength.one.mp hs
      refine ⟨a, 1, by omega, ?_⟩
      simpa using ha
    obtain ⟨a, d, hc, he⟩ := hs
    have hd : 0 < d := by
      by_contra h
      have hd : d = 0 := by omega
      have hs' : s = {a} := by
        rw [he, hd]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, hn, hx⟩
          exact hx.symm
        · intro hx
          exact ⟨0, by simp, hx.symm⟩
      rw [hs'] at hc
      simp only [ENat.card_coe_set_eq, Set.encard_singleton] at hc
      norm_cast at hc
      omega
    exact ⟨a, d, hd, he.trans (natAP_range_eq a d (k + 2)).symm⟩
  · rintro ⟨a, d, hd, rfl⟩
    exact ⟨a, d, natAP_range_card a d k hd, natAP_range_eq a d k⟩

/-- Exact AP characterization for an arbitrary subset of the naturals.
The color witness remains present even when `k = 0`. -/
theorem containsMonoAP_iff {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) (k : ℕ) :
    ContainsMonoAPofLength coloring k ↔
      ∃ c : κ, ∃ a d : ℕ, 0 < d ∧
        ∀ i < k, ∃ h : a + i * d ∈ M, coloring ⟨a + i * d, h⟩ = c := by
  constructor
  · rintro ⟨c, ap, hap, hcolor⟩
    obtain ⟨a, d, hd, he⟩ := nat_isAPOfLength_iff.mp hap
    refine ⟨c, a, d, hd, ?_⟩
    intro i hi
    have hmem : a + i * d ∈ Subtype.val '' ap := by
      rw [he]
      exact ⟨⟨i, hi⟩, rfl⟩
    rcases hmem with ⟨⟨x, hx⟩, hax, hxi⟩
    dsimp at hxi
    subst x
    exact ⟨hx, hcolor _ hax⟩
  · rintro ⟨c, a, d, hd, hmono⟩
    let ap : Set M := {m | ∃ i < k, m.val = a + i * d}
    refine ⟨c, ap, nat_isAPOfLength_iff.mpr ⟨a, d, hd, ?_⟩, ?_⟩
    · ext x
      constructor
      · rintro ⟨m, ⟨i, hi, he⟩, rfl⟩
        exact ⟨⟨i, hi⟩, he.symm⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨h, _⟩ := hmono i.val i.isLt
        exact ⟨⟨_, h⟩, ⟨i.val, i.isLt, rfl⟩, rfl⟩
    · rintro m ⟨i, hi, he⟩
      obtain ⟨h, hc⟩ := hmono i hi
      have hm : m = ⟨a + i * d, h⟩ := Subtype.ext he
      simpa only [hm] using hc

/-- Ordinary positive-start, positive-step APs in `[1,N]`, equivalent to the exact
`ContainsMonoAPofLength` from Spec, for every `r`, `N`, and `k` (including zero). -/
theorem containsMonoAP_Icc_iff {r N k : ℕ}
    (coloring : Finset.Icc 1 N → Fin r) :
    ContainsMonoAPofLength coloring k ↔
      ∃ c : Fin r, ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
        ∀ i < k, ∃ h : a + i * d ∈ Finset.Icc 1 N,
          coloring ⟨a + i * d, h⟩ = c := by
  rw [containsMonoAP_iff]
  constructor
  · rintro ⟨c, a, d, hd, hmono⟩
    by_cases hk : k = 0
    · exact ⟨c, 1, 1, by omega, by omega, fun i hi => by omega⟩
    · have h0 := hmono 0 (by omega)
      obtain ⟨h0, _⟩ := h0
      have ha : 0 < a := by
        have : 1 ≤ a := by simpa using (Finset.mem_Icc.mp h0).1
        omega
      exact ⟨c, a, d, ha, hd, hmono⟩
  · rintro ⟨c, a, d, _, hd, hmono⟩
    exact ⟨c, a, d, hd, hmono⟩

/-- Length zero still requires the existence of a color, even on an empty domain. -/
theorem containsMonoAP_zero_iff {κ : Type} [Finite κ] {M : Set ℕ}
    (coloring : M → κ) : ContainsMonoAPofLength coloring 0 ↔ Nonempty κ := by
  rw [containsMonoAP_iff]
  exact ⟨fun ⟨c, _⟩ => ⟨c⟩, fun ⟨c⟩ => ⟨c, 0, 1, by omega, by simp⟩⟩

/-- Truncating a positive-step AP preserves monochromaticity; valid also for length zero. -/
theorem containsMonoAP_mono_length {κ : Type} [Finite κ] {M : Set ℕ}
    {coloring : M → κ} {k l : ℕ} (hkl : k ≤ l)
    (h : ContainsMonoAPofLength coloring l) : ContainsMonoAPofLength coloring k := by
  obtain ⟨c, a, d, hd, hc⟩ := (containsMonoAP_iff coloring l).mp h
  exact (containsMonoAP_iff coloring k).mpr
    ⟨c, a, d, hd, fun i hi => hc i (lt_of_lt_of_le hi hkl)⟩

/-- A guarantee persists when the interval is enlarged. -/
theorem monoAP_guarantee_mono {r k N L : ℕ} (hNL : N ≤ L)
    (hN : N ∈ monoAP_guarantee_set r k) : L ∈ monoAP_guarantee_set r k := by
  intro coloring
  let inc : Finset.Icc 1 N → Finset.Icc 1 L := fun x =>
    ⟨x.val, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp x.property).1, (Finset.mem_Icc.mp x.property).2.trans hNL⟩⟩
  obtain ⟨c, a, d, ha, hd, hc⟩ := (containsMonoAP_Icc_iff (coloring ∘ inc)).mp (hN _)
  refine (containsMonoAP_Icc_iff coloring).mpr ⟨c, a, d, ha, hd, ?_⟩
  intro i hi
  obtain ⟨h, hh⟩ := hc i hi
  exact ⟨(inc ⟨_, h⟩).property, hh⟩

/-- Longer AP guarantees imply shorter AP guarantees, including `k = 0`. -/
theorem monoAP_guarantee_mono_length {r k l N : ℕ} (hkl : k ≤ l)
    (hN : N ∈ monoAP_guarantee_set r l) : N ∈ monoAP_guarantee_set r k :=
  fun coloring => containsMonoAP_mono_length hkl (hN coloring)

/-- A combinatorial line, evaluated by `1 + sum`, becomes an ordinary positive AP. -/
theorem line_sum_AP {ι : Type} [Fintype ι] {n : ℕ}
    (l : Combinatorics.Line (Fin n) ι) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧
      ∀ x : Fin n, 1 + ∑ i, (l x i).val = a + x.val * d := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  have hspos : 0 < s.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [s, hi]⟩
  refine ⟨1 + ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0,
    s.card, by omega, hspos, ?_⟩
  intro x
  have hs : ∑ i ∈ s, (l x i).val = s.card * x.val := by
    calc
      _ = ∑ _i ∈ s, x.val := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : l.idxFun i = none := (Finset.mem_filter.mp hi).2
        simp [Combinatorics.Line.coe_apply, hi']
      _ = _ := by simp
  have hsc : ∑ i ∈ sᶜ, (l x i).val =
      ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi'
    simp [Combinatorics.Line.coe_apply, ← hy]
  rw [← Finset.sum_add_sum_compl s, hs, hsc]
  ring

/-- Finite van der Waerden existence from finite Hales--Jewett, not from an
infinite-coloring compactness argument. The alphabet `Fin (k+1)` also covers `k=0`,
and the conclusion covers `r=0` without postulating a color. -/
theorem monoAP_guarantee_set_nonempty (r k : ℕ) :
    (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin (k + 1)) (Fin r)
  let : Fintype ι := inst
  let N : ℕ := 1 + Fintype.card ι * k
  let eval : (ι → Fin (k + 1)) → Finset.Icc 1 N := fun v =>
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨by omega, by
      have hs : ∑ i, (v i).val ≤ Fintype.card ι * k := by
        calc
          _ ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => by have := (v i).isLt; omega)
          _ = _ := by simp
      exact Nat.add_le_add_left hs 1⟩⟩
  refine ⟨N, ?_⟩
  intro coloring
  obtain ⟨l, c, hc⟩ := hι (coloring ∘ eval)
  obtain ⟨a, d, ha, hd, he⟩ := line_sum_AP l
  refine (containsMonoAP_Icc_iff coloring).mpr ⟨c, a, d, ha, hd, ?_⟩
  intro i hi
  let x : Fin (k + 1) := ⟨i, by omega⟩
  have hval : (eval (l x)).val = a + i * d := he x
  have hmem : a + i * d ∈ Finset.Icc 1 N := hval ▸ (eval (l x)).property
  refine ⟨hmem, ?_⟩
  have heval : (⟨a + i * d, hmem⟩ : Finset.Icc 1 N) = eval (l x) :=
    Subtype.ext hval.symm
  simpa only [heval, Function.comp_apply] using hc x

/-- The infimum in Spec is attained. -/
theorem monoAPNumber_mem (r k : ℕ) : monoAPNumber r k ∈ monoAP_guarantee_set r k :=
  csInf_mem (monoAP_guarantee_set_nonempty r k)

theorem monoAPNumber_le {r k N : ℕ} (hN : N ∈ monoAP_guarantee_set r k) :
    monoAPNumber r k ≤ N := csInf_le' hN

/-- The guarantee set is exactly an upper interval, not merely a set with an infimum. -/
theorem mem_monoAP_guarantee_set_iff {r k N : ℕ} :
    N ∈ monoAP_guarantee_set r k ↔ monoAPNumber r k ≤ N :=
  ⟨monoAPNumber_le, fun h => monoAP_guarantee_mono h (monoAPNumber_mem r k)⟩

theorem monoAP_guarantee_set_eq_Ici (r k : ℕ) :
    monoAP_guarantee_set r k = Set.Ici (monoAPNumber r k) := by
  ext N
  exact mem_monoAP_guarantee_set_iff

theorem monoAPNumber_mono (r : ℕ) : Monotone (monoAPNumber r) := by
  intro k l hkl
  exact monoAPNumber_le (monoAP_guarantee_mono_length hkl (monoAPNumber_mem r l))

theorem W_mono : Monotone W := monoAPNumber_mono 2

/-- An actual countercoloring, not just nonmembership, gives a strict lower bound. -/
theorem countercoloring_lt_monoAPNumber {r k N : ℕ}
    (coloring : Finset.Icc 1 N → Fin r) (hc : ¬ ContainsMonoAPofLength coloring k) :
    N < monoAPNumber r k := by
  by_contra h
  exact hc ((mem_monoAP_guarantee_set_iff.mpr (by omega)) coloring)

theorem countercoloring_lt_W {k N : ℕ}
    (coloring : Finset.Icc 1 N → Fin 2) (hc : ¬ ContainsMonoAPofLength coloring k) :
    N < W k := countercoloring_lt_monoAPNumber coloring hc

theorem lt_monoAPNumber_iff_countercoloring {r k N : ℕ} :
    N < monoAPNumber r k ↔
      ∃ coloring : Finset.Icc 1 N → Fin r, ¬ ContainsMonoAPofLength coloring k := by
  classical
  rw [← not_le, ← mem_monoAP_guarantee_set_iff]
  simp only [monoAP_guarantee_set, Set.mem_ofPred_eq, not_forall]

/-- With no colors, precisely the nonempty intervals have a (vacuous) guarantee. -/
theorem zero_colors_guarantee_iff (k N : ℕ) :
    N ∈ monoAP_guarantee_set 0 k ↔ 0 < N := by
  constructor
  · intro h
    by_contra hn
    have hN : N = 0 := by omega
    subst N
    let coloring : Finset.Icc 1 0 → Fin 0 := fun x => False.elim (by
      have hx := Finset.mem_Icc.mp x.property
      omega)
    obtain ⟨c, _⟩ := h coloring
    exact Fin.elim0 c
  · intro hN coloring
    exact Fin.elim0 (coloring ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩)

@[simp] theorem monoAPNumber_zero_colors (k : ℕ) : monoAPNumber 0 k = 1 := by
  have hpos := (zero_colors_guarantee_iff k _).mp (monoAPNumber_mem 0 k)
  have hle : monoAPNumber 0 k ≤ 1 :=
    monoAPNumber_le ((zero_colors_guarantee_iff k 1).mpr (by omega))
  omega

/-- For positive color counts the empty AP is already guaranteed on the empty interval. -/
theorem zero_length_guarantee (r N : ℕ) (hr : 0 < r) :
    N ∈ monoAP_guarantee_set r 0 := by
  intro coloring
  exact (containsMonoAP_zero_iff coloring).mpr ⟨⟨0, hr⟩⟩

@[simp] theorem monoAPNumber_zero_length {r : ℕ} (hr : 0 < r) :
    monoAPNumber r 0 = 0 :=
  Nat.eq_zero_of_le_zero (monoAPNumber_le (zero_length_guarantee r 0 hr))

/-- The distinctness requirement implies that any interval forcing a `k`-AP has at
least `k` elements, provided there is at least one color. -/
theorem le_monoAPNumber {r : ℕ} (hr : 0 < r) (k : ℕ) : k ≤ monoAPNumber r k := by
  by_cases hk : k = 0
  · omega
  let coloring : Finset.Icc 1 (monoAPNumber r k) → Fin r := fun _ => ⟨0, hr⟩
  obtain ⟨c, a, d, ha, hd, hc⟩ :=
    (containsMonoAP_Icc_iff coloring).mp (monoAPNumber_mem r k coloring)
  obtain ⟨hm, _⟩ := hc (k - 1) (by omega)
  have hle := (Finset.mem_Icc.mp hm).2
  have hmul : k - 1 ≤ (k - 1) * d := by
    simpa using Nat.mul_le_mul_left (k - 1) hd
  omega

@[simp] theorem monoAPNumber_one_length (r : ℕ) : monoAPNumber r 1 = 1 := by
  by_cases hr : r = 0
  · subst r
    exact monoAPNumber_zero_colors 1
  apply le_antisymm
  · apply monoAPNumber_le
    intro coloring
    refine (containsMonoAP_Icc_iff coloring).mpr
      ⟨coloring ⟨1, by simp⟩, 1, 1, by omega, by omega, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨by simp, rfl⟩
  · exact le_monoAPNumber (by omega) 1

@[simp] theorem W_zero : W 0 = 0 := monoAPNumber_zero_length (by omega)
@[simp] theorem W_one : W 1 = 1 := monoAPNumber_one_length 2

theorem le_W (k : ℕ) : k ≤ W k := le_monoAPNumber (by omega) k

/-- Root/power comparison is used only for positive indices; no assertion about
`1 / (0 : ℝ)` is silently made. Zero values of `f k` are allowed. -/
theorem le_root_iff_pow_le (f : ℕ → ℕ) {B : ℝ} {k : ℕ}
    (hB : 0 ≤ B) (hk : 0 < k) :
    B ≤ (f k : ℝ) ^ (1 / (k : ℝ)) ↔ B ^ k ≤ (f k : ℝ) := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos hB (Nat.cast_nonneg _) (by exact_mod_cast hk),
    Real.rpow_natCast]

/-- General root-limit equivalence, with real bases and natural powers. -/
theorem root_tendsto_atTop_iff_real_powers (f : ℕ → ℕ) :
    Tendsto (fun k => (f k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℝ, 1 < B → ∀ᶠ k in atTop, B ^ k ≤ (f k : ℝ) := by
  constructor
  · intro h B hB
    filter_upwards [(tendsto_atTop.mp h) B, eventually_gt_atTop 0] with k hroot hk
    exact (le_root_iff_pow_le f (by linarith) hk).mp hroot
  · intro h
    apply tendsto_atTop.mpr
    intro b
    have hB : (1 : ℝ) < max b 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    filter_upwards [h (max b 2) hB, eventually_gt_atTop 0] with k hpow hk
    exact (le_max_left b 2).trans ((le_root_iff_pow_le f (by linarith) hk).mpr hpow)

/-- It is exactly equivalent to test integer bases `B > 1`. -/
theorem root_tendsto_atTop_iff_nat_powers (f : ℕ → ℕ) :
    Tendsto (fun k => (f k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℕ, 1 < B → ∀ᶠ k in atTop, B ^ k ≤ f k := by
  rw [root_tendsto_atTop_iff_real_powers]
  constructor
  · intro h B hB
    have hB' : (1 : ℝ) < B := by exact_mod_cast hB
    filter_upwards [h B hB'] with k hk
    exact_mod_cast hk
  · intro h B hB
    obtain ⟨C, hC⟩ := exists_nat_gt B
    have hC' : 1 < C := by exact_mod_cast hB.trans hC
    filter_upwards [h C hC'] with k hk
    calc
      B ^ k ≤ (C : ℝ) ^ k := pow_le_pow_left₀ (by linarith) hC.le k
      _ ≤ (f k : ℝ) := by exact_mod_cast hk

/-- Exact logical negation: one fixed real base works at arbitrarily large indices. -/
theorem not_root_tendsto_atTop_iff_real_powers (f : ℕ → ℕ) :
    ¬ Tendsto (fun k => (f k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∃ B : ℝ, 1 < B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (f k : ℝ) < B ^ k := by
  rw [root_tendsto_atTop_iff_real_powers]
  simp only [eventually_atTop, not_forall, not_exists, not_le, exists_prop]

/-- The fixed base witnessing failure may even be taken to be a natural number. -/
theorem not_root_tendsto_atTop_iff_nat_powers (f : ℕ → ℕ) :
    ¬ Tendsto (fun k => (f k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∃ B : ℕ, 1 < B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ f k < B ^ k := by
  rw [root_tendsto_atTop_iff_nat_powers]
  simp only [eventually_atTop, not_forall, not_exists, not_le, exists_prop]

/-- The exact expression in Spec, without assuming either target theorem. -/
theorem W_root_limit_iff_real_powers :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop ↔
      ∀ B : ℝ, 1 < B → ∀ᶠ k in atTop, B ^ k ≤ (W k : ℝ) :=
  root_tendsto_atTop_iff_real_powers W

theorem W_root_limit_iff_nat_powers :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop ↔
      ∀ B : ℕ, 1 < B → ∀ᶠ k in atTop, B ^ k ≤ W k :=
  root_tendsto_atTop_iff_nat_powers W

theorem not_W_root_limit_iff_real_powers :
    ¬ atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop ↔
      ∃ B : ℝ, 1 < B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ (W k : ℝ) < B ^ k :=
  not_root_tendsto_atTop_iff_real_powers W

theorem not_W_root_limit_iff_nat_powers :
    ¬ atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop ↔
      ∃ B : ℕ, 1 < B ∧ ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ W k < B ^ k :=
  not_root_tendsto_atTop_iff_nat_powers W

/-- Avoidance of every cyclic AP with nonzero step. There is deliberately no
injectivity or order hypothesis: the sequence may revisit residues, even when the
additive order of `d` is smaller than `k`. -/
def AvoidsCyclicMonoAP {M r : ℕ} (c : ZMod M → Fin r) (k : ℕ) : Prop :=
  ∀ a d : ZMod M, d ≠ 0 →
    ¬ ∃ color : Fin r, ∀ i < k, c (a + i • d) = color

/-- Restriction of the periodic extension to the exact interval subtype in Spec. -/
def periodicColoring {M r : ℕ} (c : ZMod M → Fin r) (N : ℕ) :
    Finset.Icc 1 N → Fin r := fun x => c (x.val : ZMod M)

/-- Equivalent pointwise cyclic avoidance test for a nonempty progression. -/
theorem avoidsCyclicMonoAP_iff {M r k : ℕ} (c : ZMod M → Fin r) (hk : 0 < k) :
    AvoidsCyclicMonoAP c k ↔
      ∀ a d : ZMod M, d ≠ 0 → ∃ i < k, c (a + i • d) ≠ c a := by
  classical
  constructor
  · intro h a d hd
    by_contra! hmono
    exact h a d hd ⟨c a, hmono⟩
  · intro h a d hd ⟨color, hmono⟩
    obtain ⟨i, hi, hne⟩ := h a d hd
    have h0 : c a = color := by simpa using hmono 0 hk
    exact hne ((hmono i hi).trans h0.symm)

/-- Periodic extension of a cyclic countercoloring. An ordinary AP in this interval
would have `0 < d < M`, hence nonzero residue step. This is why the interval ends at
`(k-1)M`, not at `kM`. No assumption that the cyclic terms are distinct is used.

The proof is valid for all moduli; at `M=0` the interval is empty. -/
theorem periodic_countercoloring {M r k : ℕ} (hk : 2 ≤ k)
    (c : ZMod M → Fin r) (hfree : AvoidsCyclicMonoAP c k) :
    ¬ ContainsMonoAPofLength (periodicColoring c ((k - 1) * M)) k := by
  intro hap
  obtain ⟨color, a, d, ha, hd, hmono⟩ := (containsMonoAP_Icc_iff _).mp hap
  obtain ⟨hm, _⟩ := hmono (k - 1) (by omega)
  have hlast : a + (k - 1) * d ≤ (k - 1) * M := (Finset.mem_Icc.mp hm).2
  have hdM : d < M := by
    by_contra h
    have hmul : (k - 1) * M ≤ (k - 1) * d := Nat.mul_le_mul_left _ (by omega)
    omega
  have hd0 : (d : ZMod M) ≠ 0 := by
    intro hz
    have hdvd : M ∣ d := (ZMod.natCast_eq_zero_iff d M).mp hz
    have := Nat.le_of_dvd hd hdvd
    omega
  apply hfree (a : ZMod M) (d : ZMod M) hd0
  refine ⟨color, ?_⟩
  intro i hi
  obtain ⟨hm, hc⟩ := hmono i hi
  simpa [periodicColoring, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul] using hc

theorem periodic_lt_monoAPNumber {M r k : ℕ} (hk : 2 ≤ k)
    (c : ZMod M → Fin r) (hfree : AvoidsCyclicMonoAP c k) :
    (k - 1) * M < monoAPNumber r k :=
  countercoloring_lt_monoAPNumber _ (periodic_countercoloring hk c hfree)

/-- The requested binary periodic-extension lower bound. -/
theorem periodic_lt_W {M k : ℕ} (hk : 2 ≤ k)
    (c : ZMod M → Fin 2) (hfree : AvoidsCyclicMonoAP c k) :
    (k - 1) * M < W k := periodic_lt_monoAPNumber hk c hfree


/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  sorry

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
