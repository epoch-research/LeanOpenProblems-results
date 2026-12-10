import FormalConjecturesUtil
import Submission.Assemble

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

/-- A monochromatic, positively stepped, indexed progression supplies the set-based witness. -/
theorem ofFinWitnesses {κ : Type} [Finite κ] {S : Set ℕ} {C : S → κ}
    {k a d : ℕ} (hd : 0 < d) (v : Fin k → S)
    (hv : ∀ j, (v j).val = a + (j.val * d)) (c : κ)
    (hc : ∀ j, C (v j) = c) : ContainsMonoAPofLength C k := by
  classical
  refine ⟨c, Set.range v, ⟨a, d, ?_⟩, ?_⟩
  · rw [← Set.range_comp]
    have hr : (Subtype.val ∘ v) = (fun j : Fin k ↦ a + j.val * d) := by
      funext j; exact hv j
    rw [hr]
    constructor
    · have hj : Function.Injective (fun j : Fin k ↦ a + j.val * d) := by
        intro i j h
        apply Fin.ext
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
      change (Set.range _).encard = _
      rw [← Set.image_univ, hj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
      simp
    · ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by exact_mod_cast hi⟩, by simp⟩
  · rintro x ⟨j, rfl⟩
    exact hc j

/-- The finite Hales–Jewett theorem supplies an upper witness for van der Waerden's infimum. -/
theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let v (w : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ i, (w i).val, Finset.mem_Icc.mpr ⟨by omega, by
      change 1 + ∑ i, (w i).val ≤ 1 + Fintype.card ι * k
      gcongr
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (w i).isLt.le)⟩⟩
  refine ⟨N, ?_⟩
  intro C
  obtain ⟨l, c, h⟩ := hι (C ∘ v)
  let s := Finset.univ.filter (fun i ↦ l.idxFun i = none)
  have hd : 0 < s.card := Finset.card_pos.mpr
    ⟨l.proper.choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.proper.choose_spec⟩⟩
  let b := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  apply ofFinWitnesses (a := 1 + b) hd (fun j ↦ v (l j)) _ c h
  intro j
  change 1 + ∑ i, (l j i).val = 1 + b + j.val * s.card
  rw [← Finset.sum_add_sum_compl s]
  have hs : ∑ i ∈ s, (l j i).val = j.val * s.card := by
    calc
      _ = ∑ _i ∈ s, j.val := by
        apply Finset.sum_congr rfl; intro i hi
        rw [l.apply_none j i (Finset.mem_filter.mp hi).2]
      _ = _ := by simp [mul_comm]
  have hb : ∑ i ∈ sᶜ, (l j i).val = b := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : l.idxFun i ≠ none := by
      intro he
      exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists.mp hne
    rw [l.apply_some hz.symm, ← hz]
    simp
  omega

theorem guarantee_upward {r k n N : ℕ} (hn : n ∈ monoAP_guarantee_set r k) (hN : n ≤ N) :
    N ∈ monoAP_guarantee_set r k := by
  intro C
  let e (i : Finset.Icc 1 n) : Finset.Icc 1 N :=
    ⟨i.val, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.property).1,
      (Finset.mem_Icc.mp i.property).2.trans hN⟩⟩
  obtain ⟨c, ap, h1, h2⟩ := hn (C ∘ e)
  refine ⟨c, e '' ap, ?_, ?_⟩
  · rw [Set.image_image]
    exact h1
  · rintro _ ⟨i, hi, rfl⟩; exact h2 i hi

theorem lt_monoAPNumber_iff {r k N : ℕ} : N < monoAPNumber r k ↔
    ∃ C : Finset.Icc 1 N → Fin r, ¬ ContainsMonoAPofLength C k := by
  classical
  rw [← not_le]
  constructor
  · contrapose!
    intro h
    exact csInf_le' h
  · rintro ⟨C, h⟩ hle
    exact h (guarantee_upward (csInf_mem (guarantee_nonempty r k)) hle C)

theorem tendstoW_iff_colorings : Tendsto (fun k : ℕ ↦ (W k : ℝ) ^ (1/(k : ℝ))) atTop atTop ↔
    ∀ b : ℕ, ∀ᶠ k in atTop, ∃ C : Finset.Icc 1 (b^k) → Fin 2, ¬ ContainsMonoAPofLength C k := by
  have key {b k : ℕ} (hk : 0 < k) : (b : ℝ) < (W k : ℝ) ^ (1 / (k : ℝ)) ↔ b^k < W k := by
    rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hk),
      Real.rpow_natCast]
    norm_cast
  constructor
  · intro h b
    filter_upwards [h.eventually_gt_atTop (b : ℝ), eventually_gt_atTop (0 : ℕ)] with k h1 h2
    exact lt_monoAPNumber_iff.mp ((key h2).mp h1)
  · intro h
    rw [tendsto_atTop]
    intro B
    obtain ⟨b, hb⟩ := exists_nat_gt B
    filter_upwards [h b, eventually_gt_atTop (0 : ℕ)] with k h1 h2
    exact hb.le.trans ((key h2).mpr (lt_monoAPNumber_iff.mpr h1)).le

/-- A monochromatic set-based progression of length at least two has positive step. -/
theorem finWitnesses_of_mono {κ : Type} [Finite κ] {S : Set ℕ} {k : ℕ}
    {C : S → κ} (h : ContainsMonoAPofLength C k) (hk : 2 ≤ k) :
    ∃ a d : ℕ, ∃ c : κ, 0 < d ∧ ∀ j < k, ∃ x : S, x.val = a + j * d ∧ C x = c := by
  rcases h with ⟨c, t, ⟨a, d, hcard, ht⟩, h⟩
  refine ⟨a, d, c, ?_, ?_⟩
  · by_contra! hd
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    rw [hd0] at ht
    have heq : Subtype.val '' t = {a} := by
      rw [ht]; ext x; constructor
      · rintro ⟨n, _, rfl⟩; simp
      · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp⟩
    rw [heq] at hcard
    change ({a} : Set ℕ).encard = (k : ℕ∞) at hcard
    rw [Set.encard_singleton] at hcard
    have : (1 : ℕ) = k := by exact_mod_cast hcard
    omega
  · intro j hj
    have : a + j * d ∈ Subtype.val '' t := by
      rw [ht]; exact ⟨j, by exact_mod_cast hj, by simp⟩
    obtain ⟨x, hx, h2⟩ := this
    exact ⟨x, h2, h x hx⟩

/-- Shift `[1, N]` to `[0, N)` and truncate any length-`k` witness to length `l`. -/
private theorem restrict_zero_based_coloring {l k N M : ℕ} (hk : 2 ≤ k) (hlk : l ≤ k)
    (hNM : N ≤ M) (C : ℕ → Fin 2)
    (hC : ∀ a d : ℕ, 0 < d → a + (l - 1) * d < M →
      ∀ t : Fin 2, ¬ ∀ j : Fin l, C (a + j.val * d) = t) :
    ∃ c : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength c k := by
  refine ⟨fun x ↦ C (x.val - 1), ?_⟩
  intro h
  obtain ⟨a, d, t, hd, hrun⟩ := finWitnesses_of_mono h hk
  have ha : 1 ≤ a := by
    obtain ⟨x, hx, _⟩ := hrun 0 (by omega)
    simpa [hx] using (Finset.mem_Icc.mp x.property).1
  have hlast : a + (l - 1) * d ≤ N := by
    obtain ⟨x, hx, _⟩ := hrun (l - 1) (by omega)
    simpa only [hx] using (Finset.mem_Icc.mp x.property).2
  apply hC (a - 1) d hd (by omega) t
  intro j
  obtain ⟨x, hx, hc⟩ := hrun j.val (j.isLt.trans_le hlk)
  change C (x.val - 1) = t at hc
  have hx' : x.val - 1 = a - 1 + j.val * d := by omega
  rwa [← hx']

/-- Bracket an arbitrary `k ≥ s^30` by consecutive thirtieth powers, with root at least `s`. -/
private theorem pow30_bracket {s k : ℕ} (hs : s ^ 30 ≤ k) :
    ∃ n : ℕ, s ≤ n ∧ n ^ 30 ≤ k ∧ k < (n + 1) ^ 30 := by
  let n := Nat.findGreatest (fun i => i ^ 30 ≤ k) k
  have hsk : s ≤ k := (Nat.le_self_pow (by decide) s).trans hs
  refine ⟨n, Nat.le_findGreatest (P := fun i => i ^ 30 ≤ k) hsk hs,
    Nat.findGreatest_spec (P := fun i => i ^ 30 ≤ k) hsk hs, ?_⟩
  by_contra! hsmall
  have hnk : n + 1 ≤ k := (Nat.le_self_pow (by decide) (n + 1)).trans hsmall
  exact Nat.findGreatest_is_greatest (P := fun i => i ^ 30 ≤ k) (show n < n + 1 by omega) hnk hsmall

/-- Colorings at lengths `n^30` for every base `b ≥ 2` suffice for the full root limit. -/
theorem tendsto_W_of_pow30_colorings
    (h : ∀ b : ℕ, 2 ≤ b → ∀ᶠ n : ℕ in atTop, ∃ C : ℕ → Fin 2, ∀ a d : ℕ,
      0 < d → a + (n ^ 30 - 1) * d < b ^ (n ^ 30) →
      ∀ t : Fin 2, ¬ ∀ j : Fin (n ^ 30), C (a + j.val * d) = t) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  apply tendstoW_iff_colorings.mpr
  intro b
  let B := max b 2
  have hB : 2 ≤ B := Nat.le_max_right _ _
  have hbB : b ≤ B := Nat.le_max_left _ _
  have hbase : 2 ≤ B ^ (2 ^ 30) := hB.trans (Nat.le_self_pow (by decide) B)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (h (B ^ (2 ^ 30)) hbase)
  filter_upwards [eventually_ge_atTop ((max m 2) ^ 30)] with k hk
  obtain ⟨n, hmn, hlk, hnext⟩ := pow30_bracket hk
  have hn : 2 ≤ n := (Nat.le_max_right m 2).trans hmn
  have hratio : k ≤ 2 ^ 30 * n ^ 30 := calc
    k ≤ (n + 1) ^ 30 := hnext.le
    _ ≤ (2 * n) ^ 30 := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ 30 * n ^ 30 := mul_pow _ _ _
  have hsize : b ^ k ≤ (B ^ (2 ^ 30)) ^ (n ^ 30) := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_left hbB k).trans (Nat.pow_le_pow_right (by omega) hratio)
  obtain ⟨C, hC⟩ := hm n ((Nat.le_max_left m 2).trans hmn)
  exact restrict_zero_based_coloring (hn.trans ((Nat.le_self_pow (by decide) n).trans hlk))
    hlk hsize C hC

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact tendsto_W_of_pow30_colorings AP138.eventual_color

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
