import FormalConjecturesUtil
import Submission.LCCompile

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

/- The infimum in `W` is attained: one sufficiently high-dimensional Hales–Jewett cube
   maps to a bounded integer interval by sending a word to one plus its coordinate sum. -/
private theorem bridge_W_mem (k : ℕ) : W k ∈ monoAP_guarantee_set 2 k := by
  classical
  apply Nat.sInf_mem
  obtain ⟨ι, _, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N := 1 + Fintype.card ι * k
  let point (v : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => k)
        (fun i _ => (v i).isLt.le)) 1⟩⟩
  refine ⟨N, fun f => ?_⟩
  obtain ⟨l, c, hc⟩ := hHJ (fun v => f (point v))
  let fixed (i : ι) := ((l.idxFun i).map Fin.val).getD 0
  let wild (i : ι) : ℕ := if l.idxFun i = none then 1 else 0
  let a := 1 + ∑ i, fixed i
  let d := ∑ i, wild i
  have hd : 0 < d := by
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    obtain ⟨i, hi⟩ := l.proper
    exact ⟨i, Finset.mem_univ _, by simp [wild, hi]⟩
  have hcoord (t : Fin k) (i : ι) : (l t i).val = fixed i + t.val * wild i := by
    cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, h, fixed, wild]
  have hpoint (t : Fin k) : (point (l t)).val = a + t.val * d := by
    simp only [point, hcoord, a, d, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
  refine ⟨c, Set.range (fun t => point (l t)), ?_, fun _ ⟨t, ht⟩ => ht ▸ hc t⟩
  rw [← Set.range_comp']
  change (Set.range (fun t => (point (l t)).val)).IsAPOfLength k
  simp only [hpoint]
  refine ⟨a, d, ?_, ?_⟩
  · have inj : Function.Injective (fun t : Fin k => a + t.val * d) := fun _ _ h =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
    rw [← ENat.card_congr (Equiv.ofInjective _ inj)]
    simp
  · ext n
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, ENat.natCast_lt_natCast.mpr t.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, rfl⟩

/- Apply the minimum's guarantee to the same word restricted to `[1,W k]`. -/
private theorem bridge_lt_W {k N : ℕ} (hk : 2 ≤ k) {f : ℕ → Bool}
    (hf : ∀ a d, 0 < a → 0 < d → a + (k - 1) * d ≤ N →
      ∀ c : Bool, ∃ t : Fin k, f (a + t.val * d) = c) : N < W k := by
  by_contra! hWN
  obtain ⟨c, s, ⟨a, d, hcard, heq⟩, hcol⟩ :=
    bridge_W_mem k (fun x => finTwoEquiv.symm (f x.val))
  have hm (z : ℕ) : z ∈ Subtype.val '' s ↔ ∃ i < k, a + i * d = z := by rw [heq]; simp
  have hterm (i : ℕ) (hi : i < k) : a + i * d ∈ Finset.Icc 1 (W k) ∧
      f (a + i * d) = finTwoEquiv c := by
    obtain ⟨x, hx, hv⟩ := (hm _).2 ⟨i, hi, rfl⟩
    rw [← hv]
    exact ⟨x.property, finTwoEquiv.symm_apply_eq.mp (hcol x hx)⟩
  have hd : 0 < d := by
    by_contra! hz
    have : d = 0 := by omega
    have hs : Subtype.val '' s = {a} := by
      ext z
      simp [hm, this, show ∃ i, i < k from ⟨0, by omega⟩, eq_comm]
    rw [hs, ENat.card_coe_set_eq, Set.encard_singleton] at hcard
    have : 1 = k := by exact_mod_cast hcard
    omega
  have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (hterm 0 (by omega)).1).1
  have hend := (Finset.mem_Icc.mp (hterm (k - 1) (by omega)).1).2
  obtain ⟨t, ht⟩ := hf a d (by omega) hd (hend.trans hWN) (!(finTwoEquiv c))
  exact (Bool.eq_not_self _).mp ((hterm t.val t.isLt).2.symm.trans ht)

private theorem tendsto_W_of_avoidance
    (h : ∀ B : ℕ, 2 ≤ B → ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Bool,
      ∀ a d, 0 < a → 0 < d → a + (k - 1) * d ≤ B ^ k →
        ∀ c : Bool, ∃ t : Fin k, f (a + t.val * d) = c) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨B, hB⟩ := exists_nat_ge (max 2 x)
  have hB2 : 2 ≤ B := by exact_mod_cast (show (2 : ℝ) ≤ B from (le_max_left _ _).trans hB)
  filter_upwards [h B hB2, eventually_ge_atTop (2 : ℕ)] with k hk hk2
  obtain ⟨f, hf⟩ := hk
  refine ((le_max_right _ _).trans hB).trans (le_of_lt ?_)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by exact_mod_cast (show 0 < k by omega)), Real.rpow_natCast]
  exact_mod_cast bridge_lt_W hk2 hf

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact tendsto_W_of_avoidance LogCut.eventually_avoid

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
