import FormalConjecturesUtil
import Submission.Arithmetic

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

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨A,hA⟩ := pow_unbounded_of_one_lt b (by norm_num : (1 : ℝ) < 2)
  have hb : b ≤ (2 : ℝ)^(A+1) := hA.le.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ A))
  filter_upwards [E138.coloring (Nat.succ_pos A), eventually_ge_atTop 2] with k h hk
  obtain ⟨f,hf⟩ := h
  have hw : W k ∈ monoAP_guarantee_set 2 k :=
    Nat.sInf_mem (s := monoAP_guarantee_set 2 k) (E138.finite_vdw k)
  have lower : 2^((A+1)*k) ≤ W k := by
    by_contra! hlt
    exact (hf.mono le_rfl hlt.le).no_mono hk (hw (fun x => f x.val))
  refine hb.trans ?_
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (by positivity : (0 : ℝ) < k), Real.rpow_natCast, ← pow_mul]
  exact_mod_cast lower

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
