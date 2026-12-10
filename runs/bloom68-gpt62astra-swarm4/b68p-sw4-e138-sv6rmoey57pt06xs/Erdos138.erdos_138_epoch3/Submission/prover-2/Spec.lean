import FormalConjecturesUtil
import Submission.ShellBuild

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

/-- Package a sequence in the interval as the exact set-valued, cardinality-checked AP. -/
private theorem bridge_contains_of_indexed {k r N a d : ℕ} (hd : 0 < d)
    {C : Finset.Icc 1 N → Fin r} (f : Fin k → Finset.Icc 1 N) {c : Fin r}
    (hv : ∀ i, (f i).1 = a + i.val * d) (hc : ∀ i, C (f i) = c) :
    ContainsMonoAPofLength C k := by
  let v (i : Fin k) := a + i.val * d
  have hS : Subtype.val '' Set.range f = Set.range v := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hv)
  have hinj : Function.Injective v := by
    intro i j h
    exact Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel h))
  refine ⟨c, Set.range f, ?_, ?_⟩
  · change (Subtype.val '' Set.range f).IsAPOfLength k
    rw [hS]
    refine ⟨a, d, ?_, ?_⟩
    · rw [ENat.card_congr (Equiv.ofInjective v hinj).symm, ENat.card_eq_coe_fintype_card,
        Fintype.card_fin]
    · ext n
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hc i

/-- Finitary van der Waerden for the faithful interval predicate, via Hales–Jewett.
A word over `Fin k` is sent to one plus its sum of coordinates. -/
private theorem bridge_guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let enc (v : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr
    ⟨Nat.le_add_right 1 _, Nat.add_le_add_left (by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (v i).val) k
        (fun i _ => (v i).isLt.le)) 1⟩⟩
  refine ⟨N, fun C => ?_⟩
  obtain ⟨l, c, hl⟩ := hι (fun v => C (enc v))
  let b (i : ι) := ((l.idxFun i).map Fin.val).getD 0
  let e (i : ι) : ℕ := if l.idxFun i = none then 1 else 0
  have hd : 0 < ∑ i, e i := by
    obtain ⟨i, hi⟩ := l.proper
    exact lt_of_lt_of_le (show 0 < e i by simp [e, hi])
      (Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
  apply bridge_contains_of_indexed (a := 1 + ∑ i, b i) hd (fun t => enc (l t)) (hc := hl)
  intro t
  change 1 + ∑ i, ((l t) i).val = (1 + ∑ i, b i) + t.val * ∑ i, e i
  have hcoord (i : ι) : ((l t) i).val = b i + t.val * e i := by
    cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, b, e, h]
  simp_rw [hcoord]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]

/-- For `k ≥ 2`, the cardinality in the spec's AP predicate rules out step zero. -/
private theorem bridge_mono_extract {N k : ℕ} (hk : 2 ≤ k)
    {C : Finset.Icc 1 N → Fin 2} (H : ContainsMonoAPofLength C k) :
    ∃ (a d : ℕ) (c : Fin 2), 0 < d ∧ ∀ i : Fin k,
      ∃ x : Finset.Icc 1 N, x.val = SC138.point a d i ∧ C x = c := by
  rcases H with ⟨c, S, ⟨a, d, hc, hS⟩, hmono⟩
  have hd : d ≠ 0 := by
    rintro rfl
    have hsing : Subtype.val '' S = {a} := by
      rw [hS]
      ext x
      constructor
      · rintro ⟨i, _, rfl⟩; simp
      · rintro rfl
        exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega), by simp⟩
    rw [hsing] at hc
    suffices 1 = k by omega
    exact_mod_cast (by simpa using hc : (1 : ℕ∞) = ↑k)
  refine ⟨a, d, c, Nat.pos_of_ne_zero hd, fun i => ?_⟩
  have hi : SC138.point a d i ∈ Subtype.val '' S := by
    rw [hS]
    exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, rfl⟩
  obtain ⟨x, hx, hval⟩ := hi
  exact ⟨x, hval, hmono x hx⟩

/-- Every monochromatic `k`-AP in `[1,W k]` would have a monochromatic
`l`-point prefix. Test the window coloring at `W k` itself. -/
private theorem bridge_lt_W_of_windows {l M k : ℕ} (hk : 2 ≤ k) (hl : l ≤ k)
    (F : ℕ → Bool) (hF : ∀ a d : ℕ, SC138.Window l M a d →
      ∃ p q : Fin l, F (SC138.point a d p) ≠ F (SC138.point a d q)) :
    M < W k := by
  apply lt_of_not_ge
  intro hW
  let C (x : Finset.Icc 1 (W k)) : Fin 2 := finTwoEquiv.symm (F x.val)
  obtain ⟨a, d, c, hd, hap⟩ :=
    bridge_mono_extract hk ((Nat.sInf_mem (bridge_guarantee_nonempty 2 k)) C)
  have hprefix (i : Fin l) : SC138.point a d i ≤ M ∧ F (SC138.point a d i) = finTwoEquiv c := by
    obtain ⟨x, hx, hcol⟩ := hap (i.castLE hl)
    change x.val = SC138.point a d i at hx
    rw [← hx]
    exact ⟨(Finset.mem_Icc.mp x.property).2.trans hW, finTwoEquiv.symm_apply_eq.mp hcol⟩
  obtain ⟨p, q, hpq⟩ := hF a d ⟨hd, fun i => (hprefix i).1⟩
  exact hpq ((hprefix p).2.trans (hprefix q).2.symm)

/-- Cubic-window colorings for every base imply the all-length root limit. -/
theorem tendsto_root_of_cubic_window_colorings
    (hcolor : ∀ B : ℕ, 2 ≤ B → ∃ s : ℕ, 0 < s ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : ℕ → Bool, ∀ a d : ℕ,
        SC138.Window (s * n ^ 3) (B ^ (8 * (s * n ^ 3))) a d →
          ∃ p q : Fin (s * n ^ 3), F (SC138.point a d p) ≠ F (SC138.point a d q)) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨B, hb⟩ := exists_nat_ge (max b 2)
  have hB : 2 ≤ B := by exact_mod_cast ((le_max_right b 2).trans hb)
  obtain ⟨s, hs, hsub⟩ := hcolor B hB
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp hsub
  filter_upwards [SC138.cubic_cover hs n₀, eventually_ge_atTop (2 : ℕ)] with k hcover hk
  obtain ⟨n, hn, hlo, hhi⟩ := hcover
  obtain ⟨F, hF⟩ := h₀ n hn
  have hpow : B ^ k ≤ W k := (Nat.pow_le_pow_right (by omega : 0 < B) hhi.le).trans
    (bridge_lt_W_of_windows hk hlo F hF).le
  apply ((le_max_left b 2).trans hb).trans
  rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity)
    (Nat.cast_pos.mpr (by omega)), Real.rpow_natCast]
  exact_mod_cast hpow

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact tendsto_root_of_cubic_window_colorings SC138.cubic_window_colorings

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
