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

open scoped Finset

/-- Build a monochromatic progression from its first term, step and common color. -/
private lemma hasMono_of_parameters {r k N a d : ℕ} {col : Finset.Icc 1 N → Fin r} {c : Fin r}
    (hd : 0 < d) (hm : ∀ i : Fin k, a + (i:ℕ) * d ∈ Finset.Icc 1 N)
    (hc : ∀ i : Fin k, col ⟨_, hm i⟩ = c) : ContainsMonoAPofLength col k := by
  let g (i : Fin k) : Finset.Icc 1 N := ⟨a + (i:ℕ) * d, hm i⟩
  refine ⟨c, Set.range g, ?_, ?_⟩
  · let f (i : Fin k) := a + (i:ℕ) * d
    have hinj : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd <| Nat.add_left_cancel hij
    have hset : ((·.1) '' Set.range g : Set ℕ) = Set.range f := by
      ext x; constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨g i, ⟨i, rfl⟩, rfl⟩
    change ((·.1) '' Set.range g : Set ℕ).IsAPOfLength (k : ℕ∞)
    rw [hset]
    refine ⟨a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.ofInjective f hinj)]
      simp [ENat.card_eq_coe_fintype_card]
    · ext x; constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩; exact hc i

private lemma hasMono_iff_parameters {r k N : ℕ} (hk : 2 ≤ k) (col : Finset.Icc 1 N → Fin r) :
    ContainsMonoAPofLength col k ↔
      ∃ (a d : ℕ) (c : Fin r), 0 < d ∧ ∃ hm : ∀ i : Fin k, a + (i:ℕ) * d ∈ Finset.Icc 1 N,
        ∀ i : Fin k, col ⟨_, hm i⟩ = c := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, s, ⟨a, d, hcard, hset⟩, hc⟩
    have hd : 0 < d := by
      by_contra! h
      obtain rfl : d = 0 := Nat.eq_zero_of_le_zero h
      have h' : ((·.1) '' s : Set ℕ) = {a} := by
        rw [hset]; ext x
        constructor
        · rintro ⟨n, _, rfl⟩; simp
        · rintro (rfl : x = a); exact ⟨0, ENat.natCast_lt_natCast.mpr (by omega), by simp⟩
      rw [h'] at hcard
      have : (1 : ℕ∞) = (k : ℕ∞) := by simpa [ENat.card_eq_coe_fintype_card] using hcard
      have : (1 : ℕ) = k := by exact_mod_cast this
      omega
    have hi (i : Fin k) : a + (i:ℕ) * d ∈ ((·.1) '' s : Set ℕ) := by
      rw [hset]; exact ⟨i, ENat.natCast_lt_natCast.mpr i.isLt, rfl⟩
    have hmem (i : Fin k) : a + (i:ℕ) * d ∈ Finset.Icc 1 N := by
      obtain ⟨m, _, h⟩ := hi i
      exact h ▸ m.property
    refine ⟨a, d, c, hd, hmem, fun i => ?_⟩
    obtain ⟨m, hm, h⟩ := hi i
    exact (show (⟨_, hmem i⟩ : Finset.Icc 1 N) = m from Subtype.ext h.symm) ▸ hc m hm
  · rintro ⟨_, _, c, hd, hm, hc⟩; exact hasMono_of_parameters hd hm hc

/-- Van der Waerden's theorem on `[1,N]`, obtained by summing the coordinates along a
monochromatic combinatorial line provided by the Hales-Jewett theorem. -/
private lemma guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let v (u : ι → Fin k) := 1 + ∑ i, (u i).val
  have hm (u : ι → Fin k) : v u ∈ Finset.Icc 1 N := by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.le_add_right .., Nat.add_le_add_left ?_ 1⟩
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
      (fun i => (u i).val) k (fun i _ => (u i).isLt.le)
  refine ⟨N, fun col => ?_⟩
  obtain ⟨l, c, h⟩ := hι fun u => col ⟨v u, hm u⟩
  let s := Finset.univ.filter (fun i => l.idxFun i = none)
  have hs : 0 < s.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simpa [s]⟩
  let a := 1 + ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hv (x : Fin k) : v (l x) = a + x.val * s.card := by
    rw [show v (l x) = 1 + ∑ i, (l x i).val from rfl, ← Finset.sum_add_sum_compl s]
    have h1 : (∑ i ∈ s, (l x i).val) = x.val * s.card := by
      calc
        _ = ∑ _i ∈ s, x.val := Finset.sum_congr rfl fun i hi => by
          rw [l.apply_none _ _ (Finset.mem_filter.mp hi).2]
        _ = _ := by simp [Nat.mul_comm]
    have h2 : (∑ i ∈ sᶜ, (l x i).val) = ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : l.idxFun i ≠ none := by simpa [s] using hi
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp hi'
      rw [l.apply_some hy.symm, ← hy]; simp
    dsimp only [a]; rw [h1, h2, Nat.add_comm (x.val * s.card), Nat.add_assoc]
  refine hasMono_of_parameters (c := c) hs (fun x => hv x ▸ hm (l x)) (fun x => ?_)
  exact (show (⟨_, hv x ▸ hm (l x)⟩ : Finset.Icc 1 N) = ⟨_, hm (l x)⟩ from
    Subtype.ext (hv x).symm) ▸ h x

private lemma guarantee_mono {r k n m : ℕ} (hk : 2 ≤ k) (hnm : n ≤ m)
    (hn : n ∈ monoAP_guarantee_set r k) : m ∈ monoAP_guarantee_set r k := by
  intro col
  let up (x : Finset.Icc 1 n) : Finset.Icc 1 m :=
    ⟨x, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.property).1,
      (Finset.mem_Icc.mp x.property).2.trans hnm⟩⟩
  obtain ⟨a, d, c, hd, hm, hc⟩ := (hasMono_iff_parameters hk _).mp (hn (col ∘ up))
  exact hasMono_of_parameters (c := c) hd (fun i => (up ⟨_, hm i⟩).property) hc

private lemma mem_guarantee_iff {r k n : ℕ} (hk : 2 ≤ k) :
    n ∈ monoAP_guarantee_set r k ↔ monoAPNumber r k ≤ n := by
  refine ⟨Nat.sInf_le, fun h => ?_⟩
  exact guarantee_mono hk h (Nat.sInf_mem (guarantee_nonempty r k))

private lemma count_lt_iff_avoiding {r k n : ℕ} (hk : 2 ≤ k) : n < monoAPNumber r k ↔
    ∃ col : Finset.Icc 1 n → Fin r, ¬ ContainsMonoAPofLength col k := by
  rw [← not_le, ← mem_guarantee_iff hk]
  exact Classical.not_forall

private lemma root_tendsto_iff (f : ℕ → ℕ) :
    Tendsto (fun k : ℕ => (f k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
      ∀ B : ℕ, ∀ᶠ k in atTop, B ^ k ≤ f k := by
  have aux (k : ℕ) (hk : 0 < k) (B : ℕ) :
      (B : ℝ) ≤ (f k : ℝ) ^ (1 / (k : ℝ)) ↔ B ^ k ≤ f k := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast]; exact_mod_cast Iff.rfl
  rw [tendsto_atTop]; constructor
  · intro h B; filter_upwards [eventually_gt_atTop (0:ℕ), h B] with k hk H
    exact (aux k hk B).mp H
  · intro h b; obtain ⟨B, hB⟩ := exists_nat_ge b
    filter_upwards [eventually_gt_atTop (0:ℕ), h B] with k hk H
    exact hB.trans <| (aux k hk B).mpr H

/-- Restricting a monochromatic progression to an initial segment shows monotonicity
of the van der Waerden number in the length. -/
private lemma W_mono_length {k l : ℕ} (hl : 2 ≤ l) (hkl : k ≤ l) : W k ≤ W l := by
  apply Nat.sInf_le
  intro col
  have hlmem : W l ∈ monoAP_guarantee_set 2 l := Nat.sInf_mem (guarantee_nonempty 2 l)
  obtain ⟨a, d, c, hd, hm, hc⟩ := (hasMono_iff_parameters hl col).mp (hlmem col)
  exact hasMono_of_parameters (a := a) (c := c) hd (fun i => hm (i.castLE hkl))
    (fun i => hc (i.castLE hkl))

/-- Translate a coloring of `[0,N)` to `[1,N]`. Every progression in the latter
interval then has both colors, so `N` is below the guarantee threshold. -/
private lemma count_lt_W_of_coloring {k N : ℕ} (hk : 2 ≤ k) (c : ℕ → Bool)
    (hc : ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a + i.val * d < N) →
      ∀ v : Bool, ∃ i : Fin k, c (a + i.val * d) = v) : N < W k := by
  let col (x : Finset.Icc 1 N) : Fin 2 := finTwoEquiv.symm (c (x.val - 1))
  refine (count_lt_iff_avoiding hk).2 ⟨col, fun hm => ?_⟩
  obtain ⟨a, d, e, hd, hx, he⟩ := (hasMono_iff_parameters hk col).mp hm
  have ha : 1 ≤ a := by
    have h := (Finset.mem_Icc.mp (hx ⟨0, by omega⟩)).1
    simpa using h
  have hshift (i : Fin k) : a - 1 + i.val * d = (a + i.val * d) - 1 := by omega
  have hbound (i : Fin k) : a - 1 + i.val * d < N := by
    have h := (Finset.mem_Icc.mp (hx i)).2
    omega
  obtain ⟨i, hi⟩ := hc (a - 1) d hd hbound (!(finTwoEquiv e))
  have heq := congrArg finTwoEquiv (he i)
  simp only [col, Equiv.apply_symm_apply] at heq
  rw [hshift, heq] at hi
  exact (Bool.not_eq_self _).mp hi.symm

/-- Bounds at lengths `t^20` suffice. With `t` the integer twentieth root of `k`,
we have `t^20 ≤ k < (t+1)^20 ≤ 2^20 * t^20` once `t ≥ 1`. The fixed factor
`2^20` can be absorbed in the arbitrary exponential rate `C`. -/
private lemma tendsto_root_of_pow20_bounds
    (h : ∀ C : ℕ, 0 < C → ∀ᶠ t : ℕ in atTop, 2^(C * Param.len t) < W (Param.len t)) :
    Tendsto (fun k : ℕ => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop := by
  apply (root_tendsto_iff W).2
  intro B
  let C := (B + 1) * 2^20
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp (h C hC)
  filter_upwards [eventually_ge_atTop ((max T 2)^20)] with k hk
  let t := Nat.nthRoot 20 k
  have ht : max T 2 ≤ t := (Nat.le_nthRoot_iff (by decide : 20 ≠ 0)).mpr hk
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ht
  have hlow : t^20 ≤ k := Nat.pow_nthRoot_le (.inl (by decide : 20 ≠ 0))
  have hhigh : k ≤ 2^20 * t^20 := calc
    k ≤ (t + 1)^20 := (Nat.lt_pow_nthRoot_add_one (by decide : 20 ≠ 0) k).le
    _ ≤ (2 * t)^20 := Nat.pow_le_pow_left (by omega) 20
    _ = _ := mul_pow _ _ _
  have hk2 : 2 ≤ k := ht2.trans ((Nat.le_self_pow (by decide : 20 ≠ 0) t).trans hlow)
  have hB : B ≤ 2^(B + 1) := (Nat.le_succ B).trans Nat.lt_two_pow_self.le
  calc
    B^k ≤ (2^(B + 1))^k := Nat.pow_le_pow_left hB _
    _ = 2^((B + 1) * k) := (pow_mul _ _ _).symm
    _ ≤ 2^(C * t^20) := Nat.pow_le_pow_right (by decide) (by
      dsimp only [C]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hhigh)
    _ ≤ W (t^20) := (hT t ((le_max_left _ _).trans ht)).le
    _ ≤ W k := W_mono_length hk2 hlow

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  apply tendsto_root_of_pow20_bounds
  intro C hC
  filter_upwards [Param.eventually_coloring C hC, eventually_ge_atTop 2] with t hc ht
  obtain ⟨c, hcol⟩ := hc
  rw [← Param.total_eq_pow]
  exact count_lt_W_of_coloring (ht.trans (Nat.le_self_pow (by decide : 20 ≠ 0) t)) c hcol

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
