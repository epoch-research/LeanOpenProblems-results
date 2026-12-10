import FormalConjecturesUtil
import Submission.IntervalColoring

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

namespace PowerBridge
open Finset Filter

private theorem gof_affine {r N k a d : ℕ}
    {C : Finset.Icc 1 N → Fin r} {c : Fin r}
    (u : Fin k → Finset.Icc 1 N) (hd : 0 < d)
    (hu : ∀ i, (u i).val = a + (i : ℕ) * d) (hc : ∀ i, C (u i) = c) :
    ContainsMonoAPofLength C k := by
  classical
  refine ⟨c, Set.range u, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [← Set.range_comp]
    have hI : Function.Injective (Subtype.val ∘ u) := by
      intro i j h
      apply Fin.ext
      simpa [Function.comp_apply, hu, hd.ne'] using h
    calc ENat.card (Set.range (Subtype.val ∘ u)) = ENat.card (Fin k) :=
           ENat.card_congr (Equiv.ofInjective _ hI).symm
         _ = _ := by simp
  · ext x
    simp only [← Set.range_comp, Set.mem_range, Function.comp_apply, Set.mem_ofPred_eq, hu, nsmul_eq_mul]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by exact_mod_cast hi⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩; exact hc i

private theorem goodN (k : ℕ) : (monoAP_guarantee_set 2 k).Nonempty := by
  classical
  obtain ⟨ι, fi, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N := 1 + Fintype.card ι * k
  refine ⟨N, ?_⟩
  intro C
  let v (x : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (x i : ℕ), by
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    dsimp [N]
    gcongr
    calc ∑ i, (x i : ℕ) ≤ ∑ _ : ι, k := Finset.sum_le_sum fun i _ => (x i).isLt.le
         _ = _ := by simp⟩
  obtain ⟨l, c, hl⟩ := H (C ∘ v)
  let s : Finset ι := Finset.univ.filter (fun i => l.idxFun i = none)
  have hs : 0 < s.card := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [s,hi]⟩
  let t : ℕ := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  refine gof_affine (d := s.card) (a := 1 + t) (v ∘ l) hs ?_ hl
  intro j
  change 1 + ∑ i, (l j i : ℕ) = 1 + t + j.val * s.card
  rw [← Finset.sum_add_sum_compl s]
  have h1 : ∑ i ∈ s, (l j i : ℕ) = s.card * (j : ℕ) := by
    calc _ = ∑ _i ∈ s, (j : ℕ) := Finset.sum_congr rfl fun i hi => by
            simp [Combinatorics.Line.coe_apply, (Finset.mem_filter.mp hi).2]
         _ = _ := by simp
  have h2 : ∑ i ∈ sᶜ, (l j i : ℕ) = t := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp hin
    simp [Combinatorics.Line.coe_apply, ← hb]
  rw [h1,h2]; ring

private theorem of_numeric_no (p N' : ℕ) (hp : 0 < p) (HC : ∃ c : ℕ → Fin 2,
    ¬ ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + p*d ≤ N' ∧ ∀ j ≤ p, c (a + j*d) = c a) :
    N' < W (p+1) := by
  classical
  obtain ⟨c,hc⟩ := HC
  by_contra! hN
  let N := W (p+1)
  have hW : N ∈ monoAP_guarantee_set 2 (p+1) := Nat.sInf_mem (goodN _)
  obtain ⟨b,T,⟨a,d,hcard,hT⟩,hmono⟩ := hW (fun x => c x.val)
  have hj (j : ℕ) (hjk : j ≤ p) : a + j*d ∈ Icc 1 N ∧ c (a+j*d) = b := by
    have him : a + j*d ∈ (fun x : Icc 1 N ↦ x.val) '' T := by
      erw [hT]
      exact ⟨j, ENat.natCast_lt_natCast.mpr (Nat.lt_succ_of_le hjk), rfl⟩
    rcases him with ⟨m, hm, hmval⟩
    rw [← hmval]
    exact ⟨m.property, hmono _ hm⟩
  have hd : 0 < d := by
    by_contra! hz
    have he : d = 0 := by omega
    subst d
    have heq : (fun x : Icc 1 N ↦ x.val) '' T = {a} := by
      erw [hT]
      ext x
      simp [eq_comm]
      intro _; exact ⟨0, by exact_mod_cast Nat.succ_pos p⟩
    erw [heq] at hcard
    have hk1 : 1 = p+1 := by exact_mod_cast (show (1 : ℕ∞) = ↑(p+1) by simpa using hcard)
    omega
  have hzero := hj 0 (Nat.zero_le p)
  simp only [zero_mul, add_zero, mem_Icc] at hzero
  exact hc ⟨a, d, hzero.1.1, hd, (mem_Icc.mp (hj p le_rfl).1).2.trans hN,
    fun j hjk => (hj _ hjk).2.trans hzero.2.symm⟩

/-- Binary colour of `[0,N)` extended to a total function. Only values below `N` matter. -/
def Avoids (C : ℕ → Bool) (N k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a + (k-1)*d < N → ¬ ∀ j < k, C (a+j*d) = C a

lemma lt_W_of_avoids {N k : ℕ} (hk : 2 ≤ k) {C : ℕ → Bool} (hc : Avoids C N k) : N < W k := by
  cases k with
  | zero => omega
  | succ p =>
    let B : ℕ → Fin 2 := fun n => if C (n-1) then 1 else 0
    refine of_numeric_no p N (by omega) ⟨B, ?_⟩
    rintro ⟨a,d,ha,hd,hfit,hm⟩
    apply hc (a-1) d hd (by simpa using (show a-1+p*d<N by omega))
    intro i hi
    have hh := hm i (by omega)
    have he : a+i*d-1 = a-1+i*d := by omega
    simp only [B,he] at hh
    cases h : C (a-1+i*d) <;> cases h' : C (a-1) <;> simp_all

/-- Discrete interpolation between adjacent perfect `e`th powers: their ratio is at most `2^e`
starting at `t≥1`. This constant loss in the exponential base is harmless. -/
lemma interpolate {e : ℕ} (he : 0 < e)
    (h : ∀ D : ℕ, 0 < D → ∀ᶠ t : ℕ in atTop, ∃ C : ℕ → Bool,
      Avoids C (2^(D*t^e)) (t^e)) (A : ℕ) :
    ∀ᶠ k : ℕ in atTop, A^k < W k := by
  let D := (A+1)*2^e
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h D (by dsimp [D]; positivity))
  let T := max 2 t₀
  filter_upwards [eventually_ge_atTop (T^e)] with k hk
  have hT : 2 ≤ T := le_max_left ..
  have hex : ∃ n : ℕ, k < n^e :=
    ⟨k+1, (Nat.lt_succ_self k).trans_le (le_self_pow₀ (by omega : 1 ≤ k+1) he.ne')⟩
  obtain ⟨t, ht, hts⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun n => k < n^e) (by simp [zero_pow he.ne']) hex
  have hTt : T ≤ t := by
    by_contra! hsmall
    exact (Nat.pow_le_pow_left hsmall e).not_gt (hk.trans_lt hts)
  have ht2 : 2 ≤ t := hT.trans hTt
  have hte : t^e ≤ k := not_lt.mp ht
  have hk2 : 2 ≤ k := ht2.trans ((le_self_pow₀ (by omega : 1 ≤ t) he.ne').trans hte)
  have hr : k ≤ 2^e * t^e := (le_of_lt hts).trans (by
    rw [←mul_pow]; exact Nat.pow_le_pow_left (by omega) _)
  have hsize : A^k ≤ 2^(D*t^e) :=
    calc A^k ≤ (2^(A+1))^k := Nat.pow_le_pow_left (Nat.le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) _
         _ = 2^((A+1)*k) := pow_mul .. |>.symm
         _ ≤ _ := by dsimp [D]; rw [Nat.mul_assoc]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)
  obtain ⟨C,hC⟩ := ht₀ t ((le_max_right _ _).trans hTt)
  apply lt_W_of_avoids hk2 (C := C)
  intro a d hd hfit hm
  have hfit' : a+(t^e-1)*d < 2^(D*t^e) := lt_of_le_of_lt (Nat.add_le_add_left
    (Nat.mul_le_mul_right d (Nat.sub_le_sub_right hte 1)) _) (hfit.trans_le hsize)
  exact hC a d hd hfit' fun j hj => hm _ (hj.trans_le hte)

/-- Sufficient positive conjecture criterion along any fixed power subsequence of lengths. -/
theorem tendsto_of_powers {e : ℕ} (he : 0 < e)
    (h : ∀ D : ℕ, 0 < D → ∀ᶠ t : ℕ in atTop, ∃ C : ℕ → Bool,
      Avoids C (2^(D*t^e)) (t^e)) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1/(k:ℝ))) atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨A,hA⟩ := exists_nat_ge x
  filter_upwards [interpolate he h A, eventually_gt_atTop 0] with k hk hk'
  apply hA.trans (le_of_lt ?_)
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hk'),
    Real.rpow_natCast]
  exact_mod_cast hk

end PowerBridge

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact PowerBridge.tendsto_of_powers (e := 15) (by decide) (fun D _ => IntervalColoring.powerInput D)

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
