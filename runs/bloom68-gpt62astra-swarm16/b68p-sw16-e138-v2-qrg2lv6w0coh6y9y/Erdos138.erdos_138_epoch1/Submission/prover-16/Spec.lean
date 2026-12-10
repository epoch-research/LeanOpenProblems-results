import FormalConjecturesUtil
import Submission.MainProof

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

-- Insert this code in Erdos138 after the W abbreviation, before the conjecture.
open scoped BigOperators

def Pattern (f : ℕ → Fin 2) (n k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∃ c : Fin 2,
    ∀ i : Fin k, a + i.val * d ≤ n ∧ f (a + i.val * d) = c

private theorem contains_of_list {n k a d : ℕ} (hpos : 0 < d)
    (p : Fin k → Finset.Icc 1 n) (hp : ∀ i : Fin k, (p i).val = a + i.val * d)
    (f : Finset.Icc 1 n → Fin 2) (c : Fin 2) (hc : ∀ i, f (p i) = c) :
    ContainsMonoAPofLength f k := by
  classical
  let g : Fin k → ℕ := fun i => a + i.val * d
  have inj : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hij)
  suffices h : (Set.range g).IsAPOfLength k by
    use c, Set.range p
    constructor
    · rw [← Set.range_comp']
      simpa only [hp] using h
    · rintro m ⟨i, rfl⟩; exact hc i
  refine ⟨a, d, ?_, ?_⟩
  · rw [← ENat.card_congr (Equiv.ofInjective _ inj)]
    simp
  · ext z
    simp only [Set.mem_range, Set.mem_ofPred_eq, ENat.natCast_lt_natCast, nsmul_eq_mul]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i,hi⟩, he⟩⟩

private theorem guarantee_nonempty (k : ℕ) : (monoAP_guarantee_set 2 k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin 2)
  let N := 1 + Fintype.card ι * k
  refine ⟨N, fun f => ?_⟩
  let rep (v : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨by omega,
    Nat.add_le_add_left (by grw [Finset.sum_le_sum (g := fun _ : ι => k) (fun i _ => (v i).isLt.le)]; simp) 1⟩⟩
  obtain ⟨l, c, hc⟩ := hι (fun v => f (rep v))
  let s : Finset ι := Finset.univ.filter fun i => l.idxFun i = none
  let b := 1 + ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  apply contains_of_list (a := b) (d := s.card) _ (fun x => rep (l x)) _ _ c hc
  · exact Finset.card_pos.mpr ⟨l.proper.choose, by simpa [s] using l.proper.choose_spec⟩
  · intro x
    change 1 + ∑ i, (l x i).val = (1 + _) + x.val * s.card
    rw [← Finset.sum_add_sum_compl s]
    have hs : ∑ i ∈ s, (l x i).val = s.card * x.val := by
      exact Finset.sum_const_nat (fun i hi => congrArg Fin.val (l.apply_none x i (Finset.mem_filter.mp hi).2))
    have ht : ∑ i ∈ sᶜ, (l x i).val = ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists.mp (by simpa [s] using hi : l.idxFun i ≠ none)
      simp [← hv]
    rw [hs,ht]; ring

private theorem guarantee_iff_pattern {n k : ℕ} (h2 : 2 ≤ k) :
    n ∈ monoAP_guarantee_set 2 k ↔ ∀ f, Pattern f n k := by
  classical
  constructor
  · intro h f
    obtain ⟨c, ap, ⟨a, d, hcard, heq⟩, hcolor⟩ := h (fun i => f i.val)
    have hm (i : Fin k) : ∃ m ∈ ap, m.val = a + i.val * d := by
      change a + i.val * d ∈ (fun x => x.val) '' ap
      rw [heq]
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
    obtain ⟨m,_,hm0⟩ := hm ⟨0, by omega⟩
    have ham : m.val = a := by simpa using hm0
    have hd : 0 < d := by
      by_contra! hd
      have hd : d = 0 := by omega
      subst d
      have ht : (fun i => i.val) '' ap = {a} := by
        rw [heq]; ext z; constructor
        · rintro ⟨i, _, rfl⟩; simp
        · rintro (rfl : z = a)
          exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
      rw [ht] at hcard
      simp at hcard
      have : 1 = k := by exact_mod_cast hcard
      omega
    refine ⟨a, d, ham ▸ (Finset.mem_Icc.mp m.property).1, hd, c, ?_⟩
    intro i
    obtain ⟨m,hm,he⟩ := hm i
    exact he ▸ ⟨(Finset.mem_Icc.mp m.property).2,hcolor _ hm⟩
  · intro h f
    let g : ℕ → Fin 2 := fun i => if hi : i ∈ Finset.Icc 1 n then f ⟨i,hi⟩ else 0
    obtain ⟨a, d, ha, hd, c, hc⟩ := h g
    let p (i : Fin k) : Finset.Icc 1 n := ⟨a + i.val * d, Finset.mem_Icc.mpr ⟨by omega,(hc i).1⟩⟩
    refine contains_of_list hd p (fun _ => rfl) f c (fun i => ?_)
    have hmem : a + i.val * d ∈ Finset.Icc 1 n := (p i).property
    simpa only [g, dif_pos hmem, p] using (hc i).2

theorem lt_W_iff_no_pattern {n k : ℕ} (h2 : 2 ≤ k) :
    n < W k ↔ ∃ f : ℕ → Fin 2, ¬ Pattern f n k := by
  constructor
  · intro h
    by_contra! hall
    exact (Nat.not_le_of_gt h) (Nat.sInf_le ((guarantee_iff_pattern h2).mpr hall))
  · rintro ⟨f, hf⟩
    by_contra! h
    obtain ⟨a,d,ha,hd,c,hc⟩ := (guarantee_iff_pattern h2).mp (Nat.sInf_mem (guarantee_nonempty k)) f
    exact hf ⟨a,d,ha,hd,c,fun i => ⟨(hc i).1.trans h,(hc i).2⟩⟩

theorem root_limit_iff_no_pattern :
    (atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop) ↔
      ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, ∃ f : ℕ → Fin 2, ¬ Pattern f (b^k) k := by
  have rpow_eq {b k : ℕ} (hk : 0 < k) : ((b ^ k : ℕ) : ℝ) ^ (1 / (k : ℝ)) = (b : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  constructor
  · intro h b
    filter_upwards [(tendsto_atTop.mp h) (b+1), eventually_ge_atTop 2] with k hk h2
    apply (lt_W_iff_no_pattern h2).mp
    have hlt : ((b ^ k : ℕ) : ℝ) ^ (1 / (k : ℝ)) < (W k : ℝ) ^ (1 / (k : ℝ)) := by
      rw [rpow_eq (by omega)]; linarith
    exact_mod_cast (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by positivity)).mp hlt
  · intro h
    apply tendsto_atTop.mpr
    intro m
    obtain ⟨b,hb⟩ := exists_nat_ge m
    filter_upwards [h b, eventually_ge_atTop 2] with k hk h2
    have hlt := (lt_W_iff_no_pattern h2).mpr hk
    apply hb.trans
    rw [← rpow_eq (b := b) (k := k) (by omega)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) (by positivity)

theorem root_limit_of_power_words {s : ℕ} (hs : 0 < s)
    (h : ∀ b : ℕ, 0 < b → ∀ᶠ n : ℕ in atTop,
      ∃ N : ℕ, b^((n+1)^s) < N ∧ ∃ f : ℕ → Bool,
        ∀ a d : ℕ, 0 < d → a+(n^s-1)*d < N →
          ¬ ∃ c : Bool, ∀ t : Fin (n^s), f (a+t.val*d) = c) :
    atTop.Tendsto (fun k => (W k : ℝ) ^ (1/(k:ℝ))) atTop := by
  apply root_limit_iff_no_pattern.mpr
  intro b
  rcases Nat.eq_zero_or_pos b with rfl|hb
  · filter_upwards [eventually_ge_atTop 1] with k hk
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨a,d,ha,hd,c,hc⟩
    have ha' := (hc ⟨0,by omega⟩).1
    simp [Nat.ne_zero_of_lt hk] at ha'
    omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h b hb)
  filter_upwards [eventually_ge_atTop ((M+1)^s)] with K hK
  let n := Nat.nthRoot s K
  have hMn : M+1 ≤ n := (Nat.le_nthRoot_iff hs.ne').2 hK
  have hn : 1 ≤ n := by omega
  have hpos : 0 < n^s := by positivity
  have hk : n^s ≤ K := Nat.pow_nthRoot_le (.inl hs.ne')
  have hk' : K < (n+1)^s := Nat.lt_pow_nthRoot_add_one hs.ne' _
  obtain ⟨N,hlen,f,hf⟩ := hM n (by omega)
  have hlen' : b^K < N := lt_of_le_of_lt (Nat.pow_le_pow_right hb hk'.le) hlen
  refine ⟨finTwoEquiv.symm ∘ f, ?_⟩
  rintro ⟨a,d,ha,hd,c,hc⟩
  apply hf a d hd
  · exact Nat.lt_of_le_of_lt (hc ⟨n^s-1,by omega⟩).1 hlen'
  · exact ⟨finTwoEquiv c, fun t => by
      have hh := congrArg finTwoEquiv (hc (t.castLE hk)).2
      simpa [Function.comp_def] using hh⟩

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact root_limit_of_power_words (s := 13) (by decide) (fun b _ => MainProof.words b)

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
