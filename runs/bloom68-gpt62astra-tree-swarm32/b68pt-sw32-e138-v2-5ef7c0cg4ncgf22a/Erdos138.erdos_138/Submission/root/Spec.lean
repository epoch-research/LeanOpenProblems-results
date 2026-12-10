import FormalConjecturesUtil
import Submission.EConstruction
import Submission.EInterp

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

/- From interval colorings to the van der Waerden number.

We use the finite Hales–Jewett theorem to ensure that the guarantee set has
a least member, and read an arithmetic-progression witness at that member as
an ordinary progression with positive common difference. -/

open scoped BigOperators

private theorem mono_from_copy {N r k a d : ℕ} (col : Finset.Icc 1 N → Fin r)
    (p : Fin k → ↥(Finset.Icc 1 N)) (ha : ∀ i, (p i : ℕ) = a + i * d)
    (hd : 0 < d) (c : Fin r) (hc : ∀ i, col (p i) = c) :
    ContainsMonoAPofLength col k := by
  refine ⟨c, Set.range p, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [← Set.range_comp]
    change (Set.range (Subtype.val ∘ p)).encard = _
    rw [← Set.image_univ, Function.Injective.encard_image, Set.encard_univ]
    · simp
    · intro i j h
      change (p i : ℕ) = p j at h
      rw [ha, ha] at h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h))
  · ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq, nsmul_eq_mul,
      ENat.natCast_lt_natCast]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, i.isLt, (ha i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨p ⟨i, hi⟩, ⟨⟨i, hi⟩, rfl⟩, ha _⟩
  · rintro m ⟨i, rfl⟩
    exact hc i

private theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨I, fI, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card I * k
  let posn (v : I → Fin k) : ↥(Finset.Icc 1 N) := ⟨1 + ∑ i, (v i : ℕ), by
    rw [Finset.mem_Icc]
    refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
    exact (Finset.sum_le_sum (g := fun _ ↦ k) (fun i _ ↦ (v i).isLt.le)).trans_eq (by simp)⟩
  refine ⟨N, ?_⟩
  intro col
  obtain ⟨l, c, hl⟩ := H (col ∘ posn)
  let s : Finset I := Finset.univ.filter (fun i ↦ l.idxFun i = none)
  let b := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  have hd : 0 < s.card := Finset.card_pos.mpr ⟨l.proper.choose, Finset.mem_filter.mpr ⟨by simp, l.proper.choose_spec⟩⟩
  apply mono_from_copy col (posn ∘ l) (a := 1+b) (d := s.card) _ hd c hl
  intro j
  change 1 + ∑ i, (l j i : ℕ) = _
  rw [← Finset.sum_add_sum_compl s]
  have hS : ∑ i ∈ s, (l j i : ℕ) = s.card * j := by
    trans ∑ _i ∈ s, (j : ℕ)
    · apply Finset.sum_congr rfl
      intro i hi
      exact congrArg Fin.val (l.apply_none j i (Finset.mem_filter.mp hi).2)
    · simp
  have hC : ∑ i ∈ sᶜ, (l j i : ℕ) = b := by
    apply Finset.sum_congr rfl
    intro i hi
    have hh : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists.mp hh
    simp [← hv]
  rw [hC, hS, mul_comm s.card]
  ac_rfl

private theorem extract_copy {r N k : ℕ} (hk : 2 ≤ k) (col : ℕ → Fin r)
    (h : ContainsMonoAPofLength (M := ((Finset.Icc 1 N : Finset ℕ) : Set ℕ)) (fun m ↦ col m) k) :
    ∃ a d c, 1 ≤ a ∧ 0 < d ∧ ∀ i < k, a + i*d ≤ N ∧ col (a+i*d) = c := by
  rcases h with ⟨c, S, ⟨a, d, hsize, hset⟩, hC⟩
  have hm (i : ℕ) (hi : i < k) : ∃ y ∈ S, (y : ℕ) = a+i*d := by
    change (a+i*d) ∈ Subtype.val '' S
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨y, hy, hy0⟩ := hm 0 (by omega)
  simp only [zero_mul, add_zero] at hy0
  have ha : 1 ≤ a := hy0 ▸ (Finset.mem_Icc.mp y.2).1
  have hd : 0 < d := by
    by_contra! h
    have hz : d = 0 := by omega
    rw [hset, hz] at hsize
    have eq : {a + n • (0 : ℕ) | (n : ℕ) (_ : n < (k : ℕ∞))} = {a} := by
      ext x; simp only [smul_zero, add_zero, ENat.natCast_lt_natCast, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, he⟩ ↦ he.symm, fun he ↦ ⟨0, by omega, he.symm⟩⟩
    rw [eq] at hsize
    norm_num at hsize
    have : (1 : ℕ) = k := by exact_mod_cast hsize
    omega
  refine ⟨a, d, c, ha, hd, ?_⟩
  intro i hi
  obtain ⟨z, hz, hv⟩ := hm i hi
  rw [← hv]
  exact ⟨(Finset.mem_Icc.mp z.2).2, hC _ hz⟩

private theorem lt_W_of_coloring {k N : ℕ} (hk : 2 ≤ k) (col : ℕ → Fin 2)
    (h : ∀ a d c, 1 ≤ a → 0 < d →
      ¬ (∀ i < k, a+i*d ≤ N ∧ col (a+i*d) = c)) :
    N < W k := by
  classical
  have hW := Nat.sInf_mem (guarantee_nonempty 2 k)
  by_contra! hle
  have hcol := hW (fun m ↦ col m)
  obtain ⟨a, d, c, ha, hd, hap⟩ := extract_copy hk col hcol
  exact h a d c ha hd (fun i hi ↦ ⟨(hap i hi).1.trans hle, (hap i hi).2⟩)

private theorem growth_of_eventually_avoiding
    (h : ∀ b : ℕ, ∀ᶠ k : ℕ in atTop, ∃ col : ℕ → Fin 2,
      ∀ a d c, 1 ≤ a → 0 < d →
      ¬ (∀ i < k, a+i*d ≤ b^k ∧ col (a+i*d) = c)) :
    atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  refine tendsto_atTop.mpr ?_
  intro m
  obtain ⟨b : ℕ, hb⟩ := exists_nat_ge m
  filter_upwards [h b, eventually_ge_atTop 2] with k hcol hk
  obtain ⟨col, h⟩ := hcol
  have hbound : b^k < W k := lt_W_of_coloring hk col h
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  refine hb.trans ?_
  rw [← Real.rpow_le_rpow_iff (z := k) (by positivity) (by positivity) hkR, Real.rpow_natCast]
  rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hkR.ne', Real.rpow_one]
  exact_mod_cast hbound.le

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact growth_of_eventually_avoiding (E138.interpolate E138.dyadic_coloring)

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
