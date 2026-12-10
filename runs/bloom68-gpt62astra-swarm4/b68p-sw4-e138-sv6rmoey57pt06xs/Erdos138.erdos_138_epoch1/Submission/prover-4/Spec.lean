import FormalConjecturesUtil
import Submission.TorusColoring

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

/-- A monochromatic indexed word with positive difference gives a set-based AP witness. -/
private theorem contains_of_word {N k r : ℕ} (C : Finset.Icc 1 N → Fin r)
    (c : Fin r) (v : Fin k → Finset.Icc 1 N) (a d : ℕ) (hd : 0 < d)
    (hv : ∀ i, (v i : ℕ) = a + (i : ℕ) * d) (hc : ∀ i, C (v i) = c) :
    ContainsMonoAPofLength C k := by
  use c, Set.range v
  constructor
  · refine ⟨a, d, ?_, ?_⟩
    · rw [← Set.range_comp]
      have hinj : Function.Injective (Subtype.val ∘ v) := by
        intro x y hxy
        simp only [Function.comp_apply, hv, Nat.add_left_cancel_iff] at hxy
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hxy)
      change ENat.card (Set.range (Subtype.val ∘ v)) = (k : ℕ∞)
      rw [← ENat.card_congr (Equiv.ofInjective _ hinj), ENat.card_eq_coe_fintype_card]
      simp
    · ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, ENat.natCast_lt_natCast.mpr i.isLt, by simp [hv]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨v ⟨i, ENat.natCast_lt_natCast.mp hi⟩, ⟨_, rfl⟩, by simp [hv]⟩
  · rintro _ ⟨i, rfl⟩
    exact hc i

/-- A Hales–Jewett line maps, by summing its letters, to an AP of positive difference. -/
private theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, inst, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let M := Fintype.card ι * k + 1
  refine ⟨M, ?_⟩
  intro C
  let F (v : ι → Fin k) : Finset.Icc 1 M := ⟨(∑ i, (v i : ℕ)) + 1, by
    rw [Finset.mem_Icc]
    constructor
    · omega
    · apply Nat.add_le_add_right
      calc
        _ ≤ ∑ _i : ι, k := Finset.sum_le_sum (fun i _ => (v i).isLt.le)
        _ = _ := by simp⟩
  obtain ⟨l, c, hc⟩ := hHJ (C ∘ F)
  let s : Finset ι := {i | l.idxFun i = none}
  have hd : 0 < s.card := Finset.card_pos.mpr ⟨l.proper.choose, by simp [s, l.proper.choose_spec]⟩
  let B := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  refine contains_of_word C c (F ∘ l) (B + 1) s.card hd (fun t => ?_) hc
  change (∑ i, (l t i : ℕ)) + 1 = B + 1 + t.val * s.card
  rw [← Finset.sum_add_sum_compl s]
  have h₁ : ∑ i ∈ s, (l t i : ℕ) = s.card * t.val := by
    calc
      _ = ∑ _i ∈ s, t.val := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [l.apply_none _ _ (by simpa [s] using hi)]
      _ = _ := by simp
  have h₂ : ∑ i ∈ sᶜ, (l t i : ℕ) = B := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : l.idxFun i ≠ none := by simpa [s] using hi
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp hi'
    simp [← hb]
  rw [h₁, h₂, Nat.mul_comm s.card]
  omega

/-- An AP guaranteed on `[1,M]` is still a witness on a larger interval. -/
private theorem guarantee_upward {r k M N : ℕ} (h : M ∈ monoAP_guarantee_set r k) (hle : M ≤ N) :
    N ∈ monoAP_guarantee_set r k := by
  intro C
  let e : Finset.Icc 1 M → Finset.Icc 1 N := fun x => ⟨x, Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp x.property).1, (Finset.mem_Icc.mp x.property).2.trans hle⟩⟩
  obtain ⟨c, ap, hap, hc⟩ := h (C ∘ e)
  refine ⟨c, e '' ap, ?_, ?_⟩
  · rwa [Set.image_image]
  · rintro x ⟨y, hy, rfl⟩
    exact hc y hy

private theorem lt_W_iff {k N : ℕ} : N < W k ↔
    ∃ C : Finset.Icc 1 N → Fin 2, ¬ ContainsMonoAPofLength C k := by
  have iff' : W k ≤ N ↔ N ∈ monoAP_guarantee_set 2 k :=
    ⟨guarantee_upward (Nat.sInf_mem (guarantee_nonempty 2 k)), Nat.sInf_le⟩
  rw [← not_le, iff']
  simp [monoAP_guarantee_set]

private theorem lt_normalized_of_pow_lt_W {b k : ℕ} (hk : 0 < k) (hW : b ^ k < W k) :
    (b : ℝ) < (W k : ℝ) ^ (1 / (k : ℝ)) := by
  calc
    (b : ℝ) = ((b : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
      rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg b) hk.ne']
    _ < _ := Real.rpow_lt_rpow (by positivity) (by exact_mod_cast hW) (by positivity)

/-- It suffices to avoid every indexed AP up to `b^k` eventually, for each integer base `b ≥ 2`. -/
theorem tendsto_W_of_eventually_no_monoAP :
    (∀ b : Nat, 2 ≤ b → ∀ᶠ k : Nat in Filter.atTop, ∃ f : Nat → Bool,
      ∀ p : Torus138.AP (b ^ k) k, ¬ ∃ v : Bool, ∀ t : Fin k, f (p.term t) = v) →
    atTop.Tendsto (fun k => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) atTop := by
  intro h
  apply tendsto_atTop.mpr
  intro x
  obtain ⟨b, hb⟩ := exists_nat_gt (max x 2)
  have hb2 : 2 ≤ b := by exact_mod_cast ((le_max_right x 2).trans_lt hb).le
  filter_upwards [h b hb2, eventually_ge_atTop 2] with k hcol hk
  obtain ⟨f, hf⟩ := hcol
  have hW := lt_W_iff.mpr (Torus138.exists_coloring_of_no_monoAP hk f hf)
  exact (le_max_left x 2).trans (hb.trans (lt_normalized_of_pow_lt_W (by omega) hW)).le

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact tendsto_W_of_eventually_no_monoAP Torus138.eventually_no_monoAP

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
