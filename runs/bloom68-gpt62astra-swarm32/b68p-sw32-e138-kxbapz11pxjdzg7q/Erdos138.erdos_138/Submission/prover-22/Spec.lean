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

private theorem mono_of_points {r N k a d : ℕ} (hd : 0 < d)
    (χ : Finset.Icc 1 N → Fin r) (v : Fin k → Finset.Icc 1 N) (c : Fin r)
    (hv : ∀ j, (v j).val = a+j.val*d) (hc : ∀ j, χ (v j) = c) :
    ContainsMonoAPofLength χ k := by
  classical
  refine ⟨c, Set.range v, ?_, ?_⟩
  · have eqrange : (fun x : Finset.Icc 1 N => x.val) '' Set.range v =
        Set.range (fun j : Fin k => a+j.val*d) := by
      ext x
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j, (hv j).symm⟩
      · rintro ⟨j, rfl⟩; exact ⟨v j, ⟨j,rfl⟩, hv j⟩
    change ((fun x : Finset.Icc 1 N => x.val) '' _).IsAPOfLength _
    rw [eqrange]
    refine ⟨a,d,?_,?_⟩
    · have hinj : Function.Injective (fun j : Fin k => a+j.val*d) := by
        intro j j' e
        exact Fin.ext (Nat.mul_right_cancel hd (Nat.add_left_cancel e))
      rw [← ENat.card_congr (Equiv.ofInjective _ hinj)]
      simp
    · ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨j.val, by exact_mod_cast j.isLt, by simp⟩
      · rintro ⟨j,hj,rfl⟩
        exact ⟨⟨j, by exact_mod_cast hj⟩, by simp⟩
  · rintro _ ⟨j,rfl⟩; exact hc j

theorem guarantee_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, inst, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let toNum (w : ι → Fin k) : Finset.Icc 1 N := ⟨1+∑ i, (w i).val, by
    rw [Finset.mem_Icc]; refine ⟨by omega, ?_⟩
    apply Nat.add_le_add_left
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (w i).val) k (fun i _ => (w i).isLt.le)⟩
  refine ⟨N,?_⟩
  intro χ
  obtain ⟨l,c,hl⟩ := H (χ ∘ toNum)
  let S := Finset.univ.filter (fun i => l.idxFun i = none)
  let d := S.card
  have hd : 0 < d := Finset.card_pos.mpr ⟨l.proper.choose, by simp [S, l.proper.choose_spec]⟩
  let base := ∑ i ∈ Sᶜ, ((l.idxFun i).map Fin.val).getD 0
  apply mono_of_points (a:=1+base) hd χ (fun j => toNum (l j)) c _ hl
  intro j
  change 1+∑ i, ((l j) i).val = 1+base + j.val*d
  rw [← Finset.sum_add_sum_compl S]
  have hs : (∑ i ∈ S, ((l j) i).val) = j.val*d := by
    calc
      _ = ∑ _i ∈ S, j.val := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [l.apply_none _ _ (Finset.mem_filter.mp hi).2]
      _ = _ := by simp [d, Nat.mul_comm]
  have hsc : (∑ i ∈ Sᶜ, ((l j) i).val) = base := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hn : l.idxFun i ≠ none := by simpa [S] using hi
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists.mp hn
    simp [← hx, Combinatorics.Line.coe_apply]
  rw [hs,hsc]; omega

theorem W_gt_of_coloring {N k : ℕ} (hk : 2 ≤ k)
    (χ : ℕ → Fin 2) (avoid : ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(k-1)*d ≤ N →
       ¬ ∀ j < k, χ (a+j*d) = χ a) : N < W k := by
  classical
  by_contra! h
  have hW : W k ∈ monoAP_guarantee_set 2 k := Nat.sInf_mem (guarantee_nonempty ..)
  obtain ⟨c,P,hap,hmono⟩ := hW (fun x => χ x.val)
  obtain ⟨a,d,hcard,hpoints⟩ := hap
  change (fun x : Finset.Icc 1 (W k) => x.val) '' P = _ at hpoints
  change ENat.card ((fun x : Finset.Icc 1 (W k) => x.val) '' P) = _ at hcard
  have hd : 0 < d := by
    by_contra! hbad
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hbad
    have h0 : ∃ j : ℕ, j < k := ⟨0, by omega⟩
    have e : ((fun x : Finset.Icc 1 (W k) => x.val) '' P) = {a} := by
      rw [hpoints,hd0]
      ext x
      simp [h0, eq_comm]
    rw [e] at hcard
    have he : (1 : ℕ∞) = k := by simpa using hcard
    have : 1 = k := by exact_mod_cast he
    omega
  have info (j : ℕ) (hj : j < k) : 1 ≤ a+j*d ∧ a+j*d ≤ W k ∧ χ (a+j*d) = c := by
    have mem : a+j*d ∈ (fun x : Finset.Icc 1 (W k) => x.val) '' P := by
      rw [hpoints]; exact ⟨j,by exact_mod_cast hj, by simp⟩
    obtain ⟨x,hx,e⟩ := mem
    rw [← e]; exact ⟨(Finset.mem_Icc.mp x.property).1, (Finset.mem_Icc.mp x.property).2, hmono x hx⟩
  have z := info 0 (by omega)
  simp at z
  exact (avoid a d z.1 hd ((info (k-1) (by omega)).2.1.trans h)) (fun j hj => (info j hj).2.2.trans z.2.2.symm)

theorem tendsto_of_pow_avoid
    (H : ∀ b : ℕ, ∀ᶠ k in atTop, ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
       a+(k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a+j*d) = χ a) :
    atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro x
  obtain ⟨b,hb⟩ := exists_nat_ge x
  filter_upwards [H b, eventually_ge_atTop 2] with k hχ hk
  obtain ⟨χ,avoid⟩ := hχ
  have hw : (b:ℝ)^k ≤ (W k : ℝ) := by exact_mod_cast (W_gt_of_coloring hk χ avoid).le
  refine hb.trans ?_
  rw [one_div]
  calc
    (b:ℝ) = ((b:ℝ)^k)^((k:ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hw (by positivity)

theorem W_le_of_forcing {N k : ℕ} (force : ∀ χ : ℕ → Fin 2, ∃ a d : ℕ,
    1 ≤ a ∧ 0 < d ∧ a+(k-1)*d ≤ N ∧ ∀ j < k, χ (a+j*d) = χ a) : W k ≤ N := by
  classical
  suffices h : N ∈ monoAP_guarantee_set 2 k from csInf_le (OrderBot.bddBelow _) h
  intro col
  let χ (n : ℕ) : Fin 2 := if hn : n ∈ Finset.Icc 1 N then col ⟨n,hn⟩ else 0
  obtain ⟨a,d,ha,hd,hl,hm⟩ := force χ
  have hmem (j : ℕ) (hj : j<k) : a+j*d ∈ Finset.Icc 1 N := by
    rw [Finset.mem_Icc]
    exact ⟨by omega, (Nat.add_le_add_left (Nat.mul_le_mul_right d (by omega : j ≤ k-1)) a).trans hl⟩
  let v (j : Fin k) : Finset.Icc 1 N := ⟨a+j.val*d, hmem _ j.isLt⟩
  apply mono_of_points hd col v (χ a) (fun _ => rfl)
  intro j
  have hv : χ (a+j.val*d) = col (v j) := dif_pos (hmem _ j.isLt)
  exact hv.symm.trans (hm j.val j.isLt)

theorem lt_W_iff_avoid {N k : ℕ} (hk : 2 ≤ k) : N < W k ↔
    ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d → a+(k-1)*d ≤ N →
       ¬ ∀ j < k, χ (a+j*d) = χ a := by
  classical
  constructor
  · intro h
    by_contra! hc
    exact (not_le.mpr h) (W_le_of_forcing hc)
  · rintro ⟨χ,hχ⟩; exact W_gt_of_coloring hk χ hχ

theorem refute_of_frequent_forcing (b : ℕ)
    (H : ∃ᶠ k : ℕ in atTop, ∀ χ : ℕ → Fin 2, ∃ a d : ℕ,
      1 ≤ a ∧ 0 < d ∧ a+(k-1)*d ≤ b^k ∧ ∀ j < k, χ (a+j*d) = χ a) :
    ¬ atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  intro h
  have hlarge : ∀ᶠ k : ℕ in atTop, (b:ℝ)+1 ≤ (W k : ℝ)^(1/(k:ℝ)) := tendsto_atTop.mp h _
  obtain ⟨k,⟨hk,hkpos⟩,hkforce⟩ := ((H.and_eventually (eventually_ge_atTop 1)).and_eventually hlarge).exists
  have hwr : (W k : ℝ) ≤ (b : ℝ)^k := by exact_mod_cast W_le_of_forcing hk
  have hw := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ W k) hwr (by positivity : 0 ≤ (k:ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hw
  rw [one_div] at hkforce
  linarith

theorem tendsto_iff_pow_coloring :
    atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop ↔
    ∀ b : ℕ, ∀ᶠ k in atTop, ∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
       a+(k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a+j*d) = χ a := by
  classical
  refine ⟨?_, tendsto_of_pow_avoid⟩
  intro h b
  by_contra hn
  apply (refute_of_frequent_forcing b _ h)
  have hfreq : ∃ᶠ k : ℕ in atTop, ¬(∃ χ : ℕ → Fin 2, ∀ a d : ℕ, 1 ≤ a → 0 < d →
       a+(k-1)*d ≤ b^k → ¬ ∀ j < k, χ (a+j*d) = χ a) := by
      simpa only [Filter.Frequently, not_not] using hn
  apply hfreq.mono
  intro k hk
  push Not at hk
  exact hk

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  sorry

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
