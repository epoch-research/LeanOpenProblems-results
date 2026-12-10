import FormalConjecturesUtil
import Submission.Assembly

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

end Erdos138

/- Translating between the AP predicate and positive-step integer runs. -/
namespace E138Audit

def HasRun {M : Set ℕ} {κ : Type} (col : M → κ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∃ c : κ, ∀ i : Fin k, ∃ x : M,
    x.val = a + i.val * d ∧ col x = c

theorem positiveStep {s : Set ℕ} {k a d : ℕ} (hk : 1 < k)
    (h : s.IsAPOfLengthWith k a d) : 0 < d := by
  by_contra! hd
  have hz : d = 0 := by omega
  have hs : s ⊆ {a} := by
    rw [h.eq, hz]
    rintro x ⟨n, _, rfl⟩
    simp
  have hle : (k : ℕ∞) ≤ 1 := calc
    (k : ℕ∞) = s.encard := h.card.symm
    _ ≤ ({a} : Set ℕ).encard := Set.encard_mono hs
    _ = 1 := Set.encard_singleton _
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

theorem rangeAP {k a d : ℕ} (hd : 0 < d) :
    (Set.range fun i : Fin k => a + i.val * d).IsAPOfLengthWith k a d := by
  constructor
  · change (Set.range _).encard = _
    have hinj : Function.Injective (fun i : Fin k => a + i.val * d) := by
      intro x y hxy
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hxy)
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ]
    simp
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
    · rintro ⟨n,hn,rfl⟩
      exact ⟨⟨n, by exact_mod_cast hn⟩, by simp⟩

theorem runOfContains {M : Set ℕ} {κ : Type} [Finite κ] {col : M → κ} {k : ℕ}
    (hk : 1 < k) (h : ContainsMonoAPofLength col k) : HasRun col k := by
  rcases h with ⟨c, ap, ⟨a,d,hap⟩, hc⟩
  refine ⟨a, d, positiveStep hk hap, c, ?_⟩
  intro i
  have hmem : a + i.val * d ∈ Subtype.val '' ap := by
    rw [hap.eq]
    exact ⟨i.val, by exact_mod_cast i.isLt, by simp⟩
  obtain ⟨x,hx,hv⟩ := hmem
  exact ⟨x,hv,hc x hx⟩

theorem containsOfRun {M : Set ℕ} {κ : Type} [Finite κ] {col : M → κ} {k : ℕ}
    (h : HasRun col k) : ContainsMonoAPofLength col k := by
  rcases h with ⟨a,d,hd,c,hc⟩
  choose x hx hcol using hc
  refine ⟨c,Set.range x, ⟨a,d,?_⟩, ?_⟩
  · rw [← Set.range_comp]
    have hv : (Subtype.val ∘ x) = fun i : Fin k => a + i.val * d := funext hx
    rw [hv]
    exact rangeAP hd
  · rintro m ⟨i,rfl⟩
    exact hcol i

theorem contains_iff_run {M : Set ℕ} {κ : Type} [Finite κ] {col : M → κ} {k : ℕ}
    (hk : 1 < k) : ContainsMonoAPofLength col k ↔ HasRun col k :=
  ⟨runOfContains hk, containsOfRun⟩

end E138Audit

/- Nonemptiness of the threshold set via finite Hales–Jewett. -/
namespace E138Audit

open scoped BigOperators

theorem finiteVDWrun (r k : ℕ) : ∃ N : ℕ, ∀ f : Finset.Icc 1 N → Fin r,
    ∃ a d : ℕ, 0 < d ∧ ∃ c : Fin r, ∀ i : Fin k, ∃ x : Finset.Icc 1 N,
      x.val = a + i.val * d ∧ f x = c := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  refine ⟨N, ?_⟩
  intro f
  let point (w : ι → Fin k) : Finset.Icc 1 N := ⟨1 + ∑ j, (w j).val, by
    apply Finset.mem_Icc.mpr
    refine ⟨Nat.le_add_right .., Nat.add_le_add_left ?_ 1⟩
    calc (∑ j, (w j).val) ≤ ∑ _j : ι, k := Finset.sum_le_sum fun j _ => (w j).isLt.le
      _ = Fintype.card ι * k := by simp⟩
  obtain ⟨l,c,hl⟩ := hι (f ∘ point)
  let b := ∑ j, ((l.idxFun j).map Fin.val).getD 0
  let D := Finset.univ.filter fun j => l.idxFun j = none
  have hD : 0 < D.card := by
    obtain ⟨j,hj⟩ := l.proper
    exact Finset.card_pos.mpr ⟨j, by simp [D, hj]⟩
  refine ⟨1 + b, D.card, hD, c, fun i => ⟨point (l i), ?_, hl i⟩⟩
  change 1 + (∑ j, (l i j).val) = 1 + b + i.val * D.card
  rw [Nat.add_assoc]
  congr 1
  calc
    (∑ j, (l i j).val) = ∑ j, (((l.idxFun j).map Fin.val).getD 0 + if l.idxFun j = none then i.val else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      cases h : l.idxFun j <;> simp [h]
    _ = b + i.val * D.card := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp [b, D, Nat.mul_comm]

end E138Audit

/- # Identify the infimum with the ordinary finite van der Waerden threshold. -/
namespace E138Audit
open Erdos138

theorem guarantees_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  obtain ⟨N,hN⟩ := finiteVDWrun r k
  exact ⟨N, fun f => containsOfRun (hN f)⟩

theorem guarantees_up {r k n m : ℕ} (hnm : n ≤ m) (h : n ∈ monoAP_guarantee_set r k) :
    m ∈ monoAP_guarantee_set r k := by
  intro f
  let j (x : Finset.Icc 1 n) : Finset.Icc 1 m := ⟨x.val, by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp x.property
    exact Finset.mem_Icc.mpr ⟨ha,hb.trans hnm⟩⟩
  obtain ⟨c,ap,hap,hc⟩ := h (f ∘ j)
  refine ⟨c, j '' ap, ?_, ?_⟩
  · rw [Set.image_image]
    exact hap
  · rintro _ ⟨x,hx,rfl⟩
    exact hc x hx

theorem guarantees_iff_W_le {k N : ℕ} : N ∈ monoAP_guarantee_set 2 k ↔ W k ≤ N :=
  ⟨Nat.sInf_le, fun h => guarantees_up h (Nat.sInf_mem (guarantees_nonempty 2 k))⟩

theorem usual_characterization {k N : ℕ} (hk : 1 < k) : W k ≤ N ↔
    ∀ f : Finset.Icc 1 N → Fin 2, HasRun f k := by
  rw [← guarantees_iff_W_le]
  exact forall_congr' (fun _ => contains_iff_run hk)

theorem avoids_iff {k N : ℕ} (hk : 1 < k) : N < W k ↔
    ∃ f : Finset.Icc 1 N → Fin 2, ¬ HasRun f k := by
  classical
  simpa only [not_le, not_forall] using not_congr (usual_characterization (N := N) hk)

end E138Audit

/- The limit criterion in terms of natural powers. -/
namespace E138Audit
open Erdos138 Filter

theorem root_lt_iff (b k : ℕ) (hk : 0 < k) :
    (b : ℝ) < (W k : ℝ) ^ (1 / (k : ℝ)) ↔ b ^ k < W k := by
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by exact_mod_cast hk),
    Real.rpow_natCast]
  norm_cast

theorem superexp_iff : Tendsto (fun k : ℕ => (W k : ℝ) ^ (1 / (k : ℝ))) atTop atTop ↔
    ∀ b : ℕ, ∃ K : ℕ, ∀ k ≥ K, b ^ k < W k := by
  rw [tendsto_atTop_atTop]
  constructor
  · intro h b
    obtain ⟨K,hK⟩ := h ((b:ℝ) + 1)
    refine ⟨max K 1, fun k hk => (root_lt_iff b k (by omega)).mp ?_⟩
    exact (lt_add_one _).trans_le (hK k (by omega))
  · intro h B
    obtain ⟨b,hb⟩ := exists_nat_ge B
    obtain ⟨K,hK⟩ := h b
    refine ⟨max K 1, fun k hk => hb.trans ?_⟩
    exact ((root_lt_iff b k (by omega)).mpr (hK k (by omega))).le

end E138Audit

namespace E138End

/-- A splitter on the zero-based interval `[0, M)` rules out runs of any
length `k ≥ L` on the one-based interval `[1, N]` when `N ≤ M`. -/
private theorem lt_W_of_split {L M N k : ℕ} (hk : 1 < k) (hLk : L ≤ k) (hNM : N ≤ M)
    {f : ℕ → Bool} (hf : ∀ a d : ℕ, 0 < d → a + (L - 1) * d < M →
      ∀ j : Bool, ∃ t : Fin L, f (a + t.val * d) = j) : N < Erdos138.W k := by
  apply (E138Audit.avoids_iff hk).2
  let g : Finset.Icc 1 N → Fin 2 := fun x => if f (x.val - 1) then 1 else 0
  refine ⟨g, ?_⟩
  rintro ⟨a, d, hd, c, hc⟩
  obtain ⟨x₀, hx₀, _⟩ := hc ⟨0, by omega⟩
  have ha : 1 ≤ a := by simpa [hx₀] using (Finset.mem_Icc.mp x₀.property).1
  obtain ⟨xe, hxe, _⟩ := hc ⟨L - 1, by omega⟩
  have he : a + (L - 1) * d ≤ N := by simpa only [hxe] using (Finset.mem_Icc.mp xe.property).2
  have hend : a - 1 + (L - 1) * d < M := by omega
  have hcolor (j : Bool) : (if j then (1 : Fin 2) else 0) = c := by
    obtain ⟨t, ht⟩ := hf (a - 1) d hd hend j
    obtain ⟨x, hx, hcol⟩ := hc ⟨t.val, t.isLt.trans_le hLk⟩
    change x.val = a + t.val * d at hx
    have hx' : x.val - 1 = a - 1 + t.val * d := by omega
    simpa only [g, hx', ht] using hcol
  exact zero_ne_one ((hcolor false).trans (hcolor true).symm : (0 : Fin 2) = 1)

/-- Interval splitters at twentieth-power lengths suffice for the limit at all lengths. -/
theorem endgame (hsplit : ∀ C : ℕ, 1 ≤ C → ∀ᶠ n : ℕ in Filter.atTop,
    ∃ f : ℕ → Bool, ∀ a d : ℕ, 0 < d → a + (n ^ 20 - 1) * d < 2 ^ (C * n ^ 20) →
      ∀ j : Bool, ∃ t : Fin (n ^ 20), f (a + t.val * d) = j) :
    Filter.Tendsto (fun k : ℕ => (Erdos138.W k : ℝ) ^ (1 / (k : ℝ))) Filter.atTop Filter.atTop := by
  apply E138Audit.superexp_iff.2
  intro b
  let C := (b + 1) * 2 ^ 20
  have hC : 1 ≤ C := by change 0 < (b + 1) * 2 ^ 20; positivity
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hsplit C hC)
  refine ⟨max 2 ((m + 1) ^ 20), ?_⟩
  intro k hk
  let n := Nat.nthRoot 20 k
  have hn : m + 1 ≤ n := (Nat.le_nthRoot_iff (by decide : 20 ≠ 0)).2 ((le_max_right ..).trans hk)
  have hlo : n ^ 20 ≤ k := Nat.pow_nthRoot_le_iff.2 (Or.inl (by decide : 20 ≠ 0))
  have hlen : k ≤ 2 ^ 20 * n ^ 20 := calc
    k ≤ (n + 1) ^ 20 := (Nat.lt_pow_nthRoot_add_one (by decide : 20 ≠ 0) k).le
    _ ≤ (2 * n) ^ 20 := Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) 20
    _ = _ := mul_pow ..
  have hbase : b ≤ 2 ^ (b + 1) := (Nat.le_succ b).trans Nat.lt_two_pow_self.le
  have hN : b ^ k ≤ 2 ^ (C * n ^ 20) := calc
    b ^ k ≤ (2 ^ (b + 1)) ^ k := Nat.pow_le_pow_left hbase k
    _ = 2 ^ ((b + 1) * k) := (pow_mul ..).symm
    _ ≤ 2 ^ ((b + 1) * (2 ^ 20 * n ^ 20)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hlen)
    _ = _ := by rw [← Nat.mul_assoc]
  obtain ⟨f, hf⟩ := hm n (by omega)
  exact lt_W_of_split ((le_max_left ..).trans hk) hlo hN hf

end E138End

namespace Erdos138

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  exact E138End.endgame (E138.interval_of_abstract E138.abstract_splitter)

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
