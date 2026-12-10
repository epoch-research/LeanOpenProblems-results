import FormalConjecturesUtil
import Submission.EndChecked9
import Submission.RootReduce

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

open scoped BigOperators

theorem containsMonoAP_of_progression {N k : ℕ} {κ : Type} [Finite κ]
    (f : Finset.Icc 1 N → κ) (a d : ℕ) (hd : 0 < d)
    (x : Fin k → Finset.Icc 1 N) (hx : ∀ i, (x i).val = a + i.val * d)
    (c : κ) (hc : ∀ i, f (x i) = c) : ContainsMonoAPofLength f k := by
  classical
  refine ⟨c, Set.range x, ?_, ?_⟩
  · change Set.IsAPOfLength (Subtype.val '' Set.range x) k
    rw [← Set.range_comp]
    have hcomp : Subtype.val ∘ x = (fun (i : Fin k) ↦ a + i.val * d) := funext hx
    rw [hcomp]
    refine ⟨a, d, ?_, ?_⟩
    · have hinj : Function.Injective (fun (i : Fin k) ↦ a + i.val * d) := by
        intro i j hij
        apply Fin.ext
        exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
      rw [← ENat.card_congr (Equiv.ofInjective _ hinj), ENat.card_eq_coe_fintype_card]
      simp
    · ext n
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, ENat.natCast_lt_natCast.mpr i.isLt, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, ENat.natCast_lt_natCast.mp hi⟩, by simp⟩
  · rintro m ⟨i, rfl⟩
    exact hc i

theorem monoAP_guarantee_set_nonempty (r k : ℕ) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let F (v : ι → Fin k) : Finset.Icc 1 N :=
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨Nat.le_add_right .., by
      have h := Finset.sum_le_sum (s := Finset.univ) (g := fun (_ : ι) ↦ k)
        (fun i _ ↦ (v i).isLt.le)
      simpa [N] using Nat.add_le_add_left h 1⟩⟩
  refine ⟨N, fun f ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hj (f ∘ F)
  let s : Finset ι := Finset.univ.filter (fun i ↦ l.idxFun i = none)
  let b := ∑ i ∈ sᶜ, ((l.idxFun i).map Fin.val).getD 0
  refine containsMonoAP_of_progression f (1 + b) s.card ?_ (fun x ↦ F (l x)) ?_ c hc
  · obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [s, hi]⟩
  · intro x
    change 1 + (∑ i, (l x i).val) = (1 + b) + x.val * s.card
    rw [← Finset.sum_add_sum_compl s]
    have h₁ : (∑ i ∈ s, (l x i).val) = s.card * x.val := by
      change _ = s.card • x.val
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl (fun i hi ↦ congrArg Fin.val (l.apply_none _ _ (Finset.mem_filter.mp hi).2))
    have h₂ : ∑ i ∈ sᶜ, (l x i).val = b := by
      apply Finset.sum_congr rfl
      intro i hi
      have : l.idxFun i ≠ none := fun h ↦ (Finset.mem_compl.mp hi) (by simp [s, h])
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists.mp this
      simp [← hy]
    rw [h₁, h₂, Nat.mul_comm]
    omega

theorem mem_monoAP_guarantee_set_of_le {M N r k : ℕ} (hMN : M ≤ N)
    (hM : M ∈ monoAP_guarantee_set r k) : N ∈ monoAP_guarantee_set r k := by
  intro f
  let e (x : Finset.Icc 1 M) : Finset.Icc 1 N :=
    ⟨x, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp x.property).1, (Finset.mem_Icc.mp x.property).2.trans hMN⟩⟩
  obtain ⟨c, A, hA, hc⟩ := hM (f ∘ e)
  refine ⟨c, e '' A, ?_, ?_⟩
  · rwa [Set.image_image]
  · rintro _ ⟨u, hu, rfl⟩
    exact hc u hu

theorem lt_monoAPNumber_of_avoids {N r k : ℕ} (f : Finset.Icc 1 N → Fin r)
    (h : ¬ ContainsMonoAPofLength f k) : N < monoAPNumber r k := by
  by_contra! hsmall
  exact h (mem_monoAP_guarantee_set_of_le hsmall (Nat.sInf_mem (monoAP_guarantee_set_nonempty r k)) f)

theorem containsMonoAP_restrict_iff {N k : ℕ} {κ : Type} [Finite κ]
    (f : ℕ → κ) (hk : 1 < k) :
    ContainsMonoAPofLength (fun x : Finset.Icc 1 N ↦ f x.val) k ↔
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k-1) * d ≤ N ∧ ∃ c, ∀ i < k, f (a + i*d) = c := by
  constructor
  · rintro ⟨c, ap, ⟨a, d, hcard, heq⟩, hc⟩
    have hin (i : ℕ) (hi : i < k) : (a + i*d) ∈ Subtype.val '' ap := by
      rw [heq]
      exact ⟨i, ENat.natCast_lt_natCast.mpr hi, by simp⟩
    have hinterval (i : ℕ) (hi : i < k) : a + i*d ∈ Finset.Icc 1 N := by
      obtain ⟨u, _, hu⟩ := hin i hi
      exact hu ▸ u.property
    have ha : 1 ≤ a := by simpa using (Finset.mem_Icc.mp (hinterval 0 (by omega))).1
    have hd : 0 < d := by
      by_contra! hn
      have hz : d = 0 := by omega
      subst d
      have hap : Subtype.val '' ap = {a} := by
        rw [heq]
        ext m
        have hpos : ∃ n : ℕ, n < k := ⟨0, by omega⟩
        simp [hpos, eq_comm]
      have h := hcard
      rw [hap] at h
      simp at h
      have hk1 : (1 : ℕ) = k := by exact_mod_cast h
      omega
    refine ⟨a, d, ha, hd, (Finset.mem_Icc.mp (hinterval (k-1) (by omega))).2, c, ?_⟩
    intro i hi
    obtain ⟨u, hu, hv⟩ := hin i hi
    rw [← hv]
    exact hc u hu
  · rintro ⟨a, d, ha, hd, hbound, c, hmono⟩
    let x (i : Fin k) : Finset.Icc 1 N := ⟨a + i.val*d, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
    case refine_1 =>
      have hi : i.val ≤ k-1 := by omega
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a).trans hbound
    exact containsMonoAP_of_progression _ a d hd x (fun _ ↦ rfl) c (fun i ↦ hmono i i.isLt)

theorem lt_W_of_no_AP {N k : ℕ} (f : ℕ → Fin 2) (hk : 1 < k)
    (hf : ∀ a d, 1 ≤ a → 0 < d → a + (k-1)*d ≤ N → ∀ c, ¬∀ i < k, f (a+i*d) = c) :
    N < W k := by
  apply lt_monoAPNumber_of_avoids (fun x ↦ f x.val)
  rw [containsMonoAP_restrict_iff _ hk]
  rintro ⟨a,d,ha,hd,hN,c,hc⟩
  exact hf a d ha hd hN c hc

/--
In [Er80] Erdős asks whether
$$ \lim_{k \to \infty} (W(k))^{1/k} = \infty $$
-/
theorem erdos_138 : atTop.Tendsto (fun k => (W k : ℝ)^(1/(k : ℝ))) atTop := by
  apply (tendsto_root_iff_eventually_pow_le W).2
  intro b
  filter_upwards [Checked9.eventually_avoids b, eventually_gt_atTop (1:ℕ)] with k hk hk1
  obtain ⟨f,hf⟩ := hk.toIcc
  exact (lt_W_of_no_AP f hk1 hf).le

end Erdos138

theorem Erdos138.erdos_138.disproof : ¬ (type_of% @Erdos138.erdos_138) := sorry
