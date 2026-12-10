/-
Copyright (c) 2026 The RootStrands contributors and The Tau Ceti contributors.
Released under Apache 2.0 license as described in the file LICENSE.
The coefficient-space IFT argument below is adapted from
`TauCeti/Analysis/Polynomial/SimpleRoots/Basic.lean` (The Tau Ceti contributors).
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
noncomputable section
open Polynomial Filter Topology
open scoped ContDiff
namespace RootStrands
variable {T : Type*} [TopologicalSpace T]
private def tupleEval {K : Type*} [Field K] {n : ℕ} (p : (Fin n → K) × K) : K :=
  ∑ i : Fin n, p.1 i * p.2 ^ (i : ℕ)
private lemma tupleEval_coeff {K : Type*} [Field K] {d : ℕ} (q : K[X]) (hq : q.natDegree ≤ d)
    (z : K) : tupleEval ((fun i : Fin (d+1) => q.coeff i), z) = q.eval z := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  exact Fin.sum_univ_eq_sum_range (fun n => q.coeff n * z ^ n) _
theorem exists_simpleRoot_branch {K : Type*} [RCLike K] (P : T → K[X]) {I : Set T} {a : T}
    (ha : a ∈ I) {d : ℕ} (hdeg : ∀ t ∈ I, (P t).natDegree ≤ d)
    (hcoeff : ∀ n : ℕ, ContinuousWithinAt (fun t => (P t).coeff n) I a)
    {z : K} (hz : (P a).IsRoot z) (hs : (P a).derivative.eval z ≠ 0) :
    ∃ ψ : T → K, ψ a = z ∧ ContinuousWithinAt ψ I a ∧ ∀ᶠ t in 𝓝[I] a, (P t).IsRoot (ψ t) := by
  let c (t : T) (i : Fin (d+1)) := (P t).coeff i
  let f : (Fin (d+1) → K) × K → K := tupleEval
  have hfc (t : T) (ht : t ∈ I) (x : K) : f (c t, x) = (P t).eval x :=
    tupleEval_coeff _ (hdeg t ht) x
  have hc : ContinuousWithinAt c I a := continuousWithinAt_pi.2 fun i => hcoeff i
  have cdf : ContDiffAt K 1 f (c a, z) := by
    change ContDiffAt K 1 (fun p : (Fin (d+1) → K) × K =>
      ∑ i : Fin (d+1), p.1 i * p.2 ^ (i : ℕ)) _
    fun_prop
  let e : K ≃L[K] K := ContinuousLinearEquiv.unitsEquivAut K (Units.mk0 _ hs)
  have hpartial : HasFDerivAt (fun x : K => f (c a, x)) (e : K →L[K] K) z := by
    simp only [hfc a ha]
    exact ((P a).hasDerivAt z).hasFDerivAt_equiv hs
  have hdiff := (cdf.differentiableAt (by simp)).hasFDerivAt
  have hinr : HasFDerivAt (fun x : K => (c a, x)) (ContinuousLinearMap.inr K (Fin (d+1) → K) K) z :=
    (hasFDerivAt_const (c a) z).prodMk (hasFDerivAt_id z)
  have hcomp : fderiv K f (c a, z) ∘L ContinuousLinearMap.inr K (Fin (d+1) → K) K =
      (e : K →L[K] K) := (hdiff.comp z hinr).unique hpartial
  have hi : (fderiv K f (c a, z) ∘L ContinuousLinearMap.inr K (Fin (d+1) → K) K).IsInvertible := by
    rw [hcomp]
    exact ⟨e, rfl⟩
  let g := cdf.implicitFunction (by simp) hi
  have hg : ContinuousAt g (c a) := (cdf.contDiffAt_implicitFunction (by simp) hi).continuousAt
  refine ⟨g ∘ c, cdf.implicitFunction_apply_self (by simp) hi, hg.comp_continuousWithinAt hc, ?_⟩
  filter_upwards [hc.tendsto.eventually (cdf.eventually_apply_implicitFunction (by simp) hi),
    self_mem_nhdsWithin] with t ht htI
  exact ((hfc t htI _).symm.trans ht).trans ((hfc a ha z).trans hz)
private lemma exhausts {K : Type*} [Field K] {ι : Type*} [Fintype ι] {q : K[X]} (hq : q ≠ 0)
    (hd : q.natDegree ≤ Fintype.card ι) {f : ι → K} (hinj : Function.Injective f)
    (hf : ∀ i, q.IsRoot (f i)) (x : K) : q.IsRoot x ↔ ∃ i, f i = x := by
  classical
  have hsub : Finset.univ.image f ⊆ q.roots.toFinset := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hf i))
  have heq : Finset.univ.image f = q.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    exact (q.roots.toFinset_card_le.trans q.card_roots').trans hd)
  rw [← mem_roots hq, ← Multiset.mem_toFinset, ← heq]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
theorem exists_local_ordered_roots (P : T → ℝ[X]) {I : Set T} {a : T} (ha : a ∈ I)
    (hcoeff : ∀ n : ℕ, ContinuousWithinAt (fun t => (P t).coeff n) I a)
    (hdeg : ∀ t ∈ I, (P t).natDegree ≤ (P a).natDegree) (hsep : (P a).Separable)
    {k : ℕ} (hk : (P a).roots.toFinset.card = k) :
    ∃ r : Fin k → T → ℝ, (∀ i, ContinuousWithinAt (r i) I a) ∧
      ∀ᶠ t in 𝓝[I] a, StrictMono (fun i => r i t) ∧
        Finset.univ.image (fun i => r i t) = (P t).roots.toFinset := by
  classical
  let b := (P a).roots.toFinset.orderEmbOfFin hk
  have hb (i : Fin k) : (P a).IsRoot (b i) := (mem_roots hsep.ne_zero).mp
    (Multiset.mem_toFinset.mp ((P a).roots.toFinset.orderEmbOfFin_mem hk i))
  have hbrange (y : ℝ) (hy : (P a).IsRoot y) : ∃ i, b i = y := by
    change y ∈ Set.range ((P a).roots.toFinset.orderEmbOfFin hk)
    rw [Finset.range_orderEmbOfFin]
    exact Multiset.mem_toFinset.mpr ((mem_roots hsep.ne_zero).mpr hy)
  choose r hra hrc hrr using fun i => exists_simpleRoot_branch P ha hdeg hcoeff (hb i)
    (hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (hb i))
  have hrmono : ∀ᶠ t in 𝓝[I] a, StrictMono (fun i => r i t) := by
    simp only [StrictMono, eventually_all]
    intro i j hij
    exact (hrc i).tendsto.eventually_lt (hrc j).tendsto (by rw [hra, hra]; exact b.strictMono hij)
  let Q (t : T) := (P t).map Complex.ofRealHom
  have hQdeg (t : T) (ht : t ∈ I) : (Q t).natDegree ≤ (P a).natDegree := by
    simpa only [Q, natDegree_map] using hdeg t ht
  have hQc (n : ℕ) : ContinuousWithinAt (fun t => (Q t).coeff n) I a := by
    simpa only [Q, coeff_map, Complex.ofRealHom_eq_coe, Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hcoeff n)
  have hQsep : (Q a).Separable := hsep.map
  let S := (Q a).roots.toFinset
  have hcard : Fintype.card S = (P a).natDegree := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hQsep),
      ← (IsAlgClosed.splits (Q a)).natDegree_eq_card_roots, natDegree_map]
  have lift (u : S) : ∃ w : T → ℂ, w a = u ∧ ContinuousWithinAt w I a ∧
      (∀ᶠ t in 𝓝[I] a, (Q t).IsRoot (w t)) ∧
      ∀ᶠ t in 𝓝[I] a, (w t).im = 0 → ∃ i, w t = (r i t : ℂ) := by
    have hu : (Q a).IsRoot (u : ℂ) := (mem_roots hQsep.ne_zero).mp (Multiset.mem_toFinset.mp u.2)
    by_cases h : (u : ℂ).im = 0
    · have he : (((u : ℂ).re : ℝ) : ℂ) = u := Complex.ext rfl h.symm
      have hur : (P a).IsRoot (u : ℂ).re :=
        (show (Q a).IsRoot ((u : ℂ).re : ℂ) from he ▸ hu).of_map Complex.ofReal_injective
      obtain ⟨i, hi⟩ := hbrange _ hur
      refine ⟨fun t => (r i t : ℂ), ?_, ?_, ?_, .of_forall fun _ _ => ⟨i, rfl⟩⟩
      · exact (congrArg Complex.ofReal ((hra i).trans hi)).trans he
      · exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hrc i)
      · exact (hrr i).mono fun _ ht => ht.map
    · obtain ⟨w, hw, hc, hr⟩ := exists_simpleRoot_branch Q ha hQdeg hQc hu
        (hQsep.eval₂_derivative_ne_zero (RingHom.id ℂ) hu)
      refine ⟨w, hw, hc, hr, ?_⟩
      have hcim : ContinuousWithinAt (fun t => (w t).im) I a :=
        Complex.continuous_im.continuousAt.comp_continuousWithinAt hc
      exact (hcim.tendsto.eventually_ne (by rwa [hw])).mono fun _ hn hz => (hn hz).elim
  choose w hwa hwc hwr hwreal using lift
  have hwinj : ∀ᶠ t in 𝓝[I] a, Function.Injective (fun u => w u t) := by
    have H : ∀ᶠ t in 𝓝[I] a, ∀ u v : S, u ≠ v → w u t ≠ w v t := by
      simp only [eventually_all]
      intro u v huv
      have hn : w u a - w v a ≠ 0 := sub_ne_zero.mpr (by rw [hwa, hwa]; exact Subtype.coe_ne_coe.mpr huv)
      simpa only [sub_ne_zero] using ((hwc u).tendsto.sub (hwc v).tendsto).eventually_ne hn
    filter_upwards [H] with t ht u v huv using by_contra (fun hn => ht u v hn huv)
  have hnz : ∀ᶠ t in 𝓝[I] a, P t ≠ 0 := by
    have hn : (P a).coeff (P a).natDegree ≠ 0 := by simpa using hsep.ne_zero
    filter_upwards [(hcoeff _).tendsto.eventually_ne hn] with t ht h using ht (by simp [h])
  refine ⟨r, hrc, ?_⟩
  filter_upwards [hrmono, eventually_all.2 hrr, hwinj, eventually_all.2 hwr,
    eventually_all.2 hwreal, hnz, self_mem_nhdsWithin] with t hm hr hw hw' hreal h0 ht
  refine ⟨hm, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset, mem_roots h0]
  constructor
  · rintro ⟨i, rfl⟩
    exact hr i
  · intro hy
    obtain ⟨u, hu⟩ := (exhausts (q := Q t) (map_ne_zero h0) ((hQdeg t ht).trans_eq hcard.symm)
      hw hw' (y : ℂ)).mp hy.map
    obtain ⟨i, hi⟩ := hreal u (by rw [hu]; rfl)
    exact ⟨i, Complex.ofReal_injective (hi.symm.trans hu)⟩
theorem continuousOn_card_realRoots (P : T → ℝ[X]) {I : Set T} {d : ℕ}
    (hcoeff : ∀ n : ℕ, ContinuousOn (fun t => (P t).coeff n) I)
    (hdeg : ∀ t ∈ I, (P t).natDegree = d) (hsep : ∀ t ∈ I, (P t).Separable) :
    ContinuousOn (fun t => (P t).roots.toFinset.card) I := by
  intro a ha
  obtain ⟨r, _, hr⟩ := exists_local_ordered_roots P ha (fun n => hcoeff n a ha)
    (fun t ht => (hdeg t ht).le.trans_eq (hdeg a ha).symm) (hsep a ha) rfl
  apply continuousWithinAt_const.congr_of_eventuallyEq _ rfl
  filter_upwards [hr] with t ht
  rw [← ht.2, Finset.card_image_of_injective _ ht.1.injective, Finset.card_univ, Fintype.card_fin]
def orderedRoot {k : ℕ} (q : ℝ[X]) (i : Fin k) : ℝ :=
  if h : q.roots.toFinset.card = k then q.roots.toFinset.orderEmbOfFin h i else 0
theorem orderedRoot_of_card_eq {k : ℕ} {q : ℝ[X]} (h : q.roots.toFinset.card = k) (i : Fin k) :
    orderedRoot q i = q.roots.toFinset.orderEmbOfFin h i := dif_pos h
theorem continuousOn_orderedRoot (P : T → ℝ[X]) {I : Set T} {d k : ℕ}
    (hcoeff : ∀ n : ℕ, ContinuousOn (fun t => (P t).coeff n) I)
    (hdeg : ∀ t ∈ I, (P t).natDegree = d) (hsep : ∀ t ∈ I, (P t).Separable)
    (hk : ∀ t ∈ I, (P t).roots.toFinset.card = k) (i : Fin k) :
    ContinuousOn (fun t => orderedRoot (P t) i) I := by
  intro a ha
  obtain ⟨r, hc, hr⟩ := exists_local_ordered_roots P ha (fun n => hcoeff n a ha)
    (fun t ht => (hdeg t ht).le.trans_eq (hdeg a ha).symm) (hsep a ha) (hk a ha)
  have heq : (fun t => orderedRoot (P t) i) =ᶠ[𝓝[I] a] r i := by
    filter_upwards [hr, self_mem_nhdsWithin] with t ht htI
    have hm (j : Fin k) : r j t ∈ (P t).roots.toFinset :=
      ht.2 ▸ Finset.mem_image_of_mem (fun j => r j t) (Finset.mem_univ j)
    exact (orderedRoot_of_card_eq (hk t htI) i).trans
      (congrFun (Finset.orderEmbOfFin_unique (hk t htI) hm ht.1) i).symm
  exact (hc i).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ha)
theorem exists_ordered_roots_on (P : T → ℝ[X]) {I : Set T} (hI : IsPreconnected I) {d : ℕ}
    (hcoeff : ∀ n : ℕ, ContinuousOn (fun t => (P t).coeff n) I)
    (hdeg : ∀ t ∈ I, (P t).natDegree = d) (hsep : ∀ t ∈ I, (P t).Separable) :
    ∃ k ≤ d, ∃ r : Fin k → T → ℝ, (∀ i, ContinuousOn (r i) I) ∧
      (∀ t ∈ I, StrictMono (fun i => r i t)) ∧
      ∀ t ∈ I, ∀ y : ℝ, (P t).IsRoot y ↔ ∃ i, r i t = y := by
  rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, Nat.zero_le _, fun _ _ => 0, fun _ => continuousOn_const,
      fun _ h => False.elim h, fun _ h => False.elim h⟩
  let k := (P a).roots.toFinset.card
  have hk (t : T) (ht : t ∈ I) : (P t).roots.toFinset.card = k :=
    hI.constant (continuousOn_card_realRoots P hcoeff hdeg hsep) ht ha
  have hkd : k ≤ d := (P a).roots.toFinset_card_le.trans ((P a).card_roots'.trans_eq (hdeg a ha))
  refine ⟨k, hkd, fun i t => orderedRoot (P t) i, continuousOn_orderedRoot P hcoeff hdeg hsep hk,
    ?_, ?_⟩
  · intro t ht
    simp only [orderedRoot_of_card_eq (hk t ht)]
    exact ((P t).roots.toFinset.orderEmbOfFin (hk t ht)).strictMono
  · intro t ht y
    simp only [orderedRoot_of_card_eq (hk t ht)]
    rw [← mem_roots (hsep t ht).ne_zero, ← Multiset.mem_toFinset]
    change y ∈ (P t).roots.toFinset ↔ y ∈ Set.range ((P t).roots.toFinset.orderEmbOfFin (hk t ht))
    rw [Finset.range_orderEmbOfFin]
    rfl
abbrev fiber (p : Polynomial (Polynomial ℝ)) (t : ℝ) : ℝ[X] := p.map (evalRingHom t)
@[simp] theorem coeff_fiber (p : Polynomial (Polynomial ℝ)) (t : ℝ) (n : ℕ) :
    (fiber p t).coeff n = (p.coeff n).eval t := coeff_map _ _
theorem exists_ordered_roots_map_eval (p : Polynomial (Polynomial ℝ)) {I : Set ℝ}
    (hI : IsPreconnected I) {d : ℕ} (hdeg : ∀ t ∈ I, (fiber p t).natDegree = d)
    (hsep : ∀ t ∈ I, (fiber p t).Separable) :
    ∃ k ≤ d, ∃ r : Fin k → ℝ → ℝ, (∀ i, ContinuousOn (r i) I) ∧
      (∀ t ∈ I, StrictMono (fun i => r i t)) ∧
      ∀ t ∈ I, ∀ y : ℝ, (fiber p t).IsRoot y ↔ ∃ i, r i t = y := by
  apply exists_ordered_roots_on (fiber p) hI _ hdeg hsep
  intro n
  simpa only [coeff_fiber] using (p.coeff n).continuousOn (s := I)
theorem separable_of_resultant_derivative_ne_zero {K : Type*} [Field K] {q : K[X]} (hq : q ≠ 0)
    (hr : q.resultant q.derivative ≠ 0) : q.Separable := by
  rw [separable_def]
  by_contra h
  exact hr (resultant_eq_zero_iff.mpr ⟨Or.inl hq, h⟩)
end RootStrands
