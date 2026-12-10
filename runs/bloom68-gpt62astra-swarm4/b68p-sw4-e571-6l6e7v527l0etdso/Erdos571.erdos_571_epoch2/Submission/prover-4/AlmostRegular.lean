import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! An elementary finite almost-regularization: a density maximizer cannot put too many of its
edges at vertices of very high degree. A second (linear) maximization raises the minimum degree. -/

namespace Erdos571.Anchor
open Finset
namespace Regularization

variable {V : Type*}

private lemma top_subset [DecidableEq V] (f : V → ℝ) (s : Finset V) (q : ℕ)
    (hq : q ≤ s.card) : ∃ u ⊆ s, u.card = q ∧ ∀ x ∈ s \ u, ∀ y ∈ u, f x ≤ f y := by
  induction q generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ q ih =>
    have hn : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v,hv,hvmax⟩ := exists_max_image s f hn
    have he : q ≤ (s.erase v).card := by rw [card_erase_of_mem hv]; omega
    obtain ⟨u,hu,hc,ht⟩ := ih (s.erase v) he
    have hvu : v ∉ u := fun h => notMem_erase _ _ (hu h)
    refine ⟨insert v u, insert_subset hv (hu.trans <| erase_subset _ _), by simp [hvu,hc], ?_⟩
    intro x hx y hy
    obtain ⟨hxs,hxout⟩ := mem_sdiff.mp hx
    obtain h | h := mem_insert.mp hy
    · simpa [h] using hvmax x hxs
    · exact ht x (mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hxout (e ▸ mem_insert_self ..),hxs⟩,
        fun e => hxout (mem_insert_of_mem e)⟩) y h

private lemma avg_subset [DecidableEq V] (f : V → ℝ) (s : Finset V) {q : ℕ} (hq : q ≤ s.card) :
    ∃ u ⊆ s, u.card = q ∧ (q : ℝ) * ∑ x ∈ s, f x ≤ s.card * ∑ x ∈ u, f x := by
  obtain ⟨u,hu,hc,ht⟩ := top_subset f s q hq
  refine ⟨u,hu,hc,?_⟩
  have hsum : ∑ x ∈ s \ u, (u.card : ℝ) * f x ≤ ∑ _ ∈ s \ u, ∑ y ∈ u, f y := by
    refine sum_le_sum fun x hx => ?_
    simpa [nsmul_eq_mul] using card_nsmul_le_sum u f (f x) (ht x hx)
  rw [← Finset.mul_sum, sum_const, nsmul_eq_mul, card_sdiff_of_subset hu] at hsum
  rw [Nat.cast_sub (card_le_card hu)] at hsum
  rw [← hc, ← sum_sdiff hu (f := f)]
  linarith only [hsum]

private def wt (f : V → V → ℝ) (s t : Finset V) : ℝ := ∑ x ∈ s, ∑ y ∈ t, f x y

private lemma wt_nn {f : V → V → ℝ} (hf : ∀ i j, 0 ≤ f i j) (s t : Finset V) :
    0 ≤ wt f s t := sum_nonneg fun x _ => sum_nonneg fun y _ => hf x y

private lemma wt_comm {f : V → V → ℝ} (hs : ∀ i j, f i j = f j i) (s t : Finset V) :
    wt f s t = wt f t s := by
  unfold wt; rw [sum_comm]; exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => hs x y

private lemma wt_mono {f : V → V → ℝ} (hf : ∀ i j, 0 ≤ f i j) {s t s' t' : Finset V}
    (hs : s ⊆ s') (ht : t ⊆ t') : wt f s t ≤ wt f s' t' := by
  unfold wt
  trans ∑ x ∈ s, ∑ y ∈ t', f x y
  · exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg ht fun i _ _ => hf x i
  · exact sum_le_sum_of_subset_of_nonneg hs fun x _ _ => sum_nonneg fun i _ => hf x i

private lemma wt_delete [DecidableEq V] {f : V → V → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hsym : ∀ i j, f i j = f j i) {s t : Finset V} (h : t ⊆ s) :
    wt f s s ≤ wt f (s \ t) (s \ t) + 2 * wt f t s := by
  have hsum (u : Finset V) : wt f (s \ t) u + wt f t u = wt f s u := sum_sdiff h
  have hle : wt f t (s \ t) ≤ wt f t s := wt_mono hf Subset.rfl sdiff_subset
  linarith only [hsum s, hsum (s \ t), wt_comm hsym s (s \ t), hle]

private lemma min_prune [DecidableEq V] {f : V → V → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hsym : ∀ i j, f i j = f j i) (u : Finset V) {d : ℝ}
    (hu : d * u.card < wt f u u) : ∃ t ⊆ u, t.Nonempty ∧ ∀ x ∈ t, d ≤ 2 * ∑ y ∈ t, f x y := by
  let obj (s : Finset V) : ℝ := wt f s s - d*s.card
  obtain ⟨t, ht, hmax⟩ := exists_max_image u.powerset obj ⟨u, mem_powerset.mpr Subset.rfl⟩
  replace ht := mem_powerset.mp ht
  have h0 : 0 < obj t := lt_of_lt_of_le (sub_pos.mpr hu) (hmax _ (mem_powerset.mpr Subset.rfl))
  refine ⟨t, ht, ?_, ?_⟩
  · by_contra! he
    simp [he,obj,wt] at h0
  · intro x hx
    have h1 := hmax (t.erase x) (mem_powerset.mpr ((erase_subset _ _).trans ht))
    have h2 := wt_delete hf hsym (s := t) (t := {x}) (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase] at h2
    simp only [wt, sum_singleton] at h2
    dsimp only [obj, wt] at h1
    have hcard : ((t.erase x).card : ℝ) = t.card - 1 := by
      rw [card_erase_of_mem hx, Nat.cast_sub (Finset.card_pos.mpr ⟨x,hx⟩), Nat.cast_one]
    rw [hcard] at h1
    linarith only [h1,h2]

private lemma trim [DecidableEq V] {f : V → V → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hsym : ∀ i j, f i j = f j i) (s : Finset V) (hn : s.Nonempty)
    {β lam k : ℝ} (hβ : 0 < β) (hlam : 0 < lam) (hk : 0 < k)
    (hkpow : 8 * (2:ℝ)^(β+1) ≤ k ^ β)
    (hmax : ∀ u ⊆ s, wt f u u ≤ lam * (u.card:ℝ)^(β+1))
    (heq : wt f s s = lam * (s.card:ℝ)^(β+1)) :
    ∃ t ⊆ s, t.Nonempty ∧ ∀ v ∈ t,
      lam * (s.card:ℝ)^β / 8 ≤ ∑ y ∈ t, f v y ∧
      ∑ y ∈ t, f v y ≤ k * (lam * (s.card:ℝ)^β) := by
  let d : ℝ := lam * (s.card:ℝ)^β
  have hn' : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  have hd : 0 < d := mul_pos hlam (Real.rpow_pos_of_pos hn' _)
  have he : wt f s s = s.card*d := by
    rw [heq, Real.rpow_add_one (ne_of_gt hn')]; dsimp [d]; ring
  let g (x : V) : ℝ := ∑ y ∈ s, f x y
  let a := s.filter (fun x => k*d < g x)
  have ha : a ⊆ s := filter_subset ..
  have hac : (a.card:ℝ) ≤ s.card / k := by
    apply (le_div_iff₀ hk).mpr
    apply (le_of_mul_le_mul_right · hd)
    calc
      (a.card:ℝ)*k*d = a.card * (k*d) := by ring
      _ ≤ ∑ x ∈ a, g x := by
        simpa [nsmul_eq_mul] using a.card_nsmul_le_sum g (k*d)
          (fun x hx => (mem_filter.mp hx).2.le)
      _ = wt f a s := rfl
      _ ≤ wt f s s := wt_mono hf ha Subset.rfl
      _ = _ := he
  have hmass : wt f a s ≤ (s.card:ℝ)*d / 8 := by
    by_cases hema : a = ∅
    · simp only [hema,wt, sum_empty]; positivity
    have hapos : 0 < (a.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hema)
    obtain ⟨u,hu,huac,hweight⟩ := avg_subset (fun y => ∑ x ∈ a, f y x) s (card_le_card ha)
    change a.card * wt f s a ≤ s.card * wt f u a at hweight
    rw [wt_comm hsym s a] at hweight
    have hsize : (((u ∪ a).card:ℕ):ℝ) ≤ 2*(a.card:ℝ) := by
      have hh := card_union_le u a
      rw [huac] at hh
      exact_mod_cast (show (u ∪ a).card ≤ 2*a.card by omega)
    have hpow : ((u ∪ a).card:ℝ)^(β+1) ≤ (2*(a.card:ℝ)) ^ (β+1) :=
      Real.rpow_le_rpow (by positivity) hsize (by positivity)
    have hbound : wt f u a ≤ lam * (2*(a.card:ℝ)) ^ (β+1) :=
      (wt_mono hf subset_union_left subset_union_right).trans <|
        (hmax (u∪a) (union_subset hu ha)).trans (mul_le_mul_of_nonneg_left hpow hlam.le)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _),
      Real.rpow_add_one (ne_of_gt hapos)] at hbound
    have hb : wt f a s ≤ s.card * lam * (2:ℝ)^(β+1) * (a.card:ℝ)^β := by
      apply (le_of_mul_le_mul_left · hapos)
      exact hweight.trans (by calc
        (s.card:ℝ) * wt f u a ≤ s.card * (lam * ((2:ℝ)^(β+1) * ((a.card:ℝ)^β * a.card))) :=
          mul_le_mul_of_nonneg_left hbound hn'.le
        _ = _ := by ring)
    have hpp := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ a.card) hac hβ.le
    rw [Real.div_rpow hn'.le hk.le] at hpp
    have hk' : 0 < k ^ β := Real.rpow_pos_of_pos hk _
    have hfrac : (2:ℝ) ^ (β+1) / k ^ β ≤ 1/8 := by
      apply (div_le_iff₀ hk').mpr
      linarith only [hkpow]
    calc wt f a s ≤ s.card * lam * (2:ℝ)^(β+1) * (a.card:ℝ)^β := hb
      _ ≤ s.card * lam * (2:ℝ)^(β+1) * ((s.card:ℝ)^β/k^β) := by gcongr
      _ = ((s.card:ℝ)*d) * ((2:ℝ)^(β+1)/k^β) := by dsimp [d]; ring
      _ ≤ ((s.card:ℝ)*d) * (1/8) := by gcongr
      _ = _ := by ring
  have hnew : d/4 * ((s \ a).card:ℝ) < wt f (s \ a) (s \ a) := by
    have hdiff := wt_delete hf hsym ha
    rw [he] at hdiff
    have hc : ((s \ a).card:ℝ) ≤ s.card := by exact_mod_cast card_le_card sdiff_subset
    have hc' := mul_le_mul_of_nonneg_left hc hd.le
    nlinarith only [hmass,hdiff,hc',mul_pos hn' hd]
  obtain ⟨t,ht,htn,hlow⟩ := min_prune hf hsym (s \ a) hnew
  refine ⟨t,ht.trans sdiff_subset,htn,fun x hx => ⟨?_,?_⟩⟩
  · change d/8 ≤ _; linarith only [hlow x hx]
  · have hx' := mem_sdiff.mp (ht hx)
    have hnot : ¬ k * d < g x := fun hh => hx'.2 (mem_filter.mpr ⟨hx'.1,hh⟩)
    exact (sum_le_sum_of_subset_of_nonneg (ht.trans sdiff_subset) (fun y _ _ => hf x y)).trans
      (le_of_not_gt hnot)

private lemma find_densest [Fintype V] [DecidableEq V] [Nonempty V]
    (f : V → V → ℝ) {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (h : c * (Fintype.card V : ℝ)^(β+1) ≤ wt f univ univ) :
    ∃ s : Finset V, s.Nonempty ∧ ∃ lam : ℝ, c ≤ lam ∧
      wt f s s = lam * (s.card:ℝ)^(β+1) ∧
      ∀ u ⊆ s, wt f u u ≤ lam * (u.card:ℝ)^(β+1) := by
  classical
  let dens (u : Finset V) := wt f u u / (u.card:ℝ)^(β+1)
  obtain ⟨s,_,hs⟩ := exists_max_image (univ : Finset (Finset V)) dens univ_nonempty
  have hnn : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (Fintype.card V : ℝ)^(β+1) := Real.rpow_pos_of_pos hnn _
  have hcs : c ≤ dens s := (show c ≤ dens univ by
    dsimp only [dens]; rw [card_univ]; exact (le_div_iff₀ hpos).mpr h).trans (hs _ (mem_univ _))
  have hsne : s.Nonempty := by
    by_contra! he
    simp [he,dens,wt] at hcs
    linarith only [hcs,hc]
  have hspos : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hsne
  refine ⟨s,hsne,dens s,hcs,?_ ,?_⟩
  · dsimp only [dens]; rw [div_mul_cancel₀ _ (ne_of_gt <| Real.rpow_pos_of_pos hspos _)]
  · intro u _
    by_cases hu : u = ∅
    · have hd : 0 ≤ dens s := hc.le.trans hcs
      simp [hu,wt,Real.zero_rpow (ne_of_gt (show 0 < β+1 by linarith))]
    have hn : 0 < (u.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hu)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hn _)).mp (hs _ (mem_univ u))

private lemma degree_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (v : s) : (((G.induce (s:Set V)).degree v):ℝ) =
    ∑ y ∈ s, (if G.Adj v y then (1:ℝ) else 0) := by
  classical
  rw [← (G.induce (s:Set V)).card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rw [Finset.sum_subtype (p := fun y => y ∈ s) s (fun _ => Iff.rfl), Finset.sum_boole]
  rfl

private lemma wt_adj_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    wt (fun x y => if G.Adj x y then (1:ℝ) else 0) univ univ = 2*(G.edgeFinset.card:ℝ) := by
  unfold wt
  simp_rw [sum_boole, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

universe u

/-- Elementary finite version of the almost-regular reduction. For fixed β>0 there is a uniform
K such that any graph with e≥c·n^(1+β) (c positive) has a nonempty induced subgraph with
maximum degree ≤ K times its minimum, and minimum degree ≥ (c/8)·order^β. In particular arbitrary
large input c gives arbitrarily large normalized minimum degree. -/
theorem exists_almostRegular_induce (β : ℝ) (hβ : 0 < β) :
    ∃ K : ℕ, 0 < K ∧ ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (c : ℝ), 0 < c →
        c * (Fintype.card V : ℝ) ^ (1+β) ≤ G.edgeFinset.card →
        ∃ t : Finset V, t.Nonempty ∧
          (c / 8) * (t.card:ℝ)^β ≤ (G.induce (t:Set V)).minDegree ∧
          (G.induce (t:Set V)).maxDegree ≤ K * (G.induce (t:Set V)).minDegree := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((8 * (2:ℝ)^(β+1)) ^ β⁻¹)
  have hkpos : (0:ℝ) < k := lt_trans (by positivity) hk
  have hkpow : 8 * (2:ℝ)^(β+1) ≤ (k:ℝ)^β := by
    rw [← Real.rpow_inv_le_iff_of_pos (by positivity) hkpos.le hβ]; exact hk.le
  refine ⟨8*k,by exact Nat.mul_pos (by decide) (by exact_mod_cast hkpos),?_⟩
  intro V _ _ G _ c hc h
  classical
  let f (x y : V) : ℝ := if G.Adj x y then 1 else 0
  have hf (x y : V) : 0 ≤ f x y := by dsimp [f]; split <;> norm_num
  have hsym x y : f x y = f y x := by
    by_cases h : G.Adj x y
    · simp [f,h,h.symm]
    · simp [f,h,mt (G.adj_comm y x).mp h]
  have he := wt_adj_univ G
  change wt f univ univ = _ at he
  rw [add_comm (1:ℝ) β] at h
  have hwt : c * (Fintype.card V:ℝ) ^ (β+1) ≤ wt f univ univ := by
    rw [he]; refine h.trans ?_
    linarith only [show (0:ℝ) ≤ G.edgeFinset.card by positivity]
  obtain ⟨s,hs,lam,hcLam,hsLam,hsmax⟩ := find_densest f hβ hc hwt
  obtain ⟨t,ht,htn,hv⟩ := trim hf hsym s hs hβ (hc.trans_le hcLam) hkpos hkpow hsmax hsLam
  have : Nonempty (↑t) := htn.coe_sort
  obtain ⟨a,ha⟩ := (G.induce (t:Set V)).exists_minimal_degree_vertex
  obtain ⟨b,hb⟩ := (G.induce (t:Set V)).exists_maximal_degree_vertex
  have hdeg (x : t) : ((G.induce (t:Set V)).degree x:ℝ) = ∑ y ∈ t, f x.val y := degree_eq_sum G t x
  have ha' := (hv a a.property).1
  have hb' := (hv b b.property).2
  rw [← hdeg a, ← ha] at ha'
  rw [← hdeg b, ← hb] at hb'
  refine ⟨t,htn,?_,?_⟩
  · refine le_trans ?_ ha'
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul hcLam (Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_card ht) hβ.le)
      (by positivity) (hc.le.trans hcLam)
  · exact_mod_cast (calc ((G.induce (t:Set V)).maxDegree : ℝ)
        ≤ k * (lam*(s.card:ℝ)^β) := hb'
      _ ≤ (8 * (k:ℝ)) * (G.induce (t:Set V)).minDegree := by
        have := mul_le_mul_of_nonneg_left ha' hkpos.le
        linarith only [this])

end Regularization
end Erdos571.Anchor
