import FormalConjecturesUtil

/-! # Large weight forces a matching or a large star in a bipartite graph -/

open scoped BigOperators NNReal ENNReal
open Finset Function MeasureTheory ProbabilityTheory

namespace Erdos66.Tail

private theorem comp_cons21 {X Y : Type*} {r : ℕ} (e : X) (f : Fin r → X) (k : X → Y) :
    k ∘ Fin.cons e f = Fin.cons (k e) (k ∘ f) := by
  funext i
  cases i using Fin.cases <;> simp

/-- A finite nonnegative edge-weighted bipartite graph admits an ordered matching
if its total weight is larger than twice the star bound times the requested size. -/
theorem exists_matching_of_weight {U V : Type*} [DecidableEq U] [DecidableEq V]
    (E : Finset (U × V)) (w : U × V → ℕ) (D r : ℕ)
    (hr : ∀ u, ∑ e ∈ E with e.1 = u, w e ≤ D)
    (hc : ∀ v, ∑ e ∈ E with e.2 = v, w e ≤ D)
    (hm : (2*D)*r < ∑ e ∈ E, w e) :
    ∃ f : Fin r → U × V, (∀ i, f i ∈ E) ∧ Injective (Prod.fst ∘ f) ∧ Injective (Prod.snd ∘ f) := by
  classical
  induction r generalizing E with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ r ih =>
    have hne : E.Nonempty := by
      by_contra hn
      simp_all
    obtain ⟨e,he⟩ := hne
    let E' := E.filter fun z => z.1 ≠ e.1 ∧ z.2 ≠ e.2
    have hmon (P : U × V → Prop) [DecidablePred P] :
        ∑ z ∈ E' with P z, w z ≤ ∑ z ∈ E with P z, w z :=
      sum_le_sum_of_subset <| filter_subset_filter _ (filter_subset ..)
    have hpartition : (∑ z ∈ E, w z) ≤ (∑ z ∈ E', w z) + D + D := by
      have h' : (∑ z ∈ E, w z) ≤ (∑ z ∈ E', w z) +
          (∑ z ∈ E with z.1=e.1, w z) + ∑ z ∈ E with z.2=e.2, w z := by
        simp only [E', sum_filter, ←sum_add_distrib]
        exact sum_le_sum fun z _ => by
          by_cases h₁ : z.1 = e.1 <;> by_cases h₂ : z.2 = e.2 <;> simp_all
      exact h'.trans <| add_le_add (Nat.add_le_add_left (hr _) _) (hc _)
    obtain ⟨f,hf,h1,h2⟩ := ih E' (fun u => (hmon _).trans (hr u))
      (fun v => (hmon _).trans (hc _)) (by rw [Nat.mul_succ] at hm; omega)
    let g : Fin (r+1) → U × V := Fin.cons e f
    refine ⟨g, Fin.cases he (fun i => (mem_filter.mp (hf i)).1), ?_, ?_⟩
    · rw [show Prod.fst ∘ g = _ from comp_cons21 e f Prod.fst, Fin.cons_injective_iff]
      exact ⟨fun ⟨i, h⟩ => (mem_filter.mp (hf i)).2.1 h, h1⟩
    · rw [show Prod.snd ∘ g = _ from comp_cons21 e f Prod.snd, Fin.cons_injective_iff]
      exact ⟨fun ⟨i, h⟩ => (mem_filter.mp (hf i)).2.2 h, h2⟩

/-- First-moment upper bound for existence of a matching between selected independent vertices.
The absence of an `r!` denominator is harmless for the small-mean regime. -/
theorem measure_matching_le {U V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : U ⊕ V → Set Ω} (hind : iIndepSet A μ) (E : Finset (U × V)) (r : ℕ) :
    μ {ω | ∃ f : Fin r → U × V, (∀ i, f i ∈ E) ∧ Injective (Prod.fst ∘ f) ∧
        Injective (Prod.snd ∘ f) ∧ ∀ i, ω ∈ A (.inl (f i).1) ∧ ω ∈ A (.inr (f i).2)} ≤
      (∑ e ∈ E, μ (A (.inl e.1)) * μ (A (.inr e.2))) ^ r := by
  classical
  let F := Fintype.piFinset fun _ : Fin r => E
  let F' := F.filter fun f => Injective (Prod.fst ∘ f) ∧ Injective (Prod.snd ∘ f)
  let g (f : Fin r → U × V) := Sum.map (Prod.fst ∘ f) (Prod.snd ∘ f)
  let event (f : Fin r → U × V) := ⋂ j, A (g f j)
  refine (measure_mono (t := ⋃ f ∈ F', event f) ?_).trans ?_
  · rintro ω ⟨f,hF,h1,h2,hs⟩
    refine Set.mem_iUnion.2 ⟨f, Set.mem_iUnion.2 ⟨mem_filter.2 ⟨Fintype.mem_piFinset.2 hF, h1, h2⟩, ?_⟩⟩
    apply Set.mem_iInter.2
    rintro (i|i)
    · exact (hs i).1
    · exact (hs i).2
  · refine (measure_biUnion_finset_le _ _).trans ?_
    rw [sum_pow']
    apply le_trans (b := ∑ f ∈ F', ∏ i, μ (A (.inl (f i).1)) * μ (A (.inr (f i).2)))
    · refine sum_le_sum fun f hf => le_of_eq ?_
      obtain ⟨h1,h2⟩ := (mem_filter.mp hf).2
      have hj := hind.precomp (g := g f) (h1.sumMap h2)
      simpa [event, Fintype.prod_sum_type, prod_mul_distrib, g] using hj.meas_biInter univ
    · exact sum_le_sum_of_subset (filter_subset ..)

open scoped Classical in
noncomputable def activeEdges {U V Ω : Type*} (A : U ⊕ V → Set Ω) (E : Finset (U × V))
    (ω : Ω) : Finset (U × V) := E.filter fun e => ω ∈ A (.inl e.1) ∧ ω ∈ A (.inr e.2)

/-- Bound a weighted quadratic Bernoulli tail by marginal star tails plus the cost of a matching.
The first two terms are sums over individual row/column neighbor events. -/
theorem measure_weighted_graph_le {U V Ω : Type*} [DecidableEq U] [DecidableEq V] [MeasurableSpace Ω]
    {μ : Measure Ω} {A : U ⊕ V → Set Ω} (hind : iIndepSet A μ) (E : Finset (U × V))
    (w : U × V → ℕ) (D r : ℕ) :
    μ {ω | 2*D*r < ∑ e ∈ activeEdges A E ω, w e} ≤
    (∑ u ∈ E.image Prod.fst, μ {ω | D < ∑ e ∈ activeEdges A E ω with e.1=u, w e}) +
    (∑ v ∈ E.image Prod.snd, μ {ω | D < ∑ e ∈ activeEdges A E ω with e.2=v, w e}) +
    (∑ e ∈ E, μ (A (.inl e.1)) * μ (A (.inr e.2))) ^ r := by
  classical
  let Ubad (u : U) := {ω | D < ∑ e ∈ activeEdges A E ω with e.1=u, w e}
  let Vbad (v : V) := {ω | D < ∑ e ∈ activeEdges A E ω with e.2=v, w e}
  have hsub : ∀ ω, activeEdges A E ω ⊆ E := fun _ => filter_subset ..
  refine (measure_mono (t := ((⋃ u ∈ E.image Prod.fst, Ubad u) ∪ (⋃ v ∈ E.image Prod.snd, Vbad v)) ∪ _) ?_).trans <|
    (measure_union_le ..).trans <| add_le_add
      ((measure_union_le ..).trans <| add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _))
      (measure_matching_le hind E r)
  intro ω hsum
  by_cases hu : ∀ u, ∑ e ∈ activeEdges A E ω with e.1=u, w e ≤ D
  · by_cases hv : ∀ v, ∑ e ∈ activeEdges A E ω with e.2=v, w e ≤ D
    · right
      obtain ⟨f, hf, h1, h2⟩ := exists_matching_of_weight _ w D r hu hv hsum
      exact ⟨f, fun i => hsub _ (hf i), h1, h2, fun i => (mem_filter.mp (hf i)).2⟩
    · push Not at hv
      obtain ⟨v,hv⟩ := hv
      obtain ⟨e,he⟩ : (filter (fun e => e.2=v) (activeEdges A E ω)).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h
        simp [h] at hv
      exact Or.inl (Or.inr (Set.mem_iUnion₂.2 ⟨v, mem_image.mpr ⟨e,hsub _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩,hv⟩))
  · push Not at hu
    obtain ⟨u,hu⟩ := hu
    obtain ⟨e,he⟩ : (filter (fun e => e.1=u) (activeEdges A E ω)).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      simp [h] at hu
    exact Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨u, mem_image.mpr ⟨e,hsub _ (mem_filter.mp he).1,(mem_filter.mp he).2⟩,hu⟩))

end Erdos66.Tail
