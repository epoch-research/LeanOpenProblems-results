import FormalConjecturesUtil

/-! # A sparse bipartite graph tail bound

A dense subgraph contains either a substantial matching or a substantial star. A
union bound for those two witnesses bounds the probability of many simultaneous
edges, even when the edge events are dependent at a common endpoint. -/

namespace Erdos66.Sparse
open Finset Function MeasureTheory Set
open scoped BigOperators ENNReal

section Finite
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

private lemma select_n {α : Type*} {S : Finset α} {k : ℕ} (hk : k ≤ S.card) :
    ∃ f : Fin k → α, Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq hk
  let g := (t.equivFinOfCardEq hcard).symm
  exact ⟨fun i ↦ (g i).val, Subtype.val_injective.comp g.injective, fun i ↦ ht (g i).property⟩

/-- Greedily deleting the row and column of an edge gives a matching when the
number of edges is at least twice the maximum degree times the desired size. -/
theorem matching_of_deg {d : ℕ} (hd : 0 < d) (k : ℕ) (E : Finset (U × V))
    (hU : ∀ u, #(E.filter (fun e ↦ e.1 = u)) ≤ d)
    (hV : ∀ v, #(E.filter (fun e ↦ e.2 = v)) ≤ d)
    (hE : 2*d*k ≤ E.card) :
    ∃ f : Fin k → U, ∃ g : Fin k → V, Injective f ∧ Injective g ∧ ∀ i, (f i,g i) ∈ E := by
  induction k generalizing E with
  | zero => exact ⟨Fin.elim0, Fin.elim0, isEmptyElim, isEmptyElim, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨⟨u,v⟩, huv⟩ := card_pos.mp (show 0 < E.card by nlinarith)
    let B := E.filter (fun e ↦ e.1 = u ∨ e.2 = v)
    let R := E \ B
    have hBR : B ⊆ E := filter_subset ..
    have hR : R ⊆ E := sdiff_subset
    have hB : #B ≤ 2*d := by
      dsimp [B]; rw [filter_or]
      refine (Finset.card_union_le _ _).trans ?_
      exact (add_le_add (hU u) (hV v)).trans (by omega)
    have hRE : 2*d*k ≤ #R := by
      dsimp [R]; rw [card_sdiff_of_subset hBR]; rw [Nat.mul_succ] at hE; omega
    obtain ⟨f,g,hf,hg,hfg⟩ := ih R
      (fun x ↦ (Finset.card_le_card (filter_subset_filter _ hR)).trans (hU x))
      (fun y ↦ (Finset.card_le_card (filter_subset_filter _ hR)).trans (hV y)) hRE
    have hne (i) : f i ≠ u ∧ g i ≠ v := by
      have hh := mem_sdiff.mp (hfg i)
      simpa [B,hh.1] using hh.2
    refine ⟨Fin.cons u f, Fin.cons v g, Fin.cons_injective_iff.mpr ⟨?_,hf⟩,
      Fin.cons_injective_iff.mpr ⟨?_,hg⟩, ?_⟩
    · rintro ⟨i,hi⟩; exact (hne i).1 hi
    · rintro ⟨i,hi⟩; exact (hne i).2 hi
    · intro i; cases i using Fin.cases with
      | zero => simpa using huv
      | succ i => simpa using hR (hfg i)

/-- Witness alternative for a large finite set of active edges. -/
theorem matching_or_star (r : ℕ) (hr : 0 < r) (E : Finset (U × V)) (hE : 2*r*r ≤ #E) :
    (∃ f : Fin r → U, ∃ g : Fin r → V, Injective f ∧ Injective g ∧ ∀ i, (f i,g i) ∈ E) ∨
    (∃ u, ∃ g : Fin r → V, Injective g ∧ ∀ i, (u,g i) ∈ E) ∨
    (∃ v, ∃ f : Fin r → U, Injective f ∧ ∀ i, (f i,v) ∈ E) := by
  by_cases hu : ∃ u, r < #(E.filter (fun e ↦ e.1 = u))
  · obtain ⟨u,hu⟩ := hu
    obtain ⟨f,hf,h⟩ := select_n hu.le
    have h' (i) := mem_filter.mp (h i)
    refine Or.inr <| Or.inl ⟨u,fun i ↦ (f i).2, fun _ _ hij ↦ hf (Prod.ext ?_ hij), ?_⟩
    · exact (h' _).2.trans (h' _).2.symm
    · intro i; simpa [← (h' i).2] using (h' i).1
  by_cases hv : ∃ v, r < #(E.filter (fun e ↦ e.2 = v))
  · obtain ⟨v,hv⟩ := hv
    obtain ⟨f,hf,h⟩ := select_n hv.le
    have h' (i) := mem_filter.mp (h i)
    refine Or.inr <| Or.inr ⟨v,fun i ↦ (f i).1, fun _ _ hij ↦ hf (Prod.ext hij ?_), ?_⟩
    · exact (h' _).2.trans (h' _).2.symm
    · intro i; simpa [← (h' i).2] using (h' i).1
  push Not at hu hv
  exact Or.inl <| matching_of_deg hr _ E hu hv hE
end Finite

section Measure
variable {Ω U V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype V]

private theorem sum_seq (p : U → ℝ≥0∞) (r : ℕ) :
    (∑ f : Fin r → U, ∏ i, p (f i)) = (∑ u, p u)^r := by
  classical
  rw [← Fintype.prod_sum (fun (_ : Fin r) (u : U) ↦ p u)]; simp

/-- A tuple union bound with predicates restricting the allowed witnesses. -/
theorem witness_bound (μ : Measure Ω) (r : ℕ) (A : U → Set Ω) (P : (Fin r → U) → Prop)
    (p : U → ℝ≥0∞) (h : ∀ f, P f → μ (⋂ i, A (f i)) ≤ ∏ i, p (f i)) :
    μ {ω | ∃ f, P f ∧ ∀ i, ω ∈ A (f i)} ≤ (∑ u, p u)^r := by
  classical
  let B (f : Fin r → U) := if P f then ⋂ i, A (f i) else ∅
  calc
    _ ≤ μ (⋃ f, B f) := by
      apply measure_mono; rintro w ⟨f,hf,hw⟩; exact mem_iUnion.mpr ⟨f, by simp [B,hf,hw]⟩
    _ ≤ ∑ f, μ (B f) := by simpa only [tsum_fintype] using measure_iUnion_le B
    _ ≤ ∑ f : Fin r → U, ∏ i, p (f i) := by
      apply sum_le_sum; intro f _; by_cases hf : P f <;> simp [hf,B,h]
    _ = _ := sum_seq ..

open scoped Classical in
/-- Independence of disjointly rooted edges, and simple product upper bounds for
stars, suffice to control the upper tail of the number of active edges. `J`,
`row`, and `col` can be distinct tables of upper bounds. -/
theorem measure_many_edges (μ : Measure Ω) (A : U → V → Set Ω) (r : ℕ) (hr : 0 < r)
    (J row col : U → V → ℝ≥0∞)
    (hM : ∀ (f : Fin r → U) (g : Fin r → V), Injective f → Injective g →
      μ (⋂ i, A (f i) (g i)) ≤ ∏ i, J (f i) (g i))
    (hU : ∀ (u : U) (g : Fin r → V), Injective g →
      μ (⋂ i, A u (g i)) ≤ ∏ i, row u (g i))
    (hV : ∀ (v : V) (f : Fin r → U), Injective f →
      μ (⋂ i, A (f i) v) ≤ ∏ i, col (f i) v) :
    μ {ω | 2*r*r ≤ Finset.card (univ.filter (fun e : U × V ↦ ω ∈ A e.1 e.2))} ≤
      (∑ e : U × V, J e.1 e.2)^r + (∑ u, (∑ v, row u v)^r) + ∑ v, (∑ u, col u v)^r := by
  classical
  let M := {ω | ∃ f : Fin r → U × V, (Injective (Prod.fst ∘ f) ∧ Injective (Prod.snd ∘ f)) ∧
    ∀ i, ω ∈ A (f i).1 (f i).2}
  let S (u : U) := {ω | ∃ g : Fin r → V, Injective g ∧ ∀ i, ω ∈ A u (g i)}
  let T (v : V) := {ω | ∃ f : Fin r → U, Injective f ∧ ∀ i, ω ∈ A (f i) v}
  have hM' : μ M ≤ (∑ e : U × V, J e.1 e.2)^r :=
    witness_bound μ r (fun e : U × V ↦ A e.1 e.2) (fun f ↦ Injective (Prod.fst ∘ f) ∧ Injective (Prod.snd ∘ f)) (fun e ↦ J e.1 e.2) (fun f hf ↦ hM _ _ hf.1 hf.2)
  have hS u : μ (S u) ≤ (∑ v, row u v)^r := witness_bound μ r (A u) Injective (row u) (hU u)
  have hT v : μ (T v) ≤ (∑ u, col u v)^r := witness_bound μ r (fun u ↦ A u v) Injective (fun u ↦ col u v) (hV v)
  calc
    _ ≤ μ ((M ∪ ⋃ u, S u) ∪ ⋃ v, T v) := by
      apply measure_mono; intro w hw
      let E := univ.filter (fun e : U × V ↦ w ∈ A e.1 e.2)
      have hh : 2*r*r ≤ #E := by simpa [E] using hw
      rcases matching_or_star _ hr E hh with ⟨f,g,hf,hg,hfg⟩|⟨u,g,hg,hu⟩|⟨v,f,hf,hv⟩
      · exact Or.inl <| Or.inl ⟨fun i ↦ (f i,g i), ⟨hf,hg⟩, fun i ↦ (mem_filter.mp (hfg i)).2⟩
      · exact Or.inl <| Or.inr <| mem_iUnion.mpr ⟨u,g,hg,fun i ↦ (mem_filter.mp (hu i)).2⟩
      · exact Or.inr <| mem_iUnion.mpr ⟨v,f,hf,fun i ↦ (mem_filter.mp (hv i)).2⟩
    _ ≤ (μ M + μ (⋃ u, S u)) + μ (⋃ v, T v) :=
      (measure_union_le ..).trans (add_le_add_left (measure_union_le ..) _)
    _ ≤ _ := by
      have h₂ : μ (⋃ u, S u) ≤ ∑ u, (∑ v, row u v)^r :=
        (measure_iUnion_le S).trans (by rw [tsum_fintype]; exact sum_le_sum fun i _ ↦ hS i)
      have h₃ : μ (⋃ v, T v) ≤ ∑ v, (∑ u, col u v)^r :=
        (measure_iUnion_le T).trans (by rw [tsum_fintype]; exact sum_le_sum fun i _ ↦ hT i)
      exact add_le_add (add_le_add hM' h₂) h₃
end Measure
end Erdos66.Sparse
