import Submission.RouteBall

/-! # Indexed demands, loads, and a stopped greedy batch

At each step we select the least still-feasible demand index and choose a short
residual path for it. The recursion terminates by strict decrease of the number
of outstanding demands. Equal-terminal demands are allowed throughout.
-/

namespace EG.Routing
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

abbrev Terminals (I : Finset ℕ) (a b : ℕ → V) (Q : Finset V) : Prop :=
  ∀ i ∈ I, a i ∈ Q ∧ b i ∈ Q

abbrev LoadBound (I : Finset ℕ) (a b : ℕ → V) (Q : Finset V) (D : ℕ) : Prop :=
  ∀ x ∈ Q, (I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card ≤ D

theorem loadBound_subset {I J : Finset ℕ} {a b : ℕ → V} {Q : Finset V} {D : ℕ}
    (h : LoadBound I a b Q D) (hJ : J ⊆ I) : LoadBound J a b Q D := fun x hx =>
  (Nat.add_le_add (card_le_card (filter_subset_filter _ hJ))
    (card_le_card (filter_subset_filter _ hJ))).trans (h x hx)

/-- Each pair contributes exactly two terminal occurrences (also when its ends coincide). -/
theorem twice_card_le {I : Finset ℕ} {a b : ℕ → V} {Q : Finset V} {D : ℕ}
    (ht : Terminals I a b Q) (hd : LoadBound I a b Q D) : 2*I.card ≤ Q.card * D := by
  have ha := card_eq_sum_card_fiberwise (show (I : Set ℕ).MapsTo a Q from fun i hi => (ht i hi).1)
  have hb := card_eq_sum_card_fiberwise (show (I : Set ℕ).MapsTo b Q from fun i hi => (ht i hi).2)
  calc 2*I.card = ∑ x ∈ Q, ((I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card) := by
            rw [sum_add_distrib, ← ha, ← hb, two_mul]
       _ ≤ ∑ _x ∈ Q, D := sum_le_sum hd
       _ = _ := by simp

/-- A set meeting every demand in `R` can account for at most its total terminal load. -/
theorem card_le_of_touching {I R : Finset ℕ} {a b : ℕ → V} {P Q : Finset V} {D : ℕ}
    (hd : LoadBound I a b Q D) (hRI : R ⊆ I) (hPQ : P ⊆ Q)
    (hhit : ∀ i ∈ R, a i ∈ P ∨ b i ∈ P) : R.card ≤ P.card * D := by
  have hsub : R ⊆ (I.filter fun i => a i ∈ P) ∪ (I.filter fun i => b i ∈ P) := by
    intro i hi; apply mem_union.mpr
    exact (hhit i hi).imp (fun h => mem_filter.mpr ⟨hRI hi,h⟩) (fun h => mem_filter.mpr ⟨hRI hi,h⟩)
  calc R.card ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
       _ = ∑ x ∈ P, ((I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card) := by
            rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter]
       _ ≤ ∑ _x ∈ P, D := sum_le_sum fun x hx => hd x (hPQ hx)
       _ = _ := by simp

/-- A simultaneous packing on a specified set of demand indices. -/
structure Batch (E : Edges V) (Q : Finset V) (ℓ : ℕ) (I : Finset ℕ) (a b : ℕ → V)
    (f : ℕ → List V) : Prop where
  path : ∀ i ∈ I, ShortPath E Q ℓ (a i) (b i) (f i)
  disj : (I : Set ℕ).PairwiseDisjoint fun i => pedges (f i)

def used (J : Finset ℕ) (f : ℕ → List V) : Edges V := J.biUnion fun i => pedges (f i)

theorem Batch.used_le {E : Edges V} {Q : Finset V} {ℓ : ℕ} {J : Finset ℕ} {a b : ℕ → V}
    {f : ℕ → List V} (h : Batch E Q ℓ J a b f) : (used J f).card ≤ ℓ * J.card := by
  calc (used J f).card ≤ ∑ j ∈ J, (pedges (f j)).card := card_biUnion_le
       _ ≤ ∑ _j ∈ J, ℓ := sum_le_sum fun j hj => (h.path j hj).card_edges_le
       _ = _ := by simp [Nat.mul_comm]

theorem Batch.mono_edges {E E' : Edges V} {Q : Finset V} {ℓ : ℕ} {J : Finset ℕ} {a b : ℕ → V}
    {f : ℕ → List V} (h : Batch E Q ℓ J a b f) (he : E ⊆ E') : Batch E' Q ℓ J a b f :=
  ⟨fun j hj => (h.path j hj).mono he Subset.rfl,h.disj⟩

theorem Batch.empty (E : Edges V) (Q : Finset V) (ℓ : ℕ) (a b : ℕ → V) (f : ℕ → List V) :
    Batch E Q ℓ ∅ a b f := ⟨by simp, by simp⟩

private theorem Batch.insert_unused {E : Edges V} {Q : Finset V} {ℓ : ℕ} {J : Finset ℕ} {a b : ℕ → V}
    {f : ℕ → List V} (h : Batch E Q ℓ J a b f) {i : ℕ} {l : List V}
    (hl : ShortPath (E \ used J f) Q ℓ (a i) (b i) l) :
    Batch E Q ℓ (insert i J) a b (fun j => if j = i then l else f j) := by
  have hdis (j : ℕ) (hj : j ∈ J) : Disjoint (pedges l) (pedges (f j)) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp (hl.1.2.2.2.2 he)).2 (mem_biUnion.mpr ⟨j,hj,he'⟩)
  constructor
  · intro j hj
    by_cases hji : j = i
    · subst j; simpa using hl.mono sdiff_subset Subset.rfl
    · simpa only [if_neg hji] using h.path j ((mem_insert.mp hj).resolve_left hji)
  · intro j hj k hk hjk
    change Disjoint (pedges (if j = i then l else f j)) (pedges (if k = i then l else f k))
    by_cases hji : j = i
    · subst j; have hki := Ne.symm hjk
      simpa [hki] using hdis k ((mem_insert.mp hk).resolve_left hki)
    · have hj' := (mem_insert.mp hj).resolve_left hji
      by_cases hki : k = i
      · subst k; simpa [hji] using (hdis j hj').symm
      · simpa only [if_neg hji,if_neg hki] using h.disj hj' ((mem_insert.mp hk).resolve_left hki) hjk

/-- Output of one greedy pass in a fresh slice. `stuck` tests *all* remaining pairs. -/
structure Stopped (E : Edges V) (Q : Finset V) (ℓ : ℕ) (I : Finset ℕ) (a b : ℕ → V) where
  routed : Finset ℕ
  paths : ℕ → List V
  subset : routed ⊆ I
  batch : Batch E Q ℓ routed a b paths
  stuck : ∀ i ∈ I \ routed, ¬ ∃ l, ShortPath (E \ used routed paths) Q ℓ (a i) (b i) l

/-- Extend a partial routing until no unused short path serves any remaining demand.
We only use classical choice for a short path after choosing the least feasible index. -/
noncomputable def greedyFinish (E : Edges V) (Q : Finset V) (ℓ : ℕ) (I : Finset ℕ) (a b : ℕ → V)
    (J : Finset ℕ) (f : ℕ → List V) (hJ : J ⊆ I) (h : Batch E Q ℓ J a b f) : Stopped E Q ℓ I a b := by
  classical
  let candidates := (I \ J).filter fun i => ∃ l, ShortPath (E \ used J f) Q ℓ (a i) (b i) l
  by_cases hn : candidates.Nonempty
  · let i := candidates.min' hn
    have hi := mem_filter.mp (candidates.min'_mem hn)
    have hi' : i ∈ I ∧ i ∉ J := mem_sdiff.mp hi.1
    have hsub : insert i J ⊆ I := insert_subset hi'.1 hJ
    have hsmaller : I.card - (insert i J).card < I.card - J.card := by
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hi'.2] at hc ⊢; omega
    exact greedyFinish E Q ℓ I a b (insert i J) _ hsub
      (h.insert_unused hi.2.choose_spec)
  · exact ⟨J,f,hJ,h,fun i hi hfeas => hn ⟨i,mem_filter.mpr ⟨hi,hfeas⟩⟩⟩
termination_by I.card - J.card

def greedyBatch (E : Edges V) (Q : Finset V) (ℓ : ℕ) (I : Finset ℕ) (a b : ℕ → V) :
    Stopped E Q ℓ I a b := greedyFinish E Q ℓ I a b ∅ (fun _ => []) (empty_subset _) (.empty ..)

end
end EG.Routing
