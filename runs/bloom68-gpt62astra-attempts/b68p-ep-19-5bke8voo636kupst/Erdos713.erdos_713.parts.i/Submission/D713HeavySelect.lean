import Submission.D713HeavyMarks

/-! Greedy packing of marked repeated pairs, with a book-weighted charging
argument. In particular, the loss does not depend on the number of dyadic scales. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Heavy
open Finset SimpleGraph Function
open scoped Classical
noncomputable section

/-- Take a heaviest remaining mark, discard its closed neighborhood, and recurse. -/
theorem greedy {α β : Type*} (M : α → Finset β) (ne : ∀ p, (M p).Nonempty) (w : α → ℕ) (P : Finset α) :
    ∃ Q ⊆ P, (Q : Set α).PairwiseDisjoint M ∧
      ∀ f ∈ P, ∃ g ∈ Q, w f ≤ w g ∧ ¬ Disjoint (M f) (M g) := by
  classical
  induction P using Finset.strongInductionOn with | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|pos
    · exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨g,hg,top⟩ := P.exists_max_image w pos
    let R := P.filter fun f ↦ Disjoint (M f) (M g)
    have lt : R ⊂ P := (ssubset_iff_of_subset (filter_subset ..)).mpr
      ⟨g,hg,fun h ↦ (ne g).ne_empty (disjoint_self.mp (mem_filter.mp h).2)⟩
    obtain ⟨Q,hQ,sep,cover⟩ := ih R lt
    refine ⟨insert g Q,insert_subset hg (hQ.trans (filter_subset ..)),?_,?_⟩
    · rw [coe_insert]; exact sep.insert fun j hj _ ↦ ((mem_filter.mp (hQ hj)).2).symm
    · intro f hf; by_cases h : Disjoint (M f) (M g)
      · obtain ⟨q,hq,hw,hit⟩ := cover _ (mem_filter.mpr ⟨hf,h⟩)
        exact ⟨q,mem_insert_of_mem hq,hw,hit⟩
      · exact ⟨g,mem_insert_self ..,top _ hf,h⟩

theorem real_card_biUnion {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → Finset β) {K : ℝ}
    (le : ∀ i ∈ S, ((f i).card:ℝ) ≤ K) : ((S.biUnion f).card:ℝ) ≤ S.card*K := by
  calc _ ≤ ((∑ i ∈ S, (f i).card:ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
       _ ≤ _ := by rw [Nat.cast_sum]; simpa only [sum_const,nsmul_eq_mul] using sum_le_sum le

variable {V : Type} [Fintype V] {G : SimpleGraph V} (D : Deck G) {θ : ℝ}

structure Selection (θ : ℝ) where
  reps : Finset (Tuple V)
  heavy : reps ⊆ D.heavy
  sep : (reps : Set (Tuple V)).PairwiseDisjoint (mark D θ)

def cost (C θ : ℝ) := width θ * (1 + 1/θ) * C

/-- A maximal packing covers all heavy books. Each name covered costs at most
`(1+1/θ) C √n` books, not just that many different marks. -/
theorem select {c C : ℝ} (hC : 0 < C) (hθ : 0 < θ) (reg : D.Regular c C) :
    ∃ S : Selection D θ, (D.heavy.card:ℝ) ≤ S.reps.card * cost C θ * Real.sqrt (Fintype.card V) := by
  obtain ⟨Q,hQ,sep,cover⟩ := greedy (mark D θ) (fun f ↦ ⟨f A,mark_a D f⟩) D.mulPair D.heavy
  let Z := Q.biUnion (mark D θ)
  let through (z : V) := D.books.filter fun f ↦ z ∈ mark D θ f
  have sub : D.heavy ⊆ Z.biUnion through := by
    intro f hf; obtain ⟨g,hg,_,hit⟩ := cover f hf; obtain ⟨z,h₁,h₂⟩ := not_disjoint_iff.mp hit
    exact mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨g,hg,h₂⟩,mem_filter.mpr ⟨(mem_filter.mp hf).1,h₁⟩⟩
  have hz : (Z.card:ℝ) ≤ Q.card * width θ := real_card_biUnion _ _ fun g hg ↦ mark_size D hθ (mem_filter.mp (hQ hg)).1
  let u := (1+1/θ)*(C*Real.sqrt (Fintype.card V))
  have nonneg : 0 ≤ 1+1/θ := by positivity
  have cap z (_ : z ∈ Z) : ((through z).card:ℝ) ≤ u :=
    (mark_load D hθ z).trans (mul_le_mul_of_nonneg_left (atName_upper D hC.le reg z) nonneg)
  refine ⟨⟨Q,hQ,sep⟩,?_⟩
  calc (D.heavy.card:ℝ) ≤ Z.card * u := ((Nat.cast_le (α := ℝ)).mpr (card_le_card sub)).trans (real_card_biUnion Z through cap)
       _ ≤ Q.card * width θ * u := mul_le_mul_of_nonneg_right hz (by dsimp [u]; positivity)
       _ = _ := by change _ = Q.card * cost C θ * _; dsimp only [u,cost]; ring

end
end D713.Pack.Heavy
