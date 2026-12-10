import Submission.EG.LongGraph
import Submission.EG.LongLoad

/-! An edge is live iff it is unspent and its left endpoint is not pinned.
Thus pinning never freezes a spent edge, even if a vertex hits its endpoint
threshold on exactly the batch just added. -/
namespace EG.Long

def sat (X : Finset ℕ) (P : ℕ) (B : Finset Batch) := X.filter fun x => P ≤ batchLoad B x

def keep (J : Edges ℕ) (X Z Q : Finset ℕ) := induced J ((X \ Q) ∪ Z)

def live (E : Edges ℕ) (X Z : Finset ℕ) (P : ℕ) (B : Finset Batch) :=
  keep (E \ batchEdges B) X Z (sat X P B)

variable {X Z Q Q' : Finset ℕ} {E J : Edges ℕ} {B : Finset Batch} {P : ℕ}

lemma keep_sub : keep J X Z Q ⊆ J := Finset.inter_subset_left

lemma keep_mono (he : J ⊆ E) (hq : Q ⊆ Q') : keep J X Z Q' ⊆ keep E X Z Q :=
  Finset.inter_subset_inter he (Finset.sym2_mono (Finset.union_subset_union_left (Finset.sdiff_subset_sdiff_right _ hq)))

lemma keep_between (h : Between J X Z) (hd : Disjoint X Z) : Between (keep J X Z Q) (X \ Q) Z := by
  intro x y he
  obtain ⟨he,hx,hy⟩ := mem_restrict.mp he
  rcases h x y he with ⟨hxX,hyZ⟩ | ⟨hxZ,hyX⟩
  · exact Or.inl ⟨(Finset.mem_union.mp hx).resolve_right (Finset.disjoint_left.mp hd hxX),hyZ⟩
  · exact Or.inr ⟨hxZ,(Finset.mem_union.mp hy).resolve_right (Finset.disjoint_left.mp hd hyX)⟩

lemma frozen_between (h : Between J X Z) : Between (J \ keep J X Z Q) Q Z := by
  intro x y he
  obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
  rcases h x y he with ⟨hxX,hyZ⟩ | ⟨hxZ,hyX⟩
  · refine Or.inl ⟨?_,hyZ⟩; by_contra hx
    exact hn (mem_restrict.mpr ⟨he,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxX,hx⟩),
      Finset.mem_union_right _ hyZ⟩)
  · refine Or.inr ⟨hxZ,?_⟩; by_contra hy
    exact hn (mem_restrict.mpr ⟨he,Finset.mem_union_right _ hxZ,
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyX,hy⟩)⟩)

lemma live_unspent : live E X Z P B ⊆ E \ batchEdges B := keep_sub

lemma live_sub : live E X Z P B ⊆ E := live_unspent.trans Finset.sdiff_subset

lemma live_between (h : Between E X Z) (hd : Disjoint X Z) :
    Between (live E X Z P B) (X \ sat X P B) Z :=
  keep_between (fun x y he => h x y (Finset.sdiff_subset he)) hd

@[simp] lemma batchEdges_insert (b : Batch) (B : Finset Batch) :
    batchEdges (insert b B) = b.edges ∪ batchEdges B := Finset.biUnion_insert

/-- The active graph shrinks both by spending edges and by pinning endpoints. -/
lemma live_insert (b : Batch) : live E X Z P (insert b B) ⊆ live E X Z P B \ b.edges := by
  have hq : sat X P B ⊆ sat X P (insert b B) := by
    intro x hx; obtain ⟨hx,hw⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hx,hw.trans (Finset.sum_le_sum_of_subset (Finset.subset_insert ..))⟩
  have hu : E \ batchEdges (insert b B) ⊆ E \ batchEdges B := by
    rw [batchEdges_insert]; exact Finset.sdiff_subset_sdiff_right _ Finset.subset_union_right
  intro e he; apply Finset.mem_sdiff.mpr; refine ⟨keep_mono hu hq he, ?_⟩
  have hn := (Finset.mem_sdiff.mp (live_unspent he)).2
  rw [batchEdges_insert] at hn; exact fun hb => hn (Finset.mem_union_left _ hb)

/-- Final deterministic partition and charges for a given family of batches. -/
structure Cleanup (E : Edges ℕ) (X Z : Finset ℕ) (B : Finset Batch) (P : ℕ)
    (Q : Finset ℕ) (F A : Edges ℕ) : Prop where
  union_eq : batchEdges B ∪ F ∪ A = E
  dj1 : Disjoint (batchEdges B) F
  dj2 : Disjoint (batchEdges B ∪ F) A
  pins : Q ⊆ X
  frozen : Between F Q Z
  active : Between A (X \ Q) Z
  pin_cost : Q.card * P ≤ 2*batchCalls B + (live E X Z P B).card
  size : A.card ≤ (live E X Z P B).card
  cap : ∀ x ∈ X, (adjIn A x Z).card ≤ P

/-- Pin the remaining high-degree left vertices. Charge the first pins to
endpoint calls and these last pins to live edges, not to the original graph. -/
theorem cleanup (h : Between E X Z) (hd : Disjoint X Z) (hsub : batchEdges B ⊆ E) (P : ℕ) :
    ∃ Q F A, Cleanup E X Z B P Q F A := by
  let T := sat X P B
  let V := live E X Z P B
  let H := X.filter fun x => P < (adjIn V x Z).card
  let Q := T ∪ H
  let J := E \ batchEdges B
  let A := keep J X Z Q
  let F := J \ A
  have hJ : Between J X Z := fun x y he => h x y (Finset.sdiff_subset he)
  have hA : A ⊆ J := keep_sub
  have hAV : A ⊆ V := keep_mono Finset.Subset.rfl (Finset.subset_union_left (s₂ := H))
  have hdis : Disjoint (batchEdges B) J := Finset.disjoint_sdiff
  have ha := keep_between (Q := Q) hJ hd
  have hcT : T.card*P ≤ 2*batchCalls B := calc
    _ = ∑ _ ∈ T, P := by simp
    _ ≤ ∑ x ∈ T, batchLoad B x := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2
    _ ≤ _ := sum_load_le T B
  have hcH : H.card*P ≤ V.card := calc
    _ = ∑ _ ∈ H, P := by simp
    _ ≤ ∑ x ∈ H, (adjIn V x Z).card := Finset.sum_le_sum fun _ hx => (Finset.mem_filter.mp hx).2.le
    _ ≤ _ := sum_degree_le_card (hd.mono_left (Finset.filter_subset ..))
  refine ⟨Q,F,A,?_,hdis.mono_right Finset.sdiff_subset,
    Finset.disjoint_union_left.mpr ⟨hdis.mono_right hA, Finset.sdiff_disjoint⟩,
    Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..),frozen_between hJ,ha,
    ?_,Finset.card_le_card hAV, ?_⟩
  · rw [Finset.union_assoc, show F ∪ A = J from Finset.sdiff_union_of_subset hA]
    exact Finset.union_sdiff_of_subset hsub
  · calc
      Q.card*P ≤ (T.card+H.card)*P := Nat.mul_le_mul_right _ (Finset.card_union_le ..)
      _ ≤ _ := by rw [Nat.add_mul]; exact Nat.add_le_add hcT hcH
  · intro x hx
    by_cases hh : x ∈ H
    · have hq : x ∈ Q := Finset.mem_union_right _ hh
      have hz : adjIn A x Z = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr; intro y hy
        rcases ha x y (Finset.mem_filter.mp hy).2 with hp | hp
        · exact (Finset.mem_sdiff.mp hp.1).2 hq
        · exact Finset.disjoint_left.mp hd hx hp.1
      simp [hz]
    · have hle : (adjIn V x Z).card ≤ P := le_of_not_gt (fun he => hh (Finset.mem_filter.mpr ⟨hx,he⟩))
      exact (Finset.card_le_card (adj_mono hAV Finset.Subset.rfl x)).trans hle

end EG.Long
