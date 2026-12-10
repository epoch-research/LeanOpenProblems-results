import Submission.HierarchySplit
import Submission.HierarchyGrowth
import Submission.HierarchyCleanup
import Submission.HierarchyBudgets

/-! # The dense hierarchy under explicit numerical bounds

We organize the usual two-level averaging argument contrapositively. In the
absence of a good parent, all the child families are light. The split and
cleanup estimates then give an upper bound for the original graph's energy.
-/
namespace EG.Hierarchy
noncomputable section
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- A pre-cleanup large robust region at scale `j`. -/
structure Region (E : Edges V) (S : Finset V) (L : ℝ) (j : ℕ) (C : Finset V) : Prop where
  sub : C ⊆ S
  large : cutoff S.card L ≤ sz C
  cut : Cut E C (kappa L) (scale L j)
  boundary : Boundary E S C (zBudget S.card L j) (qBudget S.card L j)

/-- Remove `B` and partition at scale `j`. This costs at most the same
`loss` per vertex of the parent regardless of the parent or the scale. -/
private theorem retained (E : Edges V) (S P B : Finset V) {L : ℝ} {j J : ℕ}
    (ha : 0 < cutoff S.card L) (hj : j ≤ J) (hp : P ⊆ S) (hB : sz B ≤ beta L * sz P)
    (hb : Boundary E S (P \ B) (zBudget S.card L j - kappa L * sz (P \ B))
      (qBudget S.card L j - scale L j * sz (P \ B))) :
    ∃ A : Finset (Finset V), (∀ K ∈ A, K ⊆ P \ B ∧ Region E S L j K) ∧
      (A : Set (Finset V)).PairwiseDisjoint id ∧ (∑ K ∈ A, sz K) ≤ sz P ∧
      inc E P P ≤ (∑ K ∈ A, inc E K K) + loss S.card L J * sz P := by
  let T := P \ B
  have hTP : T ⊆ P := sdiff_subset
  have hTS := hTP.trans hp
  obtain ⟨A,hA⟩ := partition E S ha (kappa_nn _) (Nat.cast_nonneg _) T hTS hb
  refine ⟨A, ?_, hA.disj, hA.mass.trans (size_mono hTP), ?_⟩
  · intro K hK; obtain ⟨hKT,h₁,h₂,h₃⟩ := hA.leaf K hK
    exact ⟨hKT, hKT.trans hTS, h₁, h₂, h₃⟩
  · have hcov : P ⊆ T ∪ B := by intro x hx; simp only [T,mem_union,mem_sdiff]; tauto
    have h₁ : 2*sz P*sz B ≤ 2*sz S*(beta L*sz P) :=
      mul_le_mul (by linarith only [size_mono hp]) hB (size_nn _) (by have := size_nn S; positivity)
    have h₂ : potential T ≤ sz P * Nat.log 2 S.card :=
      mul_le_mul (size_mono hTP) (Nat.cast_le.mpr (Nat.log_mono_right (card_le_card hTS))) (Nat.cast_nonneg _) (size_nn _)
    have h₃ : (2*sz S*kappa L+2*scale L j) * potential T ≤
        (2*sz S*kappa L+2*scale L J)*(sz P * Nat.log 2 S.card) :=
      mul_le_mul (by have he : (scale L j:ℝ) ≤ scale L J := Nat.cast_le.mpr (scale_mono L hj); linarith only [he])
        h₂ (potential_nn _) (by have := size_nn S; have := kappa_nn L; positivity)
    change _ ≤ _ + (cutoff S.card L + (2*sz S*kappa L+2*scale L J)*Nat.log 2 S.card+2*sz S*beta L)*sz P
    linarith only [hA.energy,energy_remove E hTP hcov,h₁,h₃,mul_le_mul_of_nonneg_left (size_mono hTP) ha.le]

private theorem next_boundary {E : Edges V} {S C B : Finset V} {L : ℝ} {j : ℕ}
    (h : Region E S L j C) (hB : B ⊆ C) (hb : sz B ≤ beta L*sz C) :
    Boundary E S (C \ B) (zBudget S.card L (j+1) - kappa L*sz (C \ B))
      (qBudget S.card L (j+1) - scale L (j+1)*sz (C \ B)) := by
  have hT := size_mono ((sdiff_subset : C \ B ⊆ C).trans h.sub)
  apply (h.boundary.remove h.sub hB hb).mono
  · unfold zBudget; rw [Nat.cast_add_one]
    change ((j:ℝ)+1)*(kappa L+beta L)*sz S + beta L*sz C ≤ _*_*sz S - _
    linarith only [mul_le_mul_of_nonneg_left (size_mono h.sub) (beta_nn L),mul_le_mul_of_nonneg_left hT (kappa_nn L)]
  · have hs : (scale L j:ℝ) ≤ scale L (j+1) := Nat.cast_le.mpr (scale_mono L (Nat.le_succ _))
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ (j:ℝ)+1 by positivity)) (size_nn S)
    unfold qBudget; rw [Nat.cast_add_one]; change ((j:ℝ)+1)*_*sz S ≤ _*_*sz S - _
    linarith only [h₁,mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (scale L (j+1)))]

private theorem light_if_no_cluster (E : Edges V) (S : Finset V) {L : ℝ} {J : ℕ}
    (b : Bounds S.card L J) (ha : 0 < cutoff S.card L) (hno : ¬ Nonempty (Cluster E S L))
    (j : ℕ) (hj : j < J) (C : Finset V) (h : Region E S L j C) : ∃ A : Finset (Finset V),
      (∀ K ∈ A, Region E S L (j+1) K) ∧ (∑ K ∈ A, sz K) ≤ eta*sz C ∧
      inc E C C ≤ (∑ K ∈ A, inc E K K) + loss S.card L J * sz C := by
  have ⟨hr,hD,ht⟩ := degree_bounds b j
  obtain ⟨B,Y,f,c⟩ := cleanup E S C h.boundary ((zBudget_le b hj.le).trans h.large)
    (beta_le_one (by linarith only [b.log_ge])) hr hD b.saturation (qBudget_le b hj.le h.large) ht
  obtain ⟨A,hA,hd,_,he⟩ := retained E S C B ha hj h.sub c.removed_size (next_boundary h c.removed_sub c.removed_size)
  refine ⟨A,fun K hK => (hA K hK).2,?_,he⟩
  by_contra! hm
  have hsub : A.biUnion id ⊆ C \ B := biUnion_subset.mpr fun K hK => (hA K hK).1
  have hkid (K : Finset V) (hK : K ∈ A) : Cut E K (kappa L) ((scale L j:ℝ)^20) := by
    simpa only [scale,Nat.cast_pow] using (hA K hK).2.cut
  apply hno; constructor
  exact { C := C, Y := Y, kids := A, list := f, s := scale L j, parent_sub := h.sub, parent_large := h.large,
          scale_lo := scale_lo j, scale_hi := by
            rw [← Nat.cast_pow]; exact (Nat.cast_le.mpr (scale_mono L hj) : (scale L (j+1):ℝ) ≤ scale L J).trans b.top,
          parent_cut := h.cut, listed_sub := c.listed_sub, listed_size := c.listed_size,
          neighbors := c.neighbors, list_card := c.card, congestion := c.cap, disj := hd,
          child_sub := fun K hK => (hA K hK).1.trans sdiff_subset,
          child_large := fun K hK => (hA K hK).2.large, child_cut := hkid, mass := hm.le,
          inside_deg := fun x hx => c.inside x (hsub hx),
          outside_deg := fun y hy => (card_le_card (nb_mono E hsub y)).trans (c.outside y hy) }

/-- **Dense hierarchy theorem, arithmetic interface.** No assumptions about
lists, partitions, graphs on subtypes, or compatibility of different scales.
The public `exists_cluster` additionally synthesizes `Bounds` at large orders. -/
theorem exists_cluster_of_bounds (E : Edges V) (S : Finset V) {L : ℝ} {J : ℕ} (hon : On E S)
    (b : Bounds S.card L J) (hdense : (S.card:ℝ)^2/L^6 < (E.card:ℝ)) : Nonempty (Cluster E S L) := by
  change (sz S)^2/L^6 < sz E at hdense
  have hpos : 0 < sz S := by
    by_contra! hz; have hzero := le_antisymm hz (size_nn S)
    have hx := (card_le_inc hon).trans (inc_le_prod E S S); rw [hzero] at hdense hx; simp at hdense hx; exact hdense.not_ge hx
  have hL : 0 < L := by linarith only [b.log_ge]
  have ha : 0 < cutoff S.card L := div_pos hpos (pow_pos hL _)
  by_contra hno
  have root : Boundary E S S 0 0 := ⟨∅, empty_subset _, by simp, by simp⟩
  have root' : Boundary E S (S \ ∅) (zBudget S.card L 0 - kappa L*sz (S \ ∅))
      (qBudget S.card L 0 - scale L 0*sz (S \ ∅)) := by
    simp only [sdiff_empty]; apply root.mono
    · simp only [zBudget, Nat.cast_zero, zero_add, one_mul]; change 0 ≤ (kappa L+beta L)*sz S-kappa L*sz S; linarith only [mul_nonneg (beta_nn L) hpos.le]
    · simp [qBudget, sz, ElementaryBucketSampling.sz]
  obtain ⟨A,hA,_,hm,he⟩ := retained E S S ∅ ha (Nat.zero_le J) Subset.rfl
    (by simpa only [size_empty] using mul_nonneg (beta_nn L) hpos.le) root'
  have terminal (K : Finset V) (h : Region E S L J K) : inc E K K ≤ sz S*sz K :=
    (inc_le_prod E K K).trans (mul_le_mul_of_nonneg_right (size_mono h.sub) (size_nn _))
  have hk (K : Finset V) (hK : K ∈ A) : inc E K K ≤ ((J:ℝ)*loss S.card L J + sz S*eta^J)*sz K :=
    decay_of_light_children hpos.le (loss_nn ..) eta_pos.le eta_le_one (Region E S L) sz (fun K => inc E K K)
      size_nn terminal (light_if_no_cluster E S b ha hno) (Nat.zero_add J) (hA K hK).2
  have hsum := sum_le_sum hk
  rw [← mul_sum] at hsum
  have hp := mul_le_mul_of_nonneg_left hm (show 0 ≤ (J:ℝ)*loss S.card L J + sz S*eta^J by
    have := loss_nn S.card L J; have := eta_pos; positivity)
  have hden : ((J:ℝ)+1)*loss S.card L J + sz S*eta^J ≤ sz S / L^6 := b.density
  have hup : sz E ≤ (sz S / L^6)*sz S := by
    linarith only [card_le_inc hon,he,hsum,hp,mul_le_mul_of_nonneg_right hden hpos.le]
  exact (not_lt_of_ge (hup.trans_eq (by ring))) hdense

end
end EG.Hierarchy
