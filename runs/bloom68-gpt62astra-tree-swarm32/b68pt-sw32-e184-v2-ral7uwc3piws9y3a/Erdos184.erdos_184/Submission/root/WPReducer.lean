import Submission.WeightedInd
import Submission.WeightedPatch
import Submission.WPCycle

/-! ## Reduction to dense minimum degree and bipartite inputs -/

namespace EG184
open SimpleGraph EGReduction Erdos184.Cut Erdos184.Weighting
open scoped Classical
universe u
variable {V : Type u} [Fintype V]

/-- A localized rotating region in which each marked vertex is nonisolated. -/
structure RotationRegion (G : SimpleGraph V) where
  marks : Finset V
  span : Finset V
  marked : marks.Nonempty
  sub : marks ⊆ span
  small : span.card ≤ 8 * marks.card
  all_neighbors : ∀ v ∈ marks, G.neighborFinset v ⊆ span
  pos : ∀ v ∈ marks, 0 < G.degree v

/-- A form of the endpoint lemma convenient for amortized induction. -/
def WPStep (G : SimpleGraph V) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ z ∈ p.support.toFinset, w (G.degree z)) ∨
  (∃ R : RotationRegion G, ∑ z ∈ R.marks, w (G.degree z) ≤ 2)

lemma wpStep_of_region (G : SimpleGraph V) (R : RotationRegion G)
    (h : R.marks.card ≤ 2 ∨ ∃ (v : V) (p:G.Walk v v), p.IsCycle ∧ ∀ z ∈ R.marks, z ∈ p.support) : WPStep G := by
  classical
  change _ ∨ _
  by_cases hheavy : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ 1 ≤ ∑ z ∈ p.support.toFinset, w (G.degree z)
  · exact Or.inl hheavy
  refine Or.inr ⟨R, ?_⟩
  rcases h with h | ⟨v,p,hp,hRP⟩
  · have h1 z : w (G.degree z) ≤ 1 := by simpa [w] using w_antitone (Nat.zero_le (G.degree z))
    calc
      _ ≤ ∑ _z ∈ R.marks, (1:ℝ) := Finset.sum_le_sum fun z _ ↦ h1 z
      _ = R.marks.card := by simp
      _ ≤ 2 := by exact_mod_cast h
  · have hlight : (∑ z ∈ p.support.toFinset, w (G.degree z)) < 1 := lt_of_not_ge fun h ↦ hheavy ⟨v,p,hp,h⟩
    have hs : R.marks ⊆ p.support.toFinset := fun z hz ↦ List.mem_toFinset.mpr (hRP z hz)
    have := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun z ↦ w (G.degree z)) hs
      (fun z _ _ ↦ (w_pos _).le)
    linarith

/-- The finitary bipartite case, with isolated vertices in the presentation allowed. -/
def WPCutBound (cost : SimpleGraph V → ℕ) (B : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (P : Finset V) (s : Set V), G.support ⊆ (P : Set V) →
    (∀ {v u}, G.Adj v u → (v ∈ s ↔ u ∉ s)) → cost G ≤ B * P.card

/-- The dense-minimum-degree case on a given finite vertex support. -/
def WPDenseBound (cost : SimpleGraph V → ℕ) (D : ℕ) : Prop :=
  ∀ (G : SimpleGraph V) (P : Finset V), G.support ⊆ (P : Set V) →
    (∀ v ∈ P, (P.card : ℝ)^q ≤ G.degree v) → cost G ≤ D * P.card

private lemma cut_cost_le {K P : Finset V} {B : ℕ} {cost : SimpleGraph V → ℕ}
    (hB : WPCutBound cost B) (hKP : K ⊆ P) (G : SimpleGraph V) : cost (cross G K P) ≤ B * P.card := by
  classical
  refine hB _ P ↑K ?_ ?_
  · intro x hx; exact active_cross_subset G hKP (Set.mem_toFinset.mpr hx)
  · intro v u hadj; rcases (cross_adj.mp hadj).2 with h | h
    · exact iff_of_true h.1 (Finset.mem_sdiff.mp h.2).2
    · exact iff_of_false (Finset.mem_sdiff.mp h.1).2 (fun hn ↦ hn h.2)

private lemma inside_cost_le {K : Finset V} {D : ℕ} {cost : SimpleGraph V → ℕ}
    (hD : WPDenseBound cost D) (G : SimpleGraph V)
    (hmin : ∀ v ∈ K, (K.card : ℝ)^q ≤ (inside G K).degree v) : cost (inside G K) ≤ D * K.card := by
  refine hD _ K ?_ hmin
  intro x hx; exact active_inside_subset G K (Set.mem_toFinset.mpr hx)

private lemma inside_singleton (G : SimpleGraph V) (v : V) : inside G {v} = ⊥ := by
  ext x y; simp [inside_adj]; rintro h rfl rfl; exact h.ne rfl

private lemma patch_pay {G : SimpleGraph V} {cost : SimpleGraph V → ℕ}
    (hsup : ∀ {G H : SimpleGraph V}, Disjoint G H → cost (G ⊔ H) ≤ cost G + cost H)
    {K P S : Finset V} (hS : S.Nonempty) (hSK : S ⊆ K)
    (hn : ∀ v ∈ S, G.neighborFinset v ⊆ P) (hpos : ∀v∈S,0<G.degree v)
    (C : ℝ) (hpay : (cost (inside G K) : ℝ) + cost (cross G K P) ≤ S.card*C) :
    ∃ H < G, ∃ S' : Finset V, (∀ v ∈ S', H.degree v = 0 ∧ 0 < G.degree v) ∧
      (cost G : ℝ) ≤ cost H + S'.card*C := by
  classical
  let H := peeled G K P
  have hdeg (v) (hv : v ∈ S) : H.degree v = 0 := by
    by_contra! hc
    have hm := (H.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hc)
    have hms := active_peeled_subset hSK hn (mem_active.mpr hm)
    exact (Finset.mem_sdiff.mp hms).2 hv
  have hlt : H < G := by
    obtain ⟨v,hv⟩ := hS
    refine lt_of_le_of_ne (peeled_le ..) ?_
    intro heq
    have hle := SimpleGraph.degree_le_of_le (v:=v) heq.ge
    have hz := hdeg v hv; have hp := hpos v hv
    omega
  refine ⟨H,hlt,S,fun v hv ↦ ⟨hdeg v hv, hpos v hv⟩,?_⟩
  have hcost := cost_peel (fun J ↦ (cost J : ℝ))
    (fun A B hd ↦ by exact_mod_cast hsup hd) G K P
  change _ ≤ (cost (inside G K) : ℝ) + cost (cross G K P) + cost H at hcost
  linarith

/-- The constants in the reduction are uniform over vertex types and sizes. -/
theorem weighted_reduction (B D : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {V : Type u} [Fintype V] (cost : SimpleGraph V → ℕ),
    cost ⊥ = 0 →
    (∀ {G H : SimpleGraph V}, Disjoint G H → cost (G ⊔ H) ≤ cost G + cost H) →
    (∀ {G : SimpleGraph V} {v : V} (p : G.Walk v v), p.IsCycle → cost p.toSubgraph.spanningCoe ≤ 1) →
    WPCutBound cost B → WPDenseBound cost D →
    (∀ G : SimpleGraph V, G ≠ ⊥ → WPStep G) →
    ∀ G : SimpleGraph V, (cost G : ℝ) ≤ C * Fintype.card V := by
  classical
  obtain ⟨N,hN⟩ := exists_cutoff.{u}
  let A : ℝ := max ((8:ℝ) * N * B) (32*(B+D:ℕ))
  have hA : 0 ≤ A := le_trans (by positivity) (le_max_left ..)
  refine ⟨A+M, add_nonneg hA M_nonneg, ?_⟩
  intro V _ cost h0 hsup hcyc hB hD hstep G
  apply weighted_delete_induction w A M (fun n ↦ (w_pos n).le) hA Phi_le_M cost h0 _ G
  intro G' hne
  rcases hstep G' hne with ⟨v,p,hp,hw⟩|⟨R,hrW⟩
  · obtain ⟨H,hlt,hheavy⟩ := heavy_delete cost hsup (fun p hp ↦ hcyc p hp) p hp hw
    exact ⟨H,hlt,Or.inl hheavy⟩
  by_cases hsmall : R.marks.card < N
  · obtain ⟨v,hv⟩ := R.marked
    let S : Finset V := {v}
    have hSR : S ⊆ R.marks := Finset.singleton_subset_iff.mpr hv
    have hp1 := cut_cost_le hB (hSR.trans R.sub) G'
    have hpay : (cost (inside G' S) : ℝ) + cost (cross G' S R.span) ≤ S.card*A := by
      have he : inside G' S = ⊥ := inside_singleton G' v
      rw [he,h0]; simp only [Nat.cast_zero, zero_add, S, Finset.card_singleton, Nat.cast_one, one_mul]
      apply le_trans _ (le_max_left ..)
      have hP : R.span.card ≤ 8*N := by have := R.small; omega
      have hcost : cost (cross G' S R.span) ≤ B*(8*N) := hp1.trans (Nat.mul_le_mul_left B hP)
      norm_cast; simpa only [S, Nat.mul_comm B] using hcost
    obtain ⟨H,hlt,hpay⟩ := patch_pay hsup (G:=G') (S:=S) (K:=S) (P:=R.span) (Finset.singleton_nonempty v)
      Finset.Subset.rfl (fun v hv ↦ R.all_neighbors v (hSR hv)) (fun v hv ↦ R.pos v (hSR hv)) A hpay
    exact ⟨H,hlt,Or.inr hpay⟩
  · obtain ⟨S,hSR,hsz,hdeg⟩ := hN R.marks (fun v ↦ G'.degree v) (Nat.le_of_not_gt hsmall) hrW
    obtain ⟨K,hKP,T,hTK,hT,hTR,hsize,hmin⟩ := weighted_core R.marked R.sub R.small R.all_neighbors hSR hsz hdeg
    have hi := inside_cost_le hD G' hmin
    have hc := cut_cost_le hB hKP G'
    have hKi : K.card ≤ R.span.card := Finset.card_le_card hKP
    have hpayN : cost (inside G' K) + cost (cross G' K R.span) ≤ T.card*(32*(B+D)) := calc
      _ ≤ D*R.span.card + B*R.span.card := add_le_add (hi.trans (Nat.mul_le_mul_left D hKi)) hc
      _ = (B+D)*R.span.card := by ring
      _ ≤ (B+D)*(32*T.card) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ring
    have hpay : (cost (inside G' K) : ℝ) + cost (cross G' K R.span) ≤ T.card*A := by
      apply le_trans (by exact_mod_cast hpayN : _ ≤ (T.card:ℝ)* (32*(B+D:ℕ)))
      exact mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _)
    obtain ⟨H,hlt,hpay⟩ := patch_pay hsup hT hTK (fun v hv ↦ R.all_neighbors v (hTR hv))
      (fun v hv ↦ R.pos v (hTR hv)) A hpay
    exact ⟨H,hlt,Or.inr hpay⟩

end EG184
