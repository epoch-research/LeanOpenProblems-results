import Submission.Proof.WeakFinite
import Submission.Proof.SubdivisionBounds
import Submission.Proof.CliqueFinite

/-! Ramsey/removal on the ORIGINAL carrier with a paid same-middle exception.
This adapts the actual R118 counting argument, not its plain-copy endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset Fintype Subdivision
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]

lemma rainbow_subset (s : Finset α) (B : α → β) (C r : ℕ) (hC : 0 < C)
    (hcap : ∀ b, (s.filter fun p => B p = b).card ≤ C)
    (hs : C*r ≤ s.card) :
    ∃ A ⊆ s, A.card = r ∧ Set.InjOn B A := by
  have hc := card_filter_le_of_fiber s B C hcap
  have hr : r ≤ (s.image B).card := by
    apply Nat.le_of_mul_le_mul_right (a := r) (c := C) _ hC
    simpa only [mul_comm] using hs.trans hc
  obtain ⟨J,hJ,hJc⟩ := exists_subset_card_eq hr
  obtain ⟨A,hAs,hAi,hAJ⟩ := exists_subset_injOn_image_eq_of_surjOn (s : Set α) J (by
    intro j hj
    obtain ⟨x,hx,hxj⟩ := mem_image.1 (hJ hj)
    exact ⟨x,hx,hxj⟩)
  refine ⟨A,hAs,?_,hAi⟩
  rw [← card_image_of_injOn hAi, hAJ, hJc]

noncomputable def markedHeavy (G : SimpleGraph α) (P : Finset α) (B : α → β) (T : ℕ) :
    SimpleGraph α where
  Adj x y := x ≠ y ∧ x ∈ P ∧ y ∈ P ∧ B x ≠ B y ∧ T ≤ (common G x y).card
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.1.symm,
    by simpa only [common_comm] using h.2.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable def markedLight (G : SimpleGraph α) (P : Finset α) (B : α → β) (T : ℕ) :
    SimpleGraph α where
  Adj x y := x ≠ y ∧ x ∈ P ∧ y ∈ P ∧ B x ≠ B y ∧
    0 < (common G x y).card ∧ (common G x y).card < T
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.2.1,h.2.1,h.2.2.2.1.symm,
    by simpa only [common_comm] using h.2.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma markedLight_isolates (G : SimpleGraph α) (P : Finset α) (B : α → β) (T : ℕ)
    {x y : α} (hx : x ∉ P) : ¬ (markedLight G P B T).Adj x y := fun h => hx h.2.1

variable {G : SimpleGraph α} {P Q : Finset α} {B : α → β} {C T t : ℕ}

lemma marked_ramsey_cut (hC : 0 < C) (hPQ : G.IsBipartiteWith (P : Set α) Q)
    (hcap : ∀ v ∈ Q, ∀ b, ((G.neighborFinset v).filter fun p => B p = b).card ≤ C)
    (hheavy : (markedHeavy G P B T).CliqueFree t)
    {F : Finset (Sym2 α)} (hfree : ((markedLight G P B T).deleteEdges F).CliqueFree t)
    {v : α} (hv : v ∈ Q) {S : Finset α}
    (hS : S ∈ (G.neighborFinset v).powersetCard (C * ramseyBound t t)) :
    ∃ e ∈ F, e.toFinset ⊆ S := by
  obtain ⟨hSN,hcard⟩ := mem_powersetCard.1 hS
  have hSP : S ⊆ P := hSN.trans (G.isBipartiteWith_neighborFinset_subset' hPQ hv)
  obtain ⟨A,hAS,hAc,hAB⟩ := rainbow_subset S B C (ramseyBound t t) hC
    (fun b => (card_le_card (filter_subset_filter _ hSN)).trans (hcap v hv b)) (by omega)
  by_contra hnone
  rcases finite_ramsey (markedHeavy G P B T) t t A (by omega) with
    ⟨J,hJA,hJ⟩ | ⟨J,hJA,hJ⟩
  · exact hheavy J hJ
  · apply hfree J
    refine ⟨?_,hJ.card_eq⟩
    intro x hx y hy hxy
    have hxA := hJA hx
    have hyA := hJA hy
    have hBxy : B x ≠ B y := fun h => hxy (hAB hxA hyA h)
    have hnotH : ¬ (markedHeavy G P B T).Adj x y := (hJ.isClique hx hy hxy).2
    have hpos : 0 < (common G x y).card := by
      apply card_pos.2
      exact ⟨v, (mem_common G).2 ⟨((G.mem_neighborFinset v x).1 (hSN (hAS hxA))).symm,
        ((G.mem_neighborFinset v y).1 (hSN (hAS hyA))).symm⟩⟩
    have hlt : (common G x y).card < T := by
      by_contra! hge
      exact hnotH ⟨hxy,hSP (hAS hxA),hSP (hAS hyA),hBxy,hge⟩
    apply SimpleGraph.deleteEdges_adj.2
    refine ⟨⟨hxy,hSP (hAS hxA),hSP (hAS hyA),hBxy,hpos,hlt⟩,?_⟩
    intro he
    exact hnone ⟨s(x,y),he,by simpa [Sym2.toFinset_mk_eq] using
      (show {x,y} ⊆ S from insert_subset_iff.2 ⟨hAS hxA,singleton_subset_iff.2 (hAS hyA)⟩)⟩

lemma marked_cut_square (ht : 1 ≤ t) (hC : 0 < C)
    (hPQ : G.IsBipartiteWith (P : Set α) Q)
    (hcap : ∀ v ∈ Q, ∀ b, ((G.neighborFinset v).filter fun p => B p = b).card ≤ C)
    (hheavy : (markedHeavy G P B T).CliqueFree t)
    {F : Finset (Sym2 α)} (hF : F ⊆ (markedLight G P B T).edgeFinset)
    (hfree : ((markedLight G P B T).deleteEdges F).CliqueFree t)
    {v : α} (hv : v ∈ Q) :
    (G.degree v : ℝ)^2 ≤ ((C * ramseyBound t t : ℕ) : ℝ)^2 *
      (2 * (cutAt G F v).card + G.degree v) := by
  have hL : 2 ≤ C * ramseyBound t t := by
    exact (two_le_ramseyBound ht).trans (Nat.le_mul_of_pos_left _ hC)
  simpa only [G.card_neighborFinset_eq_degree] using
    pair_cover_square (G.neighborFinset v) (cutAt G F v) Sym2.toFinset hL
      (fun e he => ⟨(mem_filter.1 he).2, Sym2.card_toFinset_of_not_isDiag e
        ((markedLight G P B T).not_isDiag_of_mem_edgeFinset (hF (mem_filter.1 he).1))⟩)
      (fun S hS => by
        obtain ⟨e,heF,heS⟩ := marked_ramsey_cut hC hPQ hcap hheavy hfree hv hS
        exact ⟨e,mem_filter.2 ⟨heF,heS.trans (mem_powersetCard.1 hS).1⟩,heS⟩)

lemma marked_sum_cutAt_le {F : Finset (Sym2 α)}
    (hF : F ⊆ (markedLight G P B T).edgeFinset) :
    ∑ v ∈ Q, (cutAt G F v).card ≤ (T-1) * F.card := by
  calc
    _ = ∑ e ∈ F, (Q.filter fun v => e.toFinset ⊆ G.neighborFinset v).card := by
      simpa only [cutAt,bipartiteAbove,bipartiteBelow] using
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := Q) (t := F) (fun v e => e.toFinset ⊆ G.neighborFinset v)
    _ ≤ ∑ _e ∈ F, (T-1) := by
      apply sum_le_sum
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : (markedLight G P B T).Adj x y := SimpleGraph.mem_edgeFinset.1 (hF he)
        have hs : (Q.filter fun v => s(x,y).toFinset ⊆ G.neighborFinset v) ⊆ common G x y := by
          intro v hv
          have hh := (mem_filter.1 hv).2
          have hx := hh (by simp [Sym2.toFinset_mk_eq] : x ∈ s(x,y).toFinset)
          have hy := hh (by simp [Sym2.toFinset_mk_eq] : y ∈ s(x,y).toFinset)
          exact (mem_common G).2 ⟨((G.mem_neighborFinset v x).1 hx).symm,
            ((G.mem_neighborFinset v y).1 hy).symm⟩
        exact (card_le_card hs).trans (by have := hxy.2.2.2.2.2; omega)
    _ = _ := by simp [mul_comm]

lemma marked_deletion_degree_bound (ht : 1 ≤ t) (hC : 0 < C)
    (hPQ : G.IsBipartiteWith (P : Set α) Q)
    (hcap : ∀ v ∈ Q, ∀ b, ((G.neighborFinset v).filter fun p => B p = b).card ≤ C)
    (hheavy : (markedHeavy G P B T).CliqueFree t)
    {F : Finset (Sym2 α)} (hF : F ⊆ (markedLight G P B T).edgeFinset)
    (hfree : ((markedLight G P B T).deleteEdges F).CliqueFree t) :
    ∑ v ∈ Q, (G.degree v : ℝ)^2 ≤ ((C * ramseyBound t t : ℕ) : ℝ)^2 *
      (2 * ((T-1 : ℕ) : ℝ) * F.card + G.edgeFinset.card) := by
  have hdeg : (∑ v ∈ Q, (G.degree v : ℝ)) = G.edgeFinset.card := by
    exact_mod_cast G.isBipartiteWith_sum_degrees_eq_card_edges' hPQ
  have hcut : (∑ v ∈ Q, ((cutAt G F v).card : ℝ)) ≤ ((T-1 : ℕ) : ℝ) * F.card := by
    exact_mod_cast marked_sum_cutAt_le hF (Q := Q)
  calc
    _ ≤ ∑ v ∈ Q, ((C * ramseyBound t t : ℕ) : ℝ)^2 *
        (2 * (cutAt G F v).card + G.degree v) :=
      sum_le_sum (fun _ hv => marked_cut_square ht hC hPQ hcap hheavy hF hfree hv)
    _ = ((C * ramseyBound t t : ℕ) : ℝ)^2 *
        (2 * (∑ v ∈ Q, ((cutAt G F v).card : ℝ)) + ∑ v ∈ Q, (G.degree v : ℝ)) := by
      simp only [mul_add,sum_add_distrib,mul_sum]
    _ ≤ _ := by
      rw [hdeg, mul_assoc (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hcut (by norm_num)) le_rfl) (sq_nonneg _)

noncomputable def markedEpsilon (t C T : ℕ) (c : ℝ) : ℝ :=
  c^2 / (4 * ((C * ramseyBound t t : ℕ) : ℝ)^2 * ((T-1 : ℕ) : ℝ))

lemma markedEpsilon_pos (ht : 2 ≤ T) (hC : 0 < C) {c : ℝ} (hc : 0 < c) :
    0 < markedEpsilon t C T c := by
  have hL : (0 : ℝ) < ((C * ramseyBound t t : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hC (ramseyBound_pos t t)
  have hT : (0 : ℝ) < (T-1 : ℕ) := by exact_mod_cast (show 0 < T-1 by omega)
  unfold markedEpsilon
  positivity

/-- The marked light graph is far from clique-free, with all original isolates
retained. The only exception paid is the proved local same-middle cap. -/
theorem marked_light_deleteFar (ht : 1 ≤ t) (hT : 2 ≤ T) (hC : 0 < C)
    (hPQ : G.IsBipartiteWith (P : Set α) Q)
    (hcap : ∀ v ∈ Q, ∀ b, ((G.neighborFinset v).filter fun p => B p = b).card ≤ C)
    (hheavy : (markedHeavy G P B T).CliqueFree t) {c D : ℝ} (hc : 0 < c)
    (hn : 0 < Fintype.card α)
    (hedges : c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card)
    (hdegree : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α))
    (hlarge : D * ((C * ramseyBound t t : ℕ) : ℝ)^2 / c^2 ≤ Real.sqrt (Fintype.card α)) :
    (markedLight G P B T).DeleteFar (fun H => H.CliqueFree t)
      (markedEpsilon t C T c * (Fintype.card α : ℝ)^2) := by
  intro F hF hfree
  have hlower := degree_sq_lower hPQ hc hn hedges
  have hcut := marked_deletion_degree_bound ht hC hPQ hcap hheavy hF hfree
  have herr := degree_error_absorption (n := (Fintype.card α : ℝ)) (by positivity) hc
    (edges_le_degree_cap G hdegree) hlarge
  have hL : (0 : ℝ) < ((C * ramseyBound t t : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hC (ramseyBound_pos t t)
  have hT' : (0 : ℝ) < (T-1 : ℕ) := by exact_mod_cast (show 0 < T-1 by omega)
  unfold markedEpsilon
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * ((C * ramseyBound t t : ℕ) : ℝ)^2 *
    ((T-1 : ℕ) : ℝ))).2
  nlinarith

/-- Actual clique counts, obtained from the locally rebuilt removal theorem.
No unproved removal bound or good-versus-bad count is an input. -/
theorem marked_many_light_cliques (ht : 2 ≤ t) (hT : 2 ≤ T) (hC : 0 < C)
    (hPQ : G.IsBipartiteWith (P : Set α) Q)
    (hcap : ∀ v ∈ Q, ∀ b, ((G.neighborFinset v).filter fun p => B p = b).card ≤ C)
    (hheavy : (markedHeavy G P B T).CliqueFree t) {c D : ℝ} (hc : 0 < c)
    (hn : 0 < Fintype.card α)
    (hedges : c * Fintype.card α * Real.sqrt (Fintype.card α) ≤ G.edgeFinset.card)
    (hdegree : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card α))
    (hlarge : D * ((C * ramseyBound t t : ℕ) : ℝ)^2 / c^2 ≤ Real.sqrt (Fintype.card α)) :
    SimpleGraph.cliqueRemovalBound t (markedEpsilon t C T c / 2) *
      (Fintype.card α : ℝ)^t ≤ ((markedLight G P B T).cliqueFinset t).card := by
  exact SimpleGraph.DeleteFar.le_card_cliqueFinset ht (markedEpsilon_pos hT hC hc)
    (marked_light_deleteFar (by omega) hT hC hPQ hcap hheavy hc hn hedges hdegree hlarge)

end WeakSector
