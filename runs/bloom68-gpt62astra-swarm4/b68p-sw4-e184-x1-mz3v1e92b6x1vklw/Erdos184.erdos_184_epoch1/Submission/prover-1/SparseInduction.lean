import Submission.SparseInterface
import Submission.FitsOps
import Submission.WeightPotential

/-! # From light peeling to a linear decomposition bound -/

open SimpleGraph

universe u

namespace EG

private theorem fits_of_sdiff {V : Type*} [Fintype V] {G P : SimpleGraph V} {b k : ℕ}
    (hle : P ≤ G) (hP : Fits P b) (hH : Fits (G \ P) k) : Fits G (b + k) := by
  simpa only [sup_sdiff_cancel_right hle] using hP.sup hH disjoint_sdiff_self_right

open scoped Classical in
/-- Heavy cycles are paid for by the potential; light peels are paid for by the
vertices they retire. Quantifying over the vertex type inside the induction
lets us discard those vertices even when the peel removes no edges. -/
private theorem fits_with_potential {a : ℝ} {C : ℕ} (h : LightPeel.{u} a C) (n : ℕ) :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fintype.card V + G.edgeFinset.card = n →
      ∃ k : ℕ, Fits G k ∧ (k : ℝ) ≤ (C : ℝ) * Fintype.card V + pot a G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst G hn
    subst n
    rcases isEmpty_or_nonempty V with hV | hV
    · refine ⟨_, Fits.singles G, ?_⟩
      have he : G.edgeFinset = ∅ := edgeFinset_eq_empty.mpr (Subsingleton.elim G ⊥)
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact add_nonneg (by positivity) (pot_nonneg a G)
    by_cases heavy : ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧
        (1 : ℝ) ≤ ∑ x ∈ p.support.toFinset, wt a (G.degree x)
    · obtain ⟨v, p, hc, hw⟩ := heavy
      obtain ⟨hle, _, hdrop⟩ := heavy_delete a p hc hw
      have hlt := Nat.add_lt_add_left (cycle_sdiff_card_lt p hc) (Fintype.card V)
      obtain ⟨k, hk, hbound⟩ := ih _ hlt (G \ p.toSubgraph.spanningCoe) (by
        simp only [edgeFinset_card, Fintype.card_eq_nat_card])
      refine ⟨1 + k, fits_of_sdiff hle (Fits.cycle p hc) hk, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hbound, hdrop]
    · obtain ⟨P, X, hPG, hX, hsat, hP⟩ := h G fun v p hc =>
        lt_of_not_ge fun hw => heavy ⟨v, p, hc, hw⟩
      let H := G \ P
      let Y := Xᶜ
      let J : SimpleGraph Y := H.induce (Y : Set V)
      have hsupport : H.support ⊆ (Y : Set V) := by
        rintro x ⟨y, hxy⟩
        exact Finset.mem_compl.mpr fun hx => hxy.2 (hsat x hx y hxy.1)
      have hcard : X.card + Fintype.card Y = Fintype.card V := by
        rw [Fintype.card_coe]
        exact X.card_add_card_compl
      have hedge : J.edgeFinset.card ≤ G.edgeFinset.card := by
        rw [edgeFinset_card, edgeFinset_card]
        exact Fintype.card_le_of_embedding
          (((Copy.ofLE H G sdiff_le).comp (Copy.induce H (Y : Set V))).mapEdgeSet)
      have hlt : Fintype.card Y + J.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
        have := hX.card_pos
        omega
      obtain ⟨k, hk, hbound⟩ := ih _ hlt (V := ↥Y) J (by
        simp only [edgeFinset_card, Fintype.card_eq_nat_card])
      have hH : Fits H k := by
        have hm : Fits (H.induce (Y : Set V)).spanningCoe k := hk.map (Function.Embedding.subtype _)
        rwa [(H.spanningCoe_induce_eq_self _).mpr hsupport] at hm
      refine ⟨C * X.card + k, fits_of_sdiff hPG hP hH, ?_⟩
      have hpot : pot a J ≤ pot a G := (pot_induce_le a H Y).trans
        (pot_mono_of_incl a (show H ≤ G from sdiff_le))
      have hverts : (X.card : ℝ) + Fintype.card Y = Fintype.card V := by exact_mod_cast hcard
      rw [Nat.cast_add, Nat.cast_mul]
      calc
        _ ≤ C * (X.card : ℝ) + (C * (Fintype.card Y : ℝ) + pot a G) :=
          add_le_add_right (hbound.trans (add_le_add_right hpot _)) _
        _ = _ := by rw [← add_assoc, ← mul_add, hverts]

/-- If every graph without a heavy cycle admits a light peel, then all finite
graphs admit a decomposition of linear cost, with a uniform natural constant. -/
theorem linear_of_lightPeel {a : ℝ} (ha : a < 1) {C : ℕ} (h : LightPeel.{u} a C) :
    ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fits G (K * Fintype.card V) := by
  obtain ⟨D, _, hD⟩ := exists_dpot_bound_of_lt_one a ha
  refine ⟨⌈(C : ℝ) + D⌉₊, ?_⟩
  intro V inst G
  obtain ⟨k, hk, hbound⟩ := fits_with_potential h _ G rfl
  apply hk.mono
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  calc
    (k : ℝ) ≤ (C : ℝ) * Fintype.card V + (Fintype.card V : ℝ) * D :=
      hbound.trans (add_le_add_right (pot_le_card_mul a D hD G) _)
    _ = ((C : ℝ) + D) * Fintype.card V := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

end EG
