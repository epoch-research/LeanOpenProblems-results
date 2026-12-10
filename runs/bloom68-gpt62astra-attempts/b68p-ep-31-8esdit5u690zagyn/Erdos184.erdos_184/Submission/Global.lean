import Submission.Posa
import Submission.Fits
import Submission.GlobalLocal

/-!
# The global bound from the local deletion statement

We induct lexicographically on the numbers of vertices and edges. In addition
to a linear budget for vertex deletions, the induction carries a bounded
p-series credit at each vertex. A heavy cycle pays for itself out of those
credits without any decrease in the vertex count.
-/

open SimpleGraph Finset

namespace EG184

universe u

namespace Global

/-- Induct over all finite vertex types in the given universe, with arbitrary
vertex-order decreases or proper edge deletions at fixed order. -/
private theorem graph_induction (P : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop)
    (step : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      (∀ {W : Type u} [Fintype W] (H : SimpleGraph W), Fintype.card W < Fintype.card V → P H) →
      (∀ H : SimpleGraph V, H < G → P H) → P G)
    {V : Type u} [Fintype V] (G : SimpleGraph V) : P G := by
  apply step G
  · intro W _ H horder
    exact graph_induction P step H
  · intro H hproper
    exact graph_induction P step H
termination_by (Fintype.card V, G.edgeSet.ncard)
decreasing_by
  · exact Prod.Lex.left _ _ horder
  · exact Prod.Lex.right _ (Set.ncard_lt_ncard (edgeSet_strict_mono hproper))

open Classical in
/-- A deletion paid per vertex fits in the linear part of the budget. -/
private lemma pay_deletion {V : Type u} [Fintype V] {G : SimpleGraph V} {t : Finset V} {B ε : ℝ}
    (ht : Fits (touch G t) (B * t.card))
    (hU : Fits (G.induce (↑(tᶜ) : Set V)) (B * tᶜ.card + potential ε (G.induce (↑(tᶜ) : Set V)))) :
    Fits G (B * Fintype.card V + potential ε G) := by
  classical
  apply fits_mono (fits_glue_vertices ht hU)
  have hsum : (tᶜ.card : ℝ) + t.card = Fintype.card V := by exact_mod_cast card_compl_add_card t
  have hp : potential ε (G.induce (↑(tᶜ) : Set V)) ≤ potential ε G :=
    (potential_induce_le G ε tᶜ).trans (sum_le_univ_sum_of_nonneg fun x => credit_nonneg ε (G.degree x))
  rw [← hsum, mul_add]
  linarith only [hp]

end Global

open Global in
/-- A quantitative local deletion result at any `0 < a < 1/2` implies a
uniform linear bound on the number of cycles and single edges. -/
theorem global_of_local {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hlocal : LocalStatement.{u} a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), Fits G (C * Fintype.card V) := by
  classical
  let ε := a / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨B, hB, hlight⟩ := light_deletion ha ha' hlocal
  let L := ∑' i, weight ε i
  have hL : 0 ≤ L := tsum_nonneg (weight_nonneg ε)
  refine ⟨B + L, by linarith, ?_⟩
  intro V _ G
  apply fits_mono (b := B * Fintype.card V + potential ε G)
  · apply graph_induction (fun {W} _ (J : SimpleGraph W) => Fits J (B * Fintype.card W + potential ε J)) _ G
    intro W _ J smaller fewer
    rcases isEmpty_or_nonempty W with hempty | hne
    · have he : J = ⊥ := Subsingleton.elim _ _
      simpa [he, potential] using (fits_bot (V := W))
    have delete (t : Finset W) (ht : t.Nonempty) (hf : Fits (touch J t) (B * t.card)) :
        Fits J (B * Fintype.card W + potential ε J) := by
      let U := tᶜ
      have hc : Fintype.card U = U.card := Fintype.card_coe _
      have hsm : Fintype.card U < Fintype.card W := hc.trans_lt ((card_compl_lt_iff_nonempty t).mpr ht)
      have hres := @smaller U inferInstance (J.induce (U : Set W)) hsm
      rw [hc] at hres
      exact pay_deletion hf hres
    rcases posa J with ⟨x, hx⟩ | ⟨R, v, p, hR, hNbr, hcycle, hcover⟩
    · apply delete {x} (singleton_nonempty _) (fits_mono (fits_touch_singleton J x) ?_)
      simp only [card_singleton, Nat.cast_one, mul_one]
      exact (show (J.degree x : ℝ) ≤ 1 by exact_mod_cast hx).trans hB
    · by_cases hw : 1 ≤ ∑ x ∈ p.support.toFinset, weight ε (J.degree x)
      · let H := J \ p.toSubgraph.spanningCoe
        have hrelease : potential ε H + 1 ≤ potential ε J :=
          (add_le_add_right hw _).trans (cycle_releases hcycle ε)
        have hproper : H < J := lt_of_le_of_ne sdiff_le (fun he => by rw [he] at hrelease; linarith)
        have hf := fits_sup disjoint_sdiff_self_left (fewer H hproper) (fits_cycle hcycle)
        rw [show H ⊔ p.toSubgraph.spanningCoe = J from sdiff_sup_cancel p.toSubgraph.spanningCoe_le] at hf
        exact fits_mono hf (by linarith)
      · have hRlight : ∑ x ∈ R, weight ε (J.degree x) < 1 :=
          (sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => weight_nonneg ε (J.degree x))).trans_lt
            (lt_of_not_ge hw)
        obtain ⟨t, ht, hf⟩ := hlight J R hR hNbr hRlight
        exact delete t ht hf
  · rw [add_mul]
    exact add_le_add_right (potential_bound hε G) _

end EG184
