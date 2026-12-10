import Submission.GlobalGraph

/-! # Turning light Pósa terminals into a vertex deletion -/

open SimpleGraph Finset

namespace EG184.Global

universe u

open Classical in
/-- A light terminal set with small external neighborhood allows the deletion
of a nonempty set at bounded cost per deleted vertex. The constant is uniform
in the graph and also covers the small-neighborhood case. -/
theorem light_deletion {a : ℝ} (ha : 0 < a) (ha' : a < 1/2) (hlocal : LocalStatement.{u} a) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (R : Finset V),
      R.Nonempty → (R.biUnion (fun x => G.neighborFinset x) \ R).card ≤ 2 * R.card →
      (∑ x ∈ R, weight (a/2) (G.degree x)) < 1 →
      ∃ t : Finset V, t.Nonempty ∧ Fits (touch G t) (B * t.card) := by
  classical
  obtain ⟨K, hK, hloc⟩ := hlocal
  obtain ⟨N, hN⟩ := exists_cutoff ha ha'
  let B : ℝ := K + N + 1
  have hNB : (N : ℝ) ≤ B := by dsimp [B]; linarith
  have hKB : K ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) N]
  refine ⟨B, by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
  intro V _ G R hR hext hlight
  let Y := R.biUnion fun x => G.neighborFinset x
  let X := R ∪ Y
  have hXR : X.card ≤ 3 * R.card := calc
    X.card = (R ∪ Y \ R).card := by rw [union_sdiff_self_eq_union]
    _ ≤ R.card + (Y \ R).card := card_union_le _ _
    _ ≤ _ := by change (Y \ R).card ≤ 2 * R.card at hext; omega
  have hnbr (x : V) (hx : x ∈ R) : G.neighborSet x ⊆ (X : Set V) := fun y hy =>
    mem_union_right _ (mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hy⟩)
  obtain ⟨S, hSR, hhalf, hpow⟩ := light_half R (fun v => G.degree v) (a/2) hR hlight
  have hS : S.Nonempty := card_pos.mp (by have := hR.card_pos; omega)
  by_cases hlarge : N ≤ X.card
  · -- Restrict to `X`. All neighbors of each selected terminal are still present.
    let s : Finset X := S.subtype (· ∈ X)
    have hsc : s.card = S.card := by
      rw [card_subtype, filter_true_of_mem (fun x hx => mem_union_left Y (hSR hx))]
    have hne : s.Nonempty := card_pos.mp (hsc ▸ hS.card_pos)
    have hdens : (Fintype.card X : ℝ) ≤ 6 * s.card := by
      rw [Fintype.card_coe]; exact_mod_cast (by omega : X.card ≤ 6 * s.card)
    obtain ⟨t, hts, hcard, hf⟩ := @hloc X inferInstance (G.induce (X : Set V)) s hne hdens (by
      intro v hv
      have hvS := mem_subtype.mp hv
      have heq := degree_induce_of_neighborSet_subset (G := G) (v := v) (hnbr v.val (hSR hvS))
      rw [Fintype.card_coe X]
      have hd := hN X.card hlarge (G.degree v.val) (by
        have hx : (X.card : ℝ) ≤ 3 * R.card := by exact_mod_cast hXR
        linarith [hpow v.val hvS])
      convert! hd.trans_eq (congrArg (Nat.cast : ℕ → ℝ) heq.symm))
    have ht : t.Nonempty := by
      apply card_pos.mp
      have hs' : 0 < (s.card : ℝ) := by exact_mod_cast hne.card_pos
      exact_mod_cast (show (0 : ℝ) < t.card by linarith)
    refine ⟨_, ht.map, fits_mono (fits_lift_touch t (fun v hv => hnbr v.val (hSR (mem_subtype.mp (hts hv)))) hf) ?_⟩
    rw [card_map]
    exact mul_le_mul_of_nonneg_right hKB (Nat.cast_nonneg _)
  · -- At small order even deleting one terminal as a star is inexpensive.
    obtain ⟨x, hx⟩ := hS
    have hd : G.degree x ≤ X.card := card_le_card fun y hy =>
      hnbr x (hSR hx) ((G.mem_neighborFinset x y).mp hy)
    refine ⟨{x}, singleton_nonempty x, fits_mono (fits_touch_singleton G x) ?_⟩
    simp only [card_singleton, Nat.cast_one, mul_one]
    exact (show (G.degree x : ℝ) ≤ N by exact_mod_cast (by omega : G.degree x ≤ N)).trans hNB

end EG184.Global
