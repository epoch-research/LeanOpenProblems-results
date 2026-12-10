import Submission.KummerRanks

/-! # The étale locus of the coordinate power map

Only coordinates of weight greater than one need to avoid zero. This version works, for
instance, on every light-coordinate hyperplane.
-/

namespace Erdos1083.KummerPieces
noncomputable section
open MvPolynomial Module
open scoped Classical
variable {σ k : Type*} [Fintype σ] [Field k] [IsAlgClosed k] [CharZero k]

/-- Points on the unramified part of the coordinate power map. -/
def offBranch (w : σ → ℕ) (y : σ → k) : Prop := ∀ i, w i ≠ 1 → y i ≠ 0

omit [Fintype σ] in
theorem card_roots_of_offBranch (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k)
    (hy : offBranch w y) (i : σ) : (Polynomial.nthRootsFinset (w i) (y i)).card = w i := by
  by_cases h : w i = 1
  · rw [h]
    have hset : Polynomial.nthRootsFinset 1 (y i) = {y i} := by
      ext z
      simp [Polynomial.mem_nthRootsFinset Nat.zero_lt_one (y i)]
    simp [hset]
  have : NeZero ((w i : ℕ) : k) := ⟨Nat.cast_ne_zero.mpr (hw i).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (w i)
  unfold Polynomial.nthRootsFinset
  rw [← Multiset.toFinset_eq (hζ.nthRoots_nodup (hy i h)), Finset.card_mk,
    hζ.card_nthRoots, if_pos (IsAlgClosed.exists_pow_nat_eq (y i) (hw i))]

theorem eval_piece_iff_offBranch (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k)
    (hy : offBranch w y) (f : MvPolynomial σ k) :
    (∀ z : σ → k, (∀ i, z i ^ w i = y i) → eval z f = 0) ↔
      ∀ e : Index w, eval y (piece w hw e f) = 0 := by
  simpa [Polynomial.mem_nthRootsFinset (hw _) _] using
    vanishes_on_fiber_iff w hw y (fun i => Polynomial.nthRootsFinset (w i) (y i))
      (fun i => (card_roots_of_offBranch _ hw _ hy i).ge)
      (fun i z hz => (Polynomial.mem_nthRootsFinset (hw i) (y i)).mp hz) f

/-- An unramified fiber can be shifted off every coordinate hyperplane by changing only
weight-one coordinates; the residual powers do not use those coordinates. -/
theorem independent_residues_offBranch (w : σ → ℕ) (hw : ∀ i, 0 < w i) (y : σ → k)
    (hy : offBranch w y) (c : Index w → k) (hc : ∀ z : σ → k, powerMap w z = y →
      (∑ e : Index w, eval z (monomial (pad e) (1 : k)) * c e) = 0) : ∀ e, c e = 0 := by
  classical
  let y' (i : σ) := if w i = 1 then (1 : k) else y i
  have hy' (i : σ) : y' i ≠ 0 := by
    by_cases h : w i = 1
    · simp [y', h]
    · simpa only [y', if_neg h] using hy i h
  apply independent_residues w hw y' hy' c
  intro z hz
  let z' (i : σ) := if w i = 1 then y i else z i
  have hz' : powerMap w z' = y := by
    funext i
    by_cases h : w i = 1
    · simp [powerMap, z', h]
    · simpa only [powerMap, z', y', if_neg h] using congrFun hz i
  rw [← hc z' hz']
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ (fun i t => z i ^ t) (by simp),
    Finsupp.prod_fintype _ (fun i t => z' i ^ t) (by simp)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : w i = 1
  · have he := (e i).isLt
    have : (e i).val = 0 := by omega
    simp [this]
  · simp [z', h]

theorem synthesis_injective_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y) (D : ℕ) :
    Function.Injective (synthesis Y w D) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext e
  apply Subtype.ext
  funext y
  apply independent_residues_offBranch w hw y.val (hY y.val y.property) (fun e => (v e).val y) _ e
  intro z hz
  have hz' : z ∈ powerMap w ⁻¹' Y := by change powerMap w z ∈ Y; rw [hz]; exact y.property
  have heq : (⟨powerMap w z, hz'⟩ : Y) = y := Subtype.ext hz
  have H := congrFun hv (⟨z, hz'⟩ : powerMap w ⁻¹' Y)
  simpa [synthesis, heq] using H

/-- Exact identity of ordinary upstairs and weighted downstairs filtered Hilbert
functions on any torus subset; no dimension or irreducibility conditions. -/
theorem finrank_lift_eq_sum_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y) (D : ℕ) :
    finrank k (ordinaryValues (powerMap w ⁻¹' Y) D) =
      ∑ e : Index w, finrank k (weightedValues Y w (spent e) D) := by
  classical
  have (e : Index w) : FiniteDimensional k (weightedValues Y w (spent e) D) :=
    finite_weightedValues _ _ hw _ _
  rw [← range_synthesis_eq Y w hw, ← Module.finrank_pi_fintype k]
  exact (LinearEquiv.ofInjective _ (synthesis_injective_offBranch Y w hw hY D)).finrank_eq.symm

/-- Lower comparison, with the one-time cost of all residual exponents.
This is useful for preserving multiplicities under finite power maps. -/
theorem mul_finrank_weighted_le_lift_offBranch
    (Y : Set (σ → k)) (w : σ → ℕ) (hw : ∀ i, 0 < w i) (hY : ∀ y ∈ Y, offBranch w y)
    (D : ℕ) : (∏ i, w i) * finrank k (weightedValues Y w 0 D) ≤
      finrank k (ordinaryValues (powerMap w ⁻¹' Y) (D + ∑ i, (w i - 1))) := by
  classical
  rw [finrank_lift_eq_sum_offBranch _ _ hw hY]
  calc
    _ = ∑ _ : Index w, finrank k (weightedValues Y w 0 D) := by simp [Index, Fintype.card_pi]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e _
      have : FiniteDimensional k (weightedValues Y w (spent e) (D + ∑ i, (w i - 1))) :=
        finite_weightedValues _ _ hw _ _
      apply Submodule.finrank_mono
      apply Submodule.map_mono
      apply restrictSupport_mono
      intro m hm
      have hs : spent e ≤ ∑ i, (w i - 1) := Finset.sum_le_sum fun i _ =>
        Nat.le_pred_of_lt (e i).isLt
      have hm' : 0 + ∑ i, w i * m i ≤ D := hm
      change spent e + ∑ i, w i * m i ≤ D + ∑ i, (w i - 1)
      omega

end
end Erdos1083.KummerPieces
