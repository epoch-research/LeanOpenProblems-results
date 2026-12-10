import Submission.Proof.Work.RootInterpolate
import Submission.Proof.Work.RootSlice
import Submission.Proof.Work.RootHilbert
import Submission.Proof.Work.RootCanonShape

/-! # Every small-distance physical square satisfies the canonical split-quadric caps

Restrict the pair separators to the affine slice of an arbitrary vector space of
rank `m+1`. Without a further equation this gives a Hilbert bound in dimension `m`.
If the restricted form is nonnull, its degree-at-most-two equation cuts that growth
by one exponent. This needs no semialgebraic decomposition, and incurs no scale or
height assumption on the distance values.
-/

noncomputable section
namespace Erdos1083.RootCap
open Finset RootProfile RootLift RootInterpolate MvPolynomial PolarClaims5

/-- Both slice bounds, including when the physical trace is empty. -/
theorem card_trace_bounds {d m : ℕ} (P : Finset (Point d)) (U : Submodule ℝ (V d))
    (hdim : Module.finrank ℝ U = m+1) :
    (trace P U).card ≤ (budget P + 1)^m ∧
    (¬(∀ x ∈ U, ∀ y ∈ U, B d x y = 0) → (trace P U).card ≤ 2*(budget P + 1)^(m-1)) := by
  classical
  rcases (trace P U).eq_empty_or_nonempty with hempty | hne
  · simp [hempty]
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨p, hdeg, hdiag, hoff⟩ := exists_pair_separators P (trace P U)
    (fun _ hz ↦ (mem_trace.mp hz).1)
  let c := RootSlice.chartOf (grade d) U hdim (v z₀) (mem_trace.mp hz₀).2 (grade_v z₀)
  let u (i : trace P U) : RootSlice.Slice (grade d) U := ⟨v i.val, (mem_trace.mp i.property).2, grade_v _⟩
  let z (i : trace P U) := c.equiv.symm (u i)
  have hF (i : trace P U) : c.F (z i) = v i.val := c.F_equiv_symm _
  let q (i : trace P U) := c.pullback (coords d) (p i)
  have he (i j : trace P U) : eval (z j) (q i) = eval (pairCoords j.val) (p i) := by
    change eval (z j) (c.pullback _ _) = _
    rw [c.eval_pullback, hF, coords_v]
  have hqdeg i : (q i).totalDegree ≤ budget P := (c.totalDegree_pullback_le _ _).trans (hdeg i)
  have hqdiag i : eval (z i) (q i) ≠ 0 := he i i ▸ hdiag i
  have hqoff i j (h : i ≠ j) : eval (z j) (q i) = 0 := (he i j).trans (hoff i j h)
  rw [← Fintype.card_coe]
  refine ⟨RootHilbert.fintype_card_le_pow z q hqdeg hqdiag hqoff, fun hnon ↦ ?_⟩
  apply RootHilbert.fintype_card_le_two_mul_pow z q hqdeg hqdiag hqoff (c.quadPoly (B d))
    (c.quadPoly_ne_zero _ ⟨QuadraticMap.associated_isSymm ℝ (Q d)⟩ hnon) (c.totalDegree_quadPoly_le _)
  intro i
  rw [c.eval_quadPoly, hF, B_v_self]

/-- Uniform canonical carrier bound, with exact unit bound at `l=0`. -/
theorem canonical_cap {d l : ℕ} (P : Finset (Point d)) {J : Submodule ℝ (V d)}
    (hJ : RealCanon (B d) l J) : (trace P J).card ≤ (2*(budget P+1))^l := by
  rcases RootCanonShape.realCanon_shape hJ with ⟨hr, -⟩ | ⟨hl, hr, hn⟩
  · exact (card_trace_bounds P J hr).1.trans (Nat.pow_le_pow_left (by omega) _)
  · have h := (card_trace_bounds (m := l+1) P J hr).2 hn
    simp only [Nat.add_sub_cancel] at h
    rw [mul_pow]
    exact h.trans <| Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hl)

/-- Inputs for the genuine all-dimensional incidence estimate, in its stated API. -/
theorem good {d R : ℕ} (P : Finset (Point d)) (hsize : P.card ^ 2 ≤ R ^ d)
    (hbudget : 2*(budget P+1) ≤ R) : Good (RealCanon (B d)) d 0 R (X P) where
  mem_carrier _ hU := by
    obtain ⟨z, -, rfl⟩ := mem_X.mp hU
    exact RootCanonShape.realCanon_line z
  size := by simpa only [card_X, Nat.sub_zero] using hsize
  cap l _ _ J hJ := (card_insideLines P J).le.trans <| (canonical_cap P hJ).trans <|
    by simpa only [Nat.sub_zero] using Nat.pow_le_pow_left hbudget l

/-- The upper-bound oracle charges exactly all the oriented pairs at the physical root. -/
theorem ordinary_card {d R L : ℕ} (P : Finset (Point d)) (hd : 2 ≤ d) (hR : 1 ≤ R)
    (hL : 1 ≤ L) (hs : P.card ^ 2 ≤ R ^ d) :
    (ordinary (B d) d 0 0 R L (X P) (X P)).card = (RootEnergy.zeroFlags P).card := by
  rw [ordinary_eq_flags_of_no_rich]
  · exact card_lineFlags P
  · exact fun _ hM => not_rich_of_size P hd hR hL hs hM.2

end Erdos1083.RootCap
