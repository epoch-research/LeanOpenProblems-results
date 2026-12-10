import Submission.FoldGeometry
import Submission.FoldedPolys

/-! Test transport along folded pairs in the real plane. This links the
homogeneous geometry, four radical charts and nonzero bivariate eliminant. -/

namespace Erdos104.FoldedTests
noncomputable section
open MvPolynomial FoldGeometry Radical
open FoldedPolys (Plane sqD output H constPt test elim Slot)

section Field
variable {L : Type*} [Field L]

theorem turn_eq (a b : V L) (i) : FoldedPolys.turn (b-a) i = turn a b i := by
  rcases (show i=0 ∨ i=1 by fin_cases i <;> decide) with rfl|rfl <;>
    simp [FoldedPolys.turn,turn]

theorem output_eq (a g b : V L) (r t : L) :
    output a g b r t = fun i => numerator a g b r t i / den a g b := by
  funext i
  unfold output numerator den H
  rw [turn_eq, turn_eq]
  change ((_)*D a b*D g b + turn a b i*D g b*r + turn g b i*D a b*t)/(2*D a b*D g b) = _
  ring

end Field

theorem elim_nonzero {a g : V ℝ} (hag : a ≠ g) {p : P} (hp : p ≠ 0) : elim a g p ≠ 0 := by
  apply FoldedPolys.elim_ne_zero_of_dominant a g _ hp
  intro b r t hb hr ht
  rw [output_eq]
  apply branch_independent (ne_of_gt (D_pos hag)) hb
  · rw [sq]; exact hr
  · rw [sq]; exact ht

theorem H_pos {a g b : V ℝ} (ha : a ≠ b) (hg : g ≠ b) : 0 < H a g b := by
  exact mul_pos (mul_pos (by norm_num) (D_pos ha)) (D_pos hg)

/-- Every actual folded edge lies on one of four real square-root charts, uniformly
in the tested outgoing polynomial. Tangencies may use either sign. -/
theorem exists_output {a g b c : V ℝ} (Hc : Fold a g b c) (ha : a ≠ b) (hg : g ≠ b) :
    ∃ s t : Bool, let r := signedRoot s (rad a b); let v := signedRoot t (rad g b)
                  r*r = rad a b ∧ v*v = rad g b ∧ c = output a g b r v := by
  obtain ⟨hu,hv,s,t,h⟩ := Hc.real_branches
  have hsq (s : Bool) (u : ℝ) (h : 0 ≤ u) : signedRoot s u * signedRoot s u = u := by
    cases s <;> simp [signedRoot, ← sq, Real.sq_sqrt h]
  refine ⟨s,t,hsq s _ hu,hsq t _ hv,?_⟩
  rw [output_eq]
  funext i
  exact (eq_div_iff (H_pos ha hg).ne').mpr ((mul_comm ..).trans (h i))

/-- Send the zero of a test on the second site back to the first site. -/
theorem transfer_zero {a g b c : V ℝ} (Hc : Fold a g b c) (ha : a ≠ b) (hg : g ≠ b)
    (p : P) (h : eval c p = 0) : eval b (elim a g p) = 0 := by
  obtain ⟨s,t,hr,ht,ec⟩ := exists_output Hc ha hg
  have hn : H a g b ≠ 0 := (H_pos ha hg).ne'
  exact FoldedPolys.elim_zero (.id ℝ) a g b _ _ hr ht hn p (ec ▸ h)

/-- Uniform fiber cap, stronger than just the finite `ncard` inequality. -/
theorem fiber_encard {a g b : V ℝ} (ha : a ≠ b) (hg : g ≠ b) :
    {c | Fold a g b c}.encard ≤ 4 := by
  let f (z : Bool × Bool) := output a g b (signedRoot z.1 (rad a b)) (signedRoot z.2 (rad g b))
  have hs : {c | Fold a g b c} ⊆ Set.range f := by
    intro c hc
    obtain ⟨s,t,_,_,e⟩ := exists_output hc ha hg
    exact ⟨(s,t),e.symm⟩
  apply (Set.encard_le_encard hs).trans
  simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card] using
    Set.encard_image_le f (Set.univ : Set (Bool×Bool))

open SignType

theorem sign_rules {a g b c : V ℝ} (Hc : Fold a g b c) (ha : a ≠ b) (hg : g ≠ b) :
    ∃ z : SignType × SignType, ∀ p : P, sign (eval c p) =
      decode z.1 z.2 (fun k => sign (eval b (test a g p k))) := by
  obtain ⟨s,t,hr,ht,ec⟩ := exists_output Hc ha hg
  refine ⟨(sign (signedRoot s (rad a b)), sign (signedRoot t (rad g b))),fun p => ?_⟩
  rw [ec]; exact FoldedPolys.output_sign _ _ _ _ _ hr ht (H_pos ha hg) p

/-- Test a single coordinate-plane point against a bank of partition polynomials. -/
def signs {I : Type*} (p : I → P) (b : V ℝ) : I → SignType := fun i => sign (eval b (p i))

/-- A combined bank on the input: ordinary local tests, and 9 pullback tests for
 each outgoing test. Two *global* root signs for the edge suffice for the whole bank. -/
def combined {U V : Type*} (a g : Plane ℝ) (p : U → P) (q : V → P) : U ⊕ (V × Slot) → P :=
  Sum.elim p (fun j => test a g (q j.1) j.2)

theorem combined_degree {U V : Type*} [Fintype U] [Fintype V] (a g : Plane ℝ)
    (p : U → P) (q : V → P) :
    ∑ j, (combined a g p q j).totalDegree ≤ 1692 * ((∑ u, (p u).totalDegree) + ∑ v, (q v).totalDegree) := by
  rw [Fintype.sum_sum_type]
  have h := FoldedPolys.tests_total_degree a g q
  simp only [combined,Sum.elim_inl,Sum.elim_inr]
  omega

/-- Number of distinct paired sign patterns is controlled by an input-only planar
sign count. The output side can be arbitrary--no continuity across cells or
nonzero discriminants are assumed. This version uses any finite set of
representatives of distinct paired sign patterns. -/
theorem card_paired {I U W : Type*} [Fintype I] (a g : V ℝ) (b c : I → V ℝ)
    (hh : ∀ i, Fold a g (b i) (c i)) (ha : ∀ i, a ≠ b i) (hg : ∀ i, g ≠ b i)
    (p : U → P) (q : W → P)
    (hi : Function.Injective (fun i => (signs p (b i), signs q (c i)))) :
    Fintype.card I ≤ 9 * (Set.range (fun i => signs (combined a g p q) (b i))).ncard := by
  classical
  let B (i : I) := signs (combined a g p q) (b i)
  choose z hz using fun i => sign_rules (hh i) (ha i) (hg i)
  let f (i : I) : (SignType × SignType) × Set.range B := (z i, Set.rangeFactorization B i)
  have hf : Function.Injective f := by
    intro i j e
    have hzz : z i = z j := congrArg Prod.fst e
    have hs : B i = B j := congrArg (fun v => (v.2 : (U ⊕ W × Slot) → SignType)) e
    apply hi
    apply Prod.ext
    · funext u
      exact congrFun hs (Sum.inl u)
    · funext w
      change sign (eval (c i) (q w)) = sign (eval (c j) (q w))
      rw [hz,hz j,hzz]
      congr 1
      funext k
      exact congrFun hs (Sum.inr (w,k))
  have hf' := Nat.card_le_card_of_injective f hf
  have zz : Nat.card (SignType×SignType) = 9 := by rw [Nat.card_eq_fintype_card]; decide
  rw [Nat.card_prod, zz, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hf'
  exact hf'

end
end Erdos104.FoldedTests
