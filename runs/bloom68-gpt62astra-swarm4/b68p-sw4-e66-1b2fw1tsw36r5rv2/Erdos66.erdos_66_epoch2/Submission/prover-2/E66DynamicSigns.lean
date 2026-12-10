import Submission.SignBalance

/-! # A single prefix-compatible sign tape for mixed dyadic stages

All randomness is finite-cube counting. The compactness step keeps the same natural tag
entry even at arbitrarily many future doublings. Stage tests can have different sizes.
-/

set_option autoImplicit false
noncomputable section
namespace E66DynamicSigns
open Finset
open scoped BigOperators

abbrev Tape (κ : Type) := κ → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

private def flip {κ : Type} [DecidableEq κ] (x : κ) : Equiv.Perm (Tape κ) :=
  Function.Involutive.toPerm (fun ω y ↦ if y = x then !(ω y) else ω y) (by
    intro ω; funext y; by_cases h : y = x <;> simp [h])

private theorem sign_flip {κ : Type} [DecidableEq κ] (x y : κ) (ω : Tape κ) :
    sign (flip x ω y) = if y = x then -sign (ω y) else sign (ω y) := by
  change sign (if y = x then !(ω y) else ω y) = _
  by_cases h : y = x
  · subst y; cases e : ω x <;> simp [sign]
  · simp [h]

/-- One sum of sign monomials. `privateBit` says one occurrence in each monomial is private
among *all* occurrences in this piece. The other bits need not even be distinct. -/
structure Piece (κ : Type) where
  Row : Type
  Col : Type
  rows : Finset Row
  cols : Finset Col
  key : Row → Col → κ
  privateBit : ∀ i ∈ rows, ∃ c ∈ cols, ∀ j ∈ rows, ∀ d ∈ cols,
    key j d = key i c → j = i ∧ d = c

namespace Piece
variable {κ : Type} (P : Piece κ)

def score (ω : Tape κ) : ℤ := ∑ i ∈ P.rows, ∏ c ∈ P.cols, sign (ω (P.key i c))

def support : Finset κ := by classical exact P.rows.biUnion fun i ↦ P.cols.image (P.key i)

theorem mem_support {i : P.Row} {c : P.Col} (hi : i ∈ P.rows) (hc : c ∈ P.cols) :
    P.key i c ∈ P.support := by classical exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hc⟩

def extendTape (U : Finset κ) (ω : Tape U) (c : κ) : Bool := by
  classical exact if hc : c ∈ U then ω ⟨c,hc⟩ else false

/-- The estimate on any common finite cube which contains the support. -/
theorem moment [DecidableEq κ] (U : Finset κ) (hU : P.support ⊆ U) (k : ℕ) (hk : 0 < k) :
    (𝔼 ω : Tape U, (P.score (extendTape U ω) : ℝ)^(2*k)) ≤
      (k:ℝ)^(2*k) * (P.rows.card:ℝ)^k := by
  classical
  let q (i : P.rows) (c : P.cols) : U := ⟨P.key i c, hU (P.mem_support i.2 c.2)⟩
  let X (i : P.rows) (ω : Tape U) : ℝ := ∏ c : P.cols, (sign (ω (q i c)) : ℝ)
  have hX (i ω) : |X i ω| ≤ 1 := by
    dsimp only [X]; rw [abs_prod]; apply prod_le_one (fun _ _ ↦ abs_nonneg _)
    intro c _; rcases sign_cases (ω (q i c)) with he|he <;> simp [he]
  have hf (i : P.rows) : ∃ e : Equiv.Perm (Tape U), ∀ ω,
      X i (e ω) = -X i ω ∧ ∀ j, j ≠ i → X j (e ω) = X j ω := by
    obtain ⟨c,hc,hc'⟩ := P.privateBit i i.2
    let a : P.cols := ⟨c,hc⟩
    have hkey {j : P.rows} {d : P.cols} (e : q j d = q i a) : j=i ∧ d=a := by
      obtain ⟨h₁,h₂⟩ := hc' j j.2 d d.2 (congrArg Subtype.val e)
      exact ⟨Subtype.ext h₁,Subtype.ext h₂⟩
    refine ⟨flip (q i a),fun ω ↦ ⟨?_,?_⟩⟩
    · let v (c : P.cols) : ℝ := sign (ω (q i c))
      let v' (c : P.cols) : ℝ := sign ((flip (q i a) ω) (q i c))
      have he : ∏ c ∈ univ.erase a, v' c = ∏ c ∈ univ.erase a, v c := by
        apply prod_congr rfl; intro d hd
        have hne : q i d ≠ q i a := fun e ↦ (ne_of_mem_erase hd) (hkey e).2
        simp [v,v',sign_flip,hne]
      change ∏ c, v' c = - ∏ c, v c
      rw [← mul_prod_erase univ v' (mem_univ a), ← mul_prod_erase univ v (mem_univ a), he]
      simp [v,v',sign_flip]
    · intro j hji; apply prod_congr rfl; intro d _
      have hne : q j d ≠ q i a := fun e ↦ hji (hkey e).1
      simp only [sign_flip,if_neg hne]
  have hsum (ω : Tape U) : (P.score (extendTape U ω) : ℝ) = ∑ i : P.rows, X i ω := by
    rw [score, Int.cast_sum, ← sum_coe_sort P.rows]
    apply Fintype.sum_congr; intro i
    rw [Int.cast_prod, ← prod_coe_sort P.cols]
    apply Fintype.prod_congr; intro c
    simp [q,extendTape,hU (P.mem_support i.2 c.2)]
  simp only [hsum]
  simpa using SignBalance.evenMoment_le_of_flips X hX hf k hk

/-- Closedness uses only finitely many bit evaluations; the ambient tape can be infinite. -/
theorem continuous_score : Continuous P.score := by
  unfold score; apply continuous_finsetSum; intro i _
  apply continuous_finsetProd; intro c _
  exact (continuous_of_discreteTopology (f:=sign)).comp (continuous_apply _)

end Piece

/-- Countably (or arbitrarily) many possibly overlapping finite tests on one immutable tape.
The hypothesis is just a finite-partial-sums moment budget; it does not presume compatibility
of the finite witnesses or independence *between* any tests. -/
theorem exists_tape_of_budget {κ E : Type} (P : E → Piece κ) (k : ℕ) (hk : 0 < k)
    (radius : E → ℝ) (hr : ∀ e, 0 < radius e)
    (budget : ∀ s : Finset E, ∑ e ∈ s, ((k:ℝ)^(2*k) * ((P e).rows.card:ℝ)^k) /
      radius e^(2*k) ≤ 1) :
    ∃ ω : Tape κ, ∀ e, |((P e).score ω : ℝ)| ≤ radius e := by
  classical
  let C (e : E) : Set (Tape κ) := {ω | |((P e).score ω : ℝ)| ≤ radius e}
  have hC e : IsClosed (C e) := by
    apply isClosed_le _ continuous_const
    exact ((continuous_of_discreteTopology (f:=fun z : ℤ ↦ (z:ℝ))).comp (P e).continuous_score).abs
  have hfinite (s : Finset E) : (⋂ e ∈ s, C e).Nonempty := by
    let U := s.biUnion fun e ↦ (P e).support
    let F (e : E) (ω : Tape U) := ((P e).score (Piece.extendTape U ω):ℝ)^(2*k) / radius e^(2*k)
    have hF e (he : e ∈ s) : (𝔼 ω, F e ω) ≤
        ((k:ℝ)^(2*k) * ((P e).rows.card:ℝ)^k) / radius e^(2*k) := by
      dsimp only [F]; rw [← expect_div]; apply div_le_div_of_nonneg_right _ (pow_pos (hr e) _).le
      exact (P e).moment U (fun a ha ↦ mem_biUnion.mpr ⟨e,he,ha⟩) k hk
    have havg : (𝔼 ω : Tape U, ∑ e ∈ s, F e ω) ≤ 1 := by
      rw [expect_sum_comm]; exact (sum_le_sum hF).trans (budget s)
    obtain ⟨ω,_,hω⟩ := exists_le_of_expect_le univ_nonempty havg
    refine ⟨Piece.extendTape U ω, Set.mem_iInter₂.mpr (fun e he ↦ ?_)⟩
    have hnn f : 0 ≤ F f ω := div_nonneg ((even_two_mul k).pow_nonneg _) (pow_pos (hr f) _).le
    have he' := (single_le_sum (fun f _ ↦ hnn f) he).trans hω
    change _ / _ ≤ 1 at he'
    apply le_of_pow_le_pow_left₀ (n:=2*k) (by omega) (hr e).le
    rw [(even_two_mul k).pow_abs]
    exact (div_le_one (pow_pos (hr e) _)).mp he'
  obtain ⟨ω,hω⟩ := CompactSpace.iInter_nonempty hC hfinite
  exact ⟨ω, Set.mem_iInter.mp hω⟩

end E66DynamicSigns
