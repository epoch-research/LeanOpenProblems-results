import Submission.Proof66.Work66.Local
import Submission.Proof66.Work66.BadCurvature

/-! The genuine digit targets satisfy the common, normalized quadratic-character
hypotheses which feed the curvature calibration, without any out-of-range field assumption. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.Slot
open Finset
open scoped Classical

/-- The scalar root identity furnished by the protected-slot factory. -/
def RootFormula (l : Slot) [Fact l.p.Prime] (T J : ℕ) : Prop :=
  ∀ u<J, ∀ v<J, ∀ sx<l.p, ∀ sy<l.p,
    ((l.roots u v sx sy).card : ℤ) =
      1 + quadraticChar (ZMod l.p) ((↑(T+u):ZMod l.p)*↑(T+v)) *
        quadraticChar (ZMod l.p) ((↑(T+u)+↑(T+v))*(sy:ZMod l.p)-(sx:ZMod l.p)^2)

private theorem abs_chiR_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] (x : K) :
    |((quadraticChar K x : ℤ) : ℝ)|≤1 := by
  rcases quadraticChar_isQuadratic K x with hx|hx|hx <;> rw [hx] <;> norm_num

/-- Extract the label-only sign product; all target dependence lies in one
bounded coefficient `e(sx,sy,H)` per ordinary sum `H=u+v`. -/
theorem separate_roots_of_formula (l : Slot) [Fact l.p.Prime] {T J a b : ℕ}
    (h : l.RootFormula T J) (ha : a≤J) (hb : b≤J) (X : ℕ → ℝ)
    (hX : ∀ u < max a b, (((quadraticChar (ZMod l.p) (↑(T+u):ZMod l.p)):ℤ):ℝ) = X u)
    (sx : ℕ) (hx : sx<l.p) (sy : ℕ) (hy : sy<l.p) :
    ∃ e : ℕ → ℝ, (∀ H<a+b, |e H|≤1) ∧ ∀ u<a, ∀ v<b,
      (((l.roots u v sx sy).card):ℝ) = 1+X u*X v*e (u+v) := by
  let e (H : ℕ) : ℝ := ((quadraticChar (ZMod l.p)
    ((↑(2*T+H):ZMod l.p)*(sy:ZMod l.p)-(sx:ZMod l.p)^2) : ℤ):ℝ)
  refine ⟨e,fun _ _ => abs_chiR_le_one _,?_⟩
  intro u hu v hv
  have hr := h u (lt_of_lt_of_le hu ha) v (lt_of_lt_of_le hv hb) sx hx sy hy
  have hsum : (↑(T+u)+↑(T+v):ZMod l.p)=↑(2*T+(u+v)) := by push_cast; ring
  rw [map_mul,hsum] at hr
  rw [←hX u (hu.trans_le (le_max_left ..)),←hX v (hv.trans_le (le_max_right ..))]
  change _ = 1+_ * _ * (↑(quadraticChar (ZMod l.p) _) : ℝ)
  exact_mod_cast hr

/-- Out of range, an integer digit target cannot have any roots. -/
theorem roots_empty_of_bad_target (l : Slot) (u v sx sy : ℕ) (h : l.p ≤ sx ∨ l.p ≤ sy) :
    l.roots u v sx sy=∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  rintro ⟨x,y⟩ hxy
  obtain ⟨_,_,h1,h2⟩ := l.mem_roots.mp hxy
  have hp := Nat.zero_lt_one.trans l.hp
  have := Nat.mod_lt (x+y) hp
  have := Nat.mod_lt (l.val u x + l.val v y) hp
  omega

/-- Thus the global `≤2` cap needs no target restriction, although the factory
only asserts its character formula at genuine residues. -/
theorem roots_card_le_two_of_formula (l : Slot) [Fact l.p.Prime] {T J : ℕ}
    (h : l.RootFormula T J) {u v : ℕ} (hu : u<J) (hv : v<J) (sx sy : ℕ) :
    (l.roots u v sx sy).card ≤ 2 := by
  by_cases hx : sx<l.p
  · by_cases hy : sy<l.p
    · have hr := h u hu v hv sx hx sy hy
      rcases quadraticChar_isQuadratic (ZMod l.p) ((↑(T+u):ZMod l.p)*↑(T+v)) with h1|h1|h1 <;>
        rcases quadraticChar_isQuadratic (ZMod l.p) ((↑(T+u)+↑(T+v))*(sy:ZMod l.p)-(sx:ZMod l.p)^2) with h2|h2|h2 <;>
          rw [h1,h2] at hr <;> omega
    · simp [roots_empty_of_bad_target l u v sx sy (Or.inr (Nat.le_of_not_gt hy))]
  · simp [roots_empty_of_bad_target l u v sx sy (Or.inl (Nat.le_of_not_gt hx))]

/-- Translate a Boolean Legendre-symbol prescription to the precise real sign
coefficient occurring in the mixed `hhash` assumption. -/
theorem chi_row_of_legendre_prescription {p T J : ℕ} [Fact p.Prime] (X : ℕ → ℝ)
    (hrow : ∀ u<J, X u=1 ∨ X u= -1)
    (hsym : ∀ u<J, legendreSym p ((T+u:ℕ):ℤ) =
      (if decide (X u=1) then (1:ℤ) else -1)) :
    ∀ u<J, (((quadraticChar (ZMod p) (↑(T+u):ZMod p)):ℤ):ℝ) = X u := by
  intro u hu
  have h := hsym u hu
  rw [legendreSym,Int.cast_natCast] at h
  rcases hrow u hu with hx|hx <;> norm_num [hx] at h <;> norm_num [hx,h]

/-- `h` is the factory irregularity field with `Slot.irregularLabels` unfolded.
Only the sub-palette of the two actual label widths is relevant. -/
theorem irregular_tag_card_bound (l : Slot) {a b J n sx sy e : ℕ}
    (ha : 0<a) (hab : a∣b) (hba : b≤2*a) (hA : a≤J) (hB : b≤J)
    (h : ∀ H<a+b, (Finset.filter (fun u => u≤H ∧ H-u<J ∧ ¬l.regular u (H-u) sx sy) (range J)).card ≤ e) :
    (Finset.univ.filter (fun j : Fin b => ¬l.regular (j.val%a) ((n+b-j.val)%b) sx sy)).card ≤ 3*e := by
  have h' := TagCurvature.bad_tags_card_le (n:=n) (e:=e) ha hab hba (fun u v => ¬l.regular u v sx sy) (by
    intro H hH
    refine le_trans (Finset.card_le_card ?_) (h H hH)
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    obtain ⟨hu0,huH,hv,h'⟩ := hu
    exact ⟨hu0.trans_le hA,huH,hv.trans_le hB,h'⟩)
  convert! h' using 1; apply congrArg Finset.card; ext; simp only [mem_filter]

end E66.Slot
