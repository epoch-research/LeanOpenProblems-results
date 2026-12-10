import Submission.Radial.Defs

/-! Algebra on the infinitesimal parameter and the leading term of a finite difference. -/
noncomputable section
namespace Radial.Poly

open Polynomial

/-- Viewing a nonnegative hyperreal as a germ gives its square root without any
real-closed-field assumption on an abstract extension. -/
private lemma exists_mul_self (x : ℝ*) (hx : 0 ≤ x) : ∃ y : ℝ*, y * y = x := by
  obtain ⟨f, rfl⟩ := Hyperreal.ofSeq_surjective x
  refine ⟨Hyperreal.ofSeq (fun n => Real.sqrt (f n)), ?_⟩
  change Hyperreal.ofSeq (fun n => Real.sqrt (f n) * Real.sqrt (f n)) = Hyperreal.ofSeq f
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [Hyperreal.ofSeq_le_ofSeq.mp (show Hyperreal.ofSeq (fun _ => 0) ≤ _ from hx)] with n hn
  exact Real.mul_self_sqrt hn

/-- Given a nonzero parameter, choose a *single* nonzero infinitesimal shift scale
through whose image that parameter factors. -/
lemma factor_param (w : I) (hw : (w : ℝ*) ≠ 0) :
    ∃ h u : I, (h : ℝ*) ≠ 0 ∧ (h : ℝ*) * (u : ℝ*) = (w : ℝ*) := by
  obtain ⟨y, hy⟩ := exists_mul_self |(w : ℝ*)| (abs_nonneg _)
  have hyt : Tiny y := by
    intro r hr
    have hl := w.property (r*r) (mul_pos hr hr)
    change |(w : ℝ*)| < ((r*r : ℝ) : ℝ*) at hl
    rw [Hyperreal.coe_mul, ← hy, ← sq, ← sq, ← sq_abs y] at hl
    exact (sq_lt_sq₀ (abs_nonneg _) (Hyperreal.coe_nonneg.mpr hr.le)).mp hl
  have hyn : y ≠ 0 := fun he => (abs_pos.mpr hw).ne (by simpa [he] using hy)
  by_cases hpos : 0 ≤ (w : ℝ*)
  · exact ⟨⟨y, hyt⟩, ⟨y, hyt⟩, hyn, hy.trans (abs_of_nonneg hpos)⟩
  · refine ⟨⟨y, hyt⟩, ⟨-y, tiny_neg hyt⟩, hyn, ?_⟩
    change y * -y = _
    rw [mul_neg, hy, abs_of_neg (lt_of_not_ge hpos), neg_neg]

lemma tiny_div_real {x : ℝ*} (hx : Tiny x) (c : ℝ) (hc : c ≠ 0) : Tiny (x / (c : ℝ*)) := by
  intro r hr
  rw [abs_div, div_lt_iff₀ (abs_pos.mpr (Hyperreal.coe_ne_zero.mpr hc)),
    ← Hyperreal.coe_abs, ← Hyperreal.coe_mul]
  exact hx _ (mul_pos hr (abs_pos.mpr hc))

/-- The affine polynomial formula, stated as a difference to avoid its constant term. -/
lemma eval_sub_affine {p : Polynomial ℝ*} (hp : p.natDegree ≤ 1) (s t : ℝ*) :
    p.eval s - p.eval t = p.coeff 1 * (s-t) := by
  have he (x : ℝ*) : p.eval x = p.coeff 1 * x + p.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hp]
    simp
  rw [he, he]; ring

def shiftDiff (p : Polynomial ℝ*) (s t : ℝ*) : Polynomial ℝ* := taylor s p - taylor t p

lemma eval_shiftDiff (p : Polynomial ℝ*) (s t x : ℝ*) :
    (shiftDiff p s t).eval x = p.eval (x+s) - p.eval (x+t) := by
  simp [shiftDiff, taylor_eval]

lemma shiftDiff_degree {p : Polynomial ℝ*} {n : ℕ} (hd : p.natDegree = n+1)
    (s t : ℝ*) (hst : s ≠ t) :
    (shiftDiff p s t).natDegree = n ∧
    (shiftDiff p s t).leadingCoeff = p.leadingCoeff * (↑(n+1 : ℕ) : ℝ*) * (s-t) := by
  have hbound : (shiftDiff p s t).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [shiftDiff, coeff_sub]
    by_cases hkn : k = n+1
    · rw [hkn, ← hd, coeff_taylor_natDegree, coeff_taylor_natDegree, sub_self]
    · have ht (r : ℝ*) : (taylor r p).natDegree < k := by rw [natDegree_taylor, hd]; omega
      rw [coeff_eq_zero_of_natDegree_lt (ht _), coeff_eq_zero_of_natDegree_lt (ht _), sub_zero]
  have ha : (hasseDeriv n p).natDegree ≤ 1 := (natDegree_hasseDeriv_le _ _).trans (by omega)
  have hcoeff : (shiftDiff p s t).coeff n = p.leadingCoeff * (↑(n+1 : ℕ) : ℝ*) * (s-t) := by
    rw [shiftDiff, coeff_sub, taylor_coeff, taylor_coeff, eval_sub_affine ha,
      hasseDeriv_coeff, Nat.add_comm 1 n, Nat.choose_succ_self_right, ← hd, coeff_natDegree]
    ring
  have hp : p ≠ 0 := fun he => by simp [he] at hd
  have hc : (shiftDiff p s t).coeff n ≠ 0 := by
    rw [hcoeff]; exact mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (by positivity)) (sub_ne_zero.mpr hst)
  have hdeg := le_antisymm hbound (le_natDegree_of_ne_zero hc)
  exact ⟨hdeg, by simpa only [leadingCoeff, hdeg] using hcoeff⟩

/-- The only admissibility condition used in the induction. -/
abbrev KeepsI (p : Polynomial ℝ*) := ∀ x : I, Tiny (p.eval (x : ℝ*))

def arg (p : Polynomial ℝ*) (hp : KeepsI p) (x : I) : I := ⟨_, hp x⟩

lemma keeps_shiftDiff {p : Polynomial ℝ*} (hp : KeepsI p) (s t : I) :
    KeepsI (shiftDiff p (s : ℝ*) (t : ℝ*)) := by
  intro x
  rw [eval_shiftDiff]
  exact infinitesimals.sub_mem (hp (x+s)) (hp (x+t))

lemma arg_shiftDiff {p : Polynomial ℝ*} (hp : KeepsI p) (s t x : I) :
    arg _ (keeps_shiftDiff hp s t) x = arg p hp (x+s) - arg p hp (x+t) :=
  Subtype.ext (eval_shiftDiff p _ _ _)

/-- For this one `w`, *all* differences of distinct shifts have leading-coefficient
image containing `p.leadingCoeff * w`. This allows an exact zero-correlation induction. -/
lemma shifts_for_param {p : Polynomial ℝ*} {n : ℕ} (hd : p.natDegree = n+1)
    (w : I) (hw : (w : ℝ*) ≠ 0) : ∃ H : ℕ → I, ∀ i j, i ≠ j →
    (shiftDiff p (H i) (H j)).natDegree = n ∧
    ∃ w' : I, (shiftDiff p (H i) (H j)).leadingCoeff * (w' : ℝ*) = p.leadingCoeff * (w : ℝ*) := by
  obtain ⟨h, u, hhn, hhu⟩ := factor_param w hw
  refine ⟨fun i => i • h, ?_⟩
  intro i j hij
  have hs (k : ℕ) : ((k • h : I) : ℝ*) = k * (h : ℝ*) := by simp [nsmul_eq_mul]
  have hij' : (i : ℝ*) ≠ (j : ℝ*) := by exact_mod_cast hij
  have hne : ((i • h : I) : ℝ*) ≠ ((j • h : I) : ℝ*) := by
    rw [hs, hs]; exact fun he => hij' (mul_right_cancel₀ hhn he)
  obtain ⟨hdeg, hlc⟩ := shiftDiff_degree hd _ _ hne
  let c : ℝ := (↑(n+1 : ℕ) : ℝ) * ((i : ℝ) - (j : ℝ))
  have hc : c ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hij))
  have ccast (k : ℕ) : ((k : ℝ) : ℝ*) = k := map_natCast Hyperreal.coeRingHom k
  have hcast : (c : ℝ*) = (↑(n+1 : ℕ) : ℝ*) * ((i : ℝ*) - (j : ℝ*)) := by
    simp only [c, Hyperreal.coe_mul, Hyperreal.coe_sub, ccast]
  refine ⟨hdeg, ⟨⟨(u : ℝ*) / (c : ℝ*), tiny_div_real u.property c hc⟩, ?_⟩⟩
  change (shiftDiff p _ _).leadingCoeff * ((u : ℝ*) / (c : ℝ*)) = _
  rw [hlc, hs, hs, ← hhu, ← sub_mul, ← mul_assoc, ← mul_assoc,
    mul_assoc p.leadingCoeff (↑(n+1 : ℕ) : ℝ*) _, ← hcast]
  field_simp [Hyperreal.coe_ne_zero.mpr hc]

end Radial.Poly
