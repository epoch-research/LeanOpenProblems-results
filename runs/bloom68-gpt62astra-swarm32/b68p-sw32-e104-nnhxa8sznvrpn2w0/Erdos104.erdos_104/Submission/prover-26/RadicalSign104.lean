import Submission.RadicalSub104

/-! # A linear-degree sign description of a rational two-radical sheet -/
noncomputable section
open RadicalSub104 MvPolynomial SignType
namespace Erdos104.RadicalSign

private def decode (a b d : SignType) : SignType :=
  if a = 0 then b else if b = 0 then a else if a = b then a else a*d

private theorem decode_sum (a b : ℝ) : sign (a+b) = decode (sign a) (sign b) (sign (a^2-b^2)) := by
  have he : a^2-b^2 = (a-b)*(a+b) := by ring
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [decode, sign_neg ha, sign_neg hb, sign_neg (add_neg ha hb)]
  · simp [decode, sign_neg ha]
  · rw [he, sign_mul, sign_neg (sub_neg.mpr (ha.trans hb))]
    simp [decode, sign_neg ha, sign_pos hb]
  · simp [decode]
  · simp [decode]
  · simp [decode]
  · rw [he, sign_mul, sign_pos (sub_pos.mpr (hb.trans ha))]
    simp [decode, sign_pos ha, sign_neg hb]
  · simp [decode, sign_pos ha]
  · simp [decode, sign_pos ha, sign_pos hb, sign_pos (add_pos ha hb)]

private theorem sign_sum_congr {a b c d : ℝ} (ha : sign a = sign c) (hb : sign b = sign d)
    (hd : sign (a^2-b^2) = sign (c^2-d^2)) : sign (a+b) = sign (c+d) := by
  rw [decode_sum, decode_sum c d, ha, hb, hd]

private def tests1 (R a b : Poly) : Fin 3 → Poly := ![a, b, a^2-R*b^2]

private theorem same1 (a b : Poly) {R : Poly} {x x' : Point} {u u' : ℝ}
    (hu : u^2 = eval x R) (hu' : u'^2 = eval x' R) (hsu : sign u = sign u')
    (ht : ∀ j, sign (eval x (tests1 R a b j)) = sign (eval x' (tests1 R a b j))) :
    sign (eval x a + eval x b*u) = sign (eval x' a + eval x' b*u') := by
  apply sign_sum_congr (ht 0)
  · rw [sign_mul, sign_mul, hsu]; exact congrArg (· * sign u') (ht 1)
  · simpa [tests1, mul_pow, ← hu, ← hu', mul_comm] using ht 2

private def E (R S : Poly) (B : Four) : Poly := B 0^2 + R*(B 1)^2 - S*((B 2)^2 + R*(B 3)^2)
private def O (S : Poly) (B : Four) : Poly := C 2*(B 0*B 1-S*(B 2*B 3))

private def raw (R S : Poly) (B : Four) : Fin 3 → Fin 3 → Poly :=
  ![tests1 R (B 0) (B 1), tests1 R (B 2) (B 3), tests1 R (E R S B) (O S B)]

private theorem collapse (R S : Poly) (B : Four) (x : Point) {u v : ℝ} (hu : u^2=eval x R) (hv : v^2=eval x S) :
    (eval x (B 0) + eval x (B 1)*u)^2-((eval x (B 2) + eval x (B 3)*u)*v)^2 =
      eval x (E R S B) + eval x (O S B)*u := by
  simp [E, O, ← hu, ← hv]; ring

private theorem group_value (B : Four) (x : Point) (u v : ℝ) :
    value B x u v = (eval x (B 0) + eval x (B 1)*u)+(eval x (B 2) + eval x (B 3)*u)*v := by
  unfold value; ring

private theorem same_raw (R S : Poly) (B : Four) {x x' : Point} {u v u' v' : ℝ}
    (hu : u^2=eval x R) (hv : v^2=eval x S) (hu' : u'^2=eval x' R) (hv' : v'^2=eval x' S)
    (hsu : sign u = sign u') (hsv : sign v = sign v')
    (ht : ∀ i j, sign (eval x (raw R S B i j)) = sign (eval x' (raw R S B i j))) :
    sign (value B x u v) = sign (value B x' u' v') := by
  rw [group_value, group_value B x']
  apply sign_sum_congr (same1 _ _ hu hu' hsu (ht 0))
  · rw [sign_mul, sign_mul, hsv]; exact congrArg (·*sign v') (same1 _ _ hu hu' hsu (ht 1))
  · rw [collapse R S B x hu hv, collapse R S B x' hu' hv']
    exact same1 _ _ hu hu' hsu (ht 2)

/-- Nine polynomials to test the sign of `H` on a single two-radical sheet. Constant `H` needs no tests. -/
def pullTests (R S den : Poly) (F : Fin 2 → Four) (H : Poly) : Fin 3 × Fin 3 → Poly :=
  if H.totalDegree = 0 then fun _ => 0 else fun (i,j) => raw R S (substCoeffs R S den F H) i j

/-- The root signs and positive denominator determine a sheet; all needed zero signs are included. -/
theorem pull_same_sign (R S den : Poly) (F : Fin 2 → Four) (H : Poly) {x x' : Point} {u v u' v' : ℝ}
    (hu : u^2=eval x R) (hv : v^2=eval x S) (hu' : u'^2=eval x' R) (hv' : v'^2=eval x' S)
    (hx : 0 < eval x den) (hx' : 0 < eval x' den) (hsu : sign u = sign u') (hsv : sign v = sign v')
    (ht : ∀ ij, sign (eval x (pullTests R S den F H ij)) = sign (eval x' (pullTests R S den F H ij))) :
    sign (eval (imagePoint den F x u v) H) = sign (eval (imagePoint den F x' u' v') H) := by
  classical
  by_cases hH : H.totalDegree = 0
  · nth_rw 1 2 [totalDegree_eq_zero_iff_eq_C.mp hH]
    simp
  · have he := same_raw R S (substCoeffs R S den F H) hu hv hu' hv' hsu hsv fun i j => by
      simpa [pullTests,hH] using ht (i,j)
    rw [← eval_substCoeffs _ _ _ _ _ hu hv hx.ne', ← eval_substCoeffs _ _ _ _ _ hu' hv' hx'.ne',
      sign_mul, sign_mul, sign_pos (pow_pos hx _), sign_pos (pow_pos hx' _), one_mul, one_mul] at he
    exact he

private theorem deg_mul' {a b : Poly} {m n : ℕ} (ha : a.totalDegree ≤ m) (hb : b.totalDegree ≤ n) :
    (a*b).totalDegree ≤ m+n := (totalDegree_mul ..).trans (Nat.add_le_add ha hb)

private theorem deg_add' {a b : Poly} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a+b).totalDegree ≤ n := (totalDegree_add ..).trans (max_le ha hb)

private theorem deg_sub' {a b : Poly} {n : ℕ} (ha : a.totalDegree ≤ n) (hb : b.totalDegree ≤ n) :
    (a-b).totalDegree ≤ n := (totalDegree_sub ..).trans (max_le ha hb)

private theorem deg_sq' {a : Poly} {n : ℕ} (ha : a.totalDegree ≤ n) :
    (a^2).totalDegree ≤ 2*n := (totalDegree_pow ..).trans (Nat.mul_le_mul_left 2 ha)

private theorem deg_tests1 {R a b : Poly} {L D : ℕ} (hR : R.totalDegree ≤ L) (ha : a.totalDegree ≤ D)
    (hb : b.totalDegree ≤ D) (j : Fin 3) : (tests1 R a b j).totalDegree ≤ 2*D+L := by
  fin_cases j
  · exact ha.trans (by omega)
  · exact hb.trans (by omega)
  · exact deg_sub' ((deg_sq' ha).trans (by omega)) ((deg_mul' hR (deg_sq' hb)).trans (by omega))

private theorem deg_EO {R S : Poly} {B : Four} {L D : ℕ} (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L)
    (hB : ∀ i, (B i).totalDegree ≤ D) : (E R S B).totalDegree ≤ 2*D+2*L ∧ (O S B).totalDegree ≤ 2*D+2*L := by
  have pair i j : (B i^2+R*B j^2).totalDegree ≤ 2*D+L :=
    deg_add' ((deg_sq' (hB i)).trans (by omega)) ((deg_mul' hR (deg_sq' (hB j))).trans (by omega))
  have bb i j : (B i*B j).totalDegree ≤ 2*D := (deg_mul' (hB i) (hB j)).trans (by omega)
  refine ⟨deg_sub' ((pair 0 1).trans (by omega)) ((deg_mul' hS (pair 2 3)).trans (by omega)), ?_⟩
  unfold O
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  exact deg_sub' ((bb 0 1).trans (by omega)) ((deg_mul' hS (bb 2 3)).trans (by omega))

/-- Per-test degree linear in `H`, with zero cost for constants. -/
theorem degree_pullTests {R S den : Poly} {F : Fin 2 → Four} (H : Poly) {L : ℕ}
    (hR : R.totalDegree ≤ L) (hS : S.totalDegree ≤ L) (hd : den.totalDegree ≤ L)
    (hF : ∀ j i, (F j i).totalDegree ≤ L) (ij : Fin 3 × Fin 3) :
    (pullTests R S den F H ij).totalDegree ≤ 17 * L * H.totalDegree := by
  by_cases hH : H.totalDegree = 0
  · simp [pullTests,hH]
  have hn := Nat.one_le_iff_ne_zero.mpr hH
  have hl := Nat.mul_le_mul_left L hn
  rw [Nat.mul_one] at hl
  rcases ij with ⟨i,j⟩
  simp only [pullTests, if_neg hH]
  let B := substCoeffs R S den F H
  have hb := totalDegree_substCoeffs H hR hS hd hF
  change ∀ i, (B i).totalDegree ≤ _ at hb
  fin_cases i
  · exact (deg_tests1 hR (hb 0) (hb 1) j).trans (by nlinarith only [hl])
  · exact (deg_tests1 hR (hb 2) (hb 3) j).trans (by nlinarith only [hl])
  · obtain ⟨he,ho⟩ := deg_EO hR hS hb
    exact (deg_tests1 hR he ho j).trans (by nlinarith only [hl])

/-- A fixed signed square-root branch is continuous, even at coalescing roots. -/
def root (b : Bool) (r : ℝ) := if b then Real.sqrt r else -Real.sqrt r

theorem root_continuous (b : Bool) : Continuous (root b) := by
  cases b
  · exact Real.continuous_sqrt.neg
  · exact Real.continuous_sqrt

@[simp] theorem root_sq (b : Bool) {r : ℝ} (hr : 0 ≤ r) : root b r ^ 2 = r := by
  cases b <;> simp [root, Real.sq_sqrt hr]

theorem exists_root {u r : ℝ} (hu : u^2=r) : ∃ b : Bool, u = root b r := by
  have hr := hu ▸ sq_nonneg u
  rcases eq_or_eq_neg_of_sq_eq_sq u (Real.sqrt r) (by rw [hu, Real.sq_sqrt hr]) with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem root_same_sign (b : Bool) {r s : ℝ} (hr : 0 ≤ r) (_hs : 0 ≤ s) (he : sign r = sign s) :
    sign (root b r) = sign (root b s) := by
  rcases eq_or_lt_of_le hr with hr | hr
  · subst r
    have hs' := sign_eq_zero_iff.mp (he.symm.trans sign_zero)
    rw [hs']
  · have hs' := sign_eq_one_iff.mp (he.symm.trans (sign_pos hr))
    cases b <;> simp [root, sign_pos (Real.sqrt_pos.mpr hr), sign_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hr)),
      sign_pos (Real.sqrt_pos.mpr hs'), sign_neg (neg_neg_of_pos (Real.sqrt_pos.mpr hs'))]

/-- Single signed sheet of the rational two-radical map. -/
def sheet (R S den : Poly) (F : Fin 2 → Four) (b c : Bool) (x : Point) : Point :=
  imagePoint den F x (root b (eval x R)) (root c (eval x S))

def domain (R S den : Poly) : Set Point := {x | 0 ≤ eval x R ∧ 0 ≤ eval x S ∧ 0 < eval x den}

theorem continuousOn_sheet (R S den : Poly) (F : Fin 2 → Four) (b c : Bool) :
    ContinuousOn (sheet R S den F b c) (domain R S den) := by
  apply continuousOn_pi.mpr
  intro j
  change ContinuousOn (fun x => _ / eval x den) _
  apply ContinuousOn.div _ den.continuous_eval.continuousOn (fun _ hx => hx.2.2.ne')
  apply Continuous.continuousOn
  have he (P : Poly) := P.continuous_eval
  have hu := (root_continuous b).comp R.continuous_eval
  have hv := (root_continuous c).comp S.continuous_eval
  dsimp only [value]
  fun_prop

end Erdos104.RadicalSign
