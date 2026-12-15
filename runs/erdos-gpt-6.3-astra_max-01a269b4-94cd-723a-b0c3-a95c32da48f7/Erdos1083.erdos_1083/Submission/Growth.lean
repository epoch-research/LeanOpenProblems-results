import Submission.Cover
import Submission.Components

/-!
# Growth of strict signs on the null quadric

Fix a null direction `v`. A complement to `ℝ ∙ v` in `ker (B v)` supplies the
parameters both for the quadratic charts off the hyperplane and for linear
charts on the hyperplane. All rescalings of the represented vectors are positive.
-/

noncomputable section
namespace Erdos1083.Cut
open Module Finset MvPolynomial

namespace Growth
variable {D : Type} [AddCommGroup D] [Module ℝ D]
    {B : LinearMap.BilinForm ℝ D} {d : ℕ} {J : Type} [Fintype J]

/-- A chart with origin `a`. When `B v a = 0` the quadratic term vanishes. -/
def param (B : LinearMap.BilinForm ℝ D) (v : D) (e : J → D) (a : D)
    (x : J → ℝ) : D :=
  let z := a + ∑ i, x i • e i
  z + (-(B v a) / 2 * B z z) • v

/-- Use `B u` to split the null line off the hyperplane. -/
private lemma hyperplane_coords [FiniteDimensional ℝ D] (hd : finrank ℝ D = d + 2)
    (hs : B.IsSymm) {v u : D} (hv : B v v = 0) (hu : B v u = 1) :
    ∃ e : Fin d → D, ∀ y, B v y = 0 → ∃ (x : Fin d → ℝ) (b : ℝ),
      y = (∑ i, x i • e i) + b • v := by
  let K := LinearMap.ker (B v)
  let v' : K := ⟨v, hv⟩
  let L := (B u).domRestrict K
  have hv' : L v' = 1 := (hs.eq u v).trans hu
  have hL : L ≠ 0 := fun h => by simp [h] at hv'
  have hB : B v ≠ 0 := fun h => by simp [h] at hu
  let A := LinearMap.ker L
  have hK : finrank ℝ K + 1 = finrank ℝ D := Dual.finrank_ker_add_one_of_ne_zero hB
  have hA : finrank ℝ A + 1 = finrank ℝ K := Dual.finrank_ker_add_one_of_ne_zero hL
  let t := finBasisOfFinrankEq ℝ A (show finrank ℝ A = d by omega)
  let F := K.subtype.comp A.subtype
  refine ⟨fun i => F (t i), fun y hy => ?_⟩
  let y' : K := ⟨y, hy⟩
  let z : A := ⟨y' - L y' • v', by
    change L (y' - L y' • v') = 0
    rw [map_sub, map_smul, hv', smul_eq_mul, mul_one, sub_self]⟩
  refine ⟨fun i => t.repr z i, L y', ?_⟩
  have he := congrArg F (t.sum_repr z)
  simp only [map_sum, map_smul] at he
  rw [he]
  exact (sub_add_cancel y (L y' • v)).symm

private lemma normalize (a : ℝ) :
    ∃ r : ℝ, 0 < r ∧ (r * a = 0 ∨ r * a = 1 ∨ r * a = -1) := by
  by_cases h : a = 0
  · exact ⟨1, one_pos, Or.inl (by simp [h])⟩
  refine ⟨|a|⁻¹, inv_pos.mpr (abs_pos.mpr h), Or.inr ?_⟩
  rcases ne_iff_lt_or_gt.mp h with ha | ha
  · right; rw [abs_of_neg ha, inv_neg, neg_mul, inv_mul_cancel₀ h]
  · left; rw [abs_of_pos ha, inv_mul_cancel₀ h]

/-- On either slice `B v z = ±1`, solve the null equation along the line `ℝ ∙ v`. -/
private lemma solve (hs : B.IsSymm) {v z : D} {b c : ℝ} (hv : B v v = 0)
    (hz : B v z = c) (hc : c ^ 2 = 1) (h : B (z + b • v) (z + b • v) = 0) :
    -c / 2 * B z z = b := by
  simp only [B.add_left, B.add_right, B.smul_left, B.smul_right, hs.eq z v, hv, hz] at h
  linear_combination -c / 2 * h + b * hc

/-- Five charts suffice, including the origin: normalize the pairing off the
hyperplane, and the coefficient of `v` on the hyperplane. -/
lemma cone_charts [FiniteDimensional ℝ D] (hd : finrank ℝ D = d + 2)
    (hs : B.IsSymm) {v u : D} (hv : B v v = 0) (hu : B v u = 1) :
    ∃ (v : D) (e : Fin d → D) (A : Finset D), #A ≤ 5 ∧
      ∀ w, B w w = 0 → ∃ a ∈ A, ∃ (x : Fin d → ℝ) (r : ℝ), 0 < r ∧
        param B v e a x = r • w := by
  classical
  obtain ⟨e, he⟩ := hyperplane_coords hd hs hv hu
  refine ⟨v, e, {u, -u, v, -v, 0}, ?_, fun w hw => ?_⟩
  · iterate 4 refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  by_cases ho : B v w = 0
  · obtain ⟨x, b, hx⟩ := he w ho
    obtain ⟨r, hr, hrb⟩ := normalize b
    refine ⟨(r * b) • v, ?_, fun i => r * x i, r, hr, ?_⟩
    · rcases hrb with h | h | h <;> simp [h]
    · simp [param, hv, hx, smul_add, smul_sum, smul_smul, add_comm]
  obtain ⟨r, hr, hrw⟩ := normalize (B v w)
  have hsign := hrw.resolve_left (mul_ne_zero hr.ne' ho)
  let a := (r * B v w) • u
  have ha : B v a = r * B v w := by simp [a, hu]
  obtain ⟨x, b, hx⟩ := he (r • w - a) (by rw [map_sub, B.smul_right, ha, sub_self])
  let z := a + ∑ i, x i • e i
  have hy : r • w = z + b • v := by
    rw [sub_eq_iff_eq_add', ← add_assoc] at hx
    exact hx
  have hz : B v z = B v a := by
    have h : B v (r • w) = B v a := by rw [B.smul_right, ha]
    simpa [hy, hv] using h
  have hc : (B v a) ^ 2 = 1 := by rcases hsign with h | h <;> simp [ha, h]
  have hq : B (z + b • v) (z + b • v) = 0 := by rw [← hy]; simp [hw]
  refine ⟨a, ?_, x, r, hr, ?_⟩
  · rcases hsign with h | h <;> simp [a, h]
  · change z + (-(B v a) / 2 * B z z) • v = r • w
    rw [solve hs hv hz hc hq, hy]

private lemma null_charts [FiniteDimensional ℝ D] (hd : finrank ℝ D = d + 2)
    (hs : B.IsSymm) (hnd : B.Nondegenerate) :
    ∃ (v : D) (e : Fin d → D) (A : Finset D), #A ≤ 5 ∧
      ∀ w, B w w = 0 → ∃ a ∈ A, ∃ (x : Fin d → ℝ) (r : ℝ), 0 < r ∧
        param B v e a x = r • w := by
  by_cases h : ∀ w, B w w = 0 → w = 0
  · refine ⟨0, 0, {0}, by simp, fun w hw => ⟨0, by simp, 0, 1, one_pos, ?_⟩⟩
    simp [param, h w hw]
  push Not at h
  obtain ⟨v, hv, hn⟩ := h
  have hB : B v ≠ 0 := fun e => hn (hnd.1 v (fun y => by rw [e]; rfl))
  obtain ⟨u, hu⟩ := LinearMap.surjective hB 1
  exact cone_charts hd hs hv hu

/-- Composing a linear test with a chart gives a polynomial of degree at most two. -/
lemma param_poly (B : LinearMap.BilinForm ℝ D) (v : D) (e : J → D)
    (a : D) (f : Dual ℝ D) :
    ∃ p : MvPolynomial J ℝ, p.totalDegree ≤ 2 ∧ ∀ x, eval x p = f (param B v e a x) := by
  let P (l : Dual ℝ D) : MvPolynomial J ℝ := C (l a) + ∑ i, X i * C (l (e i))
  have hP (l) : (P l).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    exact fun i _ => (totalDegree_mul _ _).trans (by simp)
  have eP (l) (x : J → ℝ) : eval x (P l) = l (a + ∑ i, x i • e i) := by simp [P]
  let Q := P (B a) + ∑ i, X i * P (B (e i))
  have hQ : Q.totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ((hP _).trans (by decide))
      (totalDegree_finsetSum_le ?_))
    intro i _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X _).le (hP _))
  have eQ (x : J → ℝ) : eval x Q = B (a + ∑ i, x i • e i) (a + ∑ i, x i • e i) := by
    simp only [B.add_left, B.sum_left, B.smul_left]
    simp only [Q, map_add, map_sum, map_mul, eval_X, eP]
  refine ⟨P f + C (-(B v a) / 2) * Q * C (f v), ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((hP _).trans (by decide))
      ((totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, add_zero]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hQ)
  · intro x
    simp only [param, map_add, map_mul, eval_C, eP, eQ, map_smul, smul_eq_mul]

private lemma sign_scale {I : Type} {f : I → Dual ℝ D} {p : I → Bool} {w : D}
    (h : HasSign f p w) {r : ℝ} (hr : 0 < r) : HasSign f p (r • w) := by
  intro i
  have hi := h i
  rw [map_smul, smul_eq_mul]
  split_ifs at hi ⊢
  · exact mul_pos hr hi
  · exact mul_neg_of_pos_of_neg hr hi

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Choose one parameter per projected sign pattern. Only tests in `S` enter
both the distinguishing property and the sum of degrees. -/
private lemma param_bound (B : LinearMap.BilinForm ℝ D) (v : D) (e : J → D) (a : D)
    (f : I → Dual ℝ D) (S : Finset I) :
    #(Zone.proj (signs f (Set.range (param B v e a))) S) ≤
      (4 * (#S + 1)) ^ Fintype.card J := by
  classical
  choose p hp ep using fun i => param_poly B v e a (f i)
  let Z := Zone.proj (signs f (Set.range (param B v e a))) S
  have rep (q : Z) : ∃ x : J → ℝ, ∀ i ∈ S, eval x (p i) ≠ 0 ∧
      (0 < eval x (p i) ↔ q.val i = true) := by
    obtain ⟨r, hr, he⟩ := Zone.mem_proj.mp q.property
    obtain ⟨_, ⟨x, rfl⟩, hs⟩ := (mem_filter.mp hr).2
    refine ⟨x, fun i hi => ?_⟩
    rw [ep, ← he, Zone.restrict_apply_of_mem hi]
    have hh := hs i
    split_ifs at hh with hri
    · exact ⟨hh.ne', iff_of_true hh hri⟩
    · exact ⟨hh.ne, iff_of_false (not_lt.mpr hh.le) hri⟩
  choose w hw using rep
  have same (q t : Z) (h : ∀ i ∈ S,
      0 < eval (w q) (p i) ↔ 0 < eval (w t) (p i)) : q = t := by
    apply Subtype.ext
    rw [← Zone.restrict_of_mem_proj q.property, ← Zone.restrict_of_mem_proj t.property]
    exact Zone.restrict_eq_iff.mpr fun i hi => Bool.eq_iff_iff.mpr
      ((hw q i hi).2.symm.trans ((h i hi).trans (hw t i hi).2))
  have hinj : Function.Injective w := fun q t h => same q t (fun _ _ => by rw [h])
  have hn : ∀ x ∈ univ.image w, ∀ i ∈ S, eval x (p i) ≠ 0 :=
    forall_mem_image.mpr fun q _ i hi => (hw q i hi).1
  have h := poly_strict_signs p S (univ.image w) hn (by
    intro x hx y hy hxy
    obtain ⟨q, -, rfl⟩ := mem_image.mp hx
    obtain ⟨t, -, rfl⟩ := mem_image.mp hy
    exact congrArg w (same q t hxy))
  rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at h
  refine h.trans (Nat.pow_le_pow_left ?_ _)
  have hdeg := sum_le_card_nsmul S (fun i => (p i).totalDegree) 2 fun i _ => hp i
  rw [smul_eq_mul] at hdeg
  omega

private lemma trace_card [FiniteDimensional ℝ D] (hd : finrank ℝ D = d + 2)
    (hs : B.IsSymm) (hnd : B.Nondegenerate) (f : I → Dual ℝ D) (S : Finset I) :
    #(Zone.proj (signs f {w | B w w = 0}) S) ≤ 5 * (4 * (#S + 1)) ^ d := by
  classical
  obtain ⟨v, e, A, hc, hcover⟩ := null_charts hd hs hnd
  let T (a : D) := Zone.proj (signs f (Set.range (param B v e a))) S
  have sub : Zone.proj (signs f {w | B w w = 0}) S ⊆ A.biUnion T := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Zone.mem_proj.mp hq
    obtain ⟨w, hw, hsign⟩ := (mem_filter.mp hp).2
    obtain ⟨a, ha, x, r, hr, he⟩ := hcover w hw
    refine mem_biUnion.mpr ⟨a, ha, Zone.mem_proj.mpr ⟨p, ?_, rfl⟩⟩
    simp only [signs, mem_filter, mem_univ, true_and]
    exact ⟨r • w, ⟨x, he⟩, sign_scale hsign hr⟩
  refine (card_le_card sub).trans ((card_biUnion_le_card_mul A T ((4 * (#S + 1)) ^ d) ?_).trans
    (Nat.mul_le_mul_right _ hc))
  intro a _
  simpa only [T, Fintype.card_fin] using param_bound B v e a f S

end Growth

/-- Uniform growth of the strict sign traces on a nondegenerate null quadric. -/
theorem trace_growth {n : ℕ} (hn : 2 ≤ n) : ∃ C : ℝ, TraceGrowth n C := by
  refine ⟨5 * 4 ^ (n - 1), ?_⟩
  intro D _ _ _ hd B hs hnd m f S
  have hd' : finrank ℝ D = (n - 1) + 2 := by omega
  calc
    _ ≤ ((5 * (4 * (#S + 1)) ^ (n - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Growth.trace_card hd' hs hnd f S)
    _ = _ := by push_cast; rw [mul_pow, mul_assoc]

end Erdos1083.Cut
