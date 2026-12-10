import Submission.Plucker4

/-! # Elementary incidence geometry of two noncircularly projected circles -/

namespace Erdos1083.Hopf4.Ellipse
open Matrix Finset Polynomial
open scoped Matrix Polynomial

abbrev V2 := V 2
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def half (u : V2) : Prop := 0 < u 0 ∧ u ⬝ᵥ u = 1
noncomputable def slope (u : V2) := u 1 / u 0
def area (u v : V2) := u 0*v 1-u 1*v 0

def n2 (u : V2) := u ⬝ᵥ u

lemma n2_def (u : V2) : n2 u = u 0^2 + u 1^2 := by simp [n2,dotProduct,Fin.sum_univ_two,sq]
lemma n2_pos (u : V2) (h : u ≠ 0) : 0 < n2 u := by
  exact lt_of_le_of_ne (by rw [n2_def]; positivity) (Ne.symm (fun hh => h (dotProduct_self_eq_zero.mp hh)))
lemma dot_def (u v : V2) : u ⬝ᵥ v = u 0*v 0+u 1*v 1 := Fin.sum_univ_two _
lemma half_unit {u : V2} (h : half u) : u 0^2+u 1^2=1 := (n2_def u).symm.trans h.2
lemma half_ne_zero {u : V2} (h : half u) : u ≠ 0 := fun h0 => ne_of_gt h.1 (congrFun h0 _)
lemma slope_mul {u : V2} (h : half u) : slope u*u 0 = u 1 := div_mul_cancel₀ _ h.1.ne'
lemma slope_eq_iff {u v : V2} (hu : half u) (hv : half v) : slope u = slope v ↔ u = v := by
  refine ⟨fun h ↦ ?_,congrArg slope⟩
  let s := slope u
  have hu' : s*u 0=u 1 := slope_mul hu
  have hv' : s*v 0=v 1 := by change slope u*v 0=v 1; rw [h]; exact slope_mul hv
  have q1 := half_unit hu
  have q2 := half_unit hv
  rw [←hu'] at q1
  rw [←hv'] at q2
  have eq : (u 0^2-v 0^2)*(1+s^2) = 0 := by linear_combination q1-q2
  have e := (mul_eq_zero.mp eq).resolve_right (by positivity)
  have h0 : u 0 = v 0 := by nlinarith [hu.1,hv.1]
  ext i
  fin_cases i
  · exact h0
  · change u 1=v 1
    rw [←hu',←hv',h0]

lemma area_ne_zero {u v : V2} (hu : half u) (hv : half v) (h : u ≠ v) : area u v ≠ 0 := by
  intro e
  apply h
  apply (slope_eq_iff hu hv).mp
  exact (div_eq_div_iff hu.1.ne' hv.1.ne').mpr (by linarith [show u 0*v 1-u 1*v 0 = 0 from e])

lemma area_pos {u v : V2} (hu : half u) (hv : half v) (h : slope u < slope v) : 0 < area u v := by
  have he := (div_lt_div_iff₀ hu.1 hv.1).mp h
  dsimp [area]
  linarith

/-- A homogeneous binary quadratic cuts the front unit semicircle at most twice. -/
lemma card_quad_le (S : Finset V2) (hp : ∀ x∈S,half x) (a b c : ℝ)
    (habc : ¬(a=0 ∧ b=0 ∧ c=0))
    (hq : ∀x∈S, a*(x 1)^2+b*(x 1*x 0)+c*(x 0)^2=0) : S.card ≤ 2 := by
  classical
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hne : p ≠ 0 := by
    intro h
    have f (t : ℝ) : a*t^2+b*t+c=0 := by simpa [p] using congrArg (eval t) h
    apply habc
    have h0 := f 0; have h1 := f 1; have hn := f (-1)
    norm_num at h0 h1 hn
    exact ⟨by linarith, by linarith, h0⟩
  have hmem : (S.image slope).val ⊆ p.roots := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (show z∈S.image slope from hz)
    apply (mem_roots hne).mpr
    simp only [IsRoot,p,eval_add,eval_mul,eval_C,eval_pow,eval_X,slope]
    field_simp [(hp x hx).1.ne']
    linear_combination hq x hx
  have hi : (S : Set V2).InjOn slope := fun x hx y hy h => (slope_eq_iff (hp x hx) (hp y hy)).mp h
  calc S.card = (S.image slope).card := (card_image_of_injOn hi).symm
       _ ≤ p.natDegree := card_le_degree_of_subset_roots hmem
       _ ≤ 2 := natDegree_quadratic_le

/-- An affine line intersects the front semicircle at most twice. -/
lemma card_dot_level (S : Finset V2) (hp : ∀ x∈S,half x) (a : V2) (ha : a≠0) (t : ℝ)
    (hc : ∀ x∈S,x ⬝ᵥ a = t) : S.card ≤ 2 := by
  classical
  apply card_quad_le S hp (a 1^2-t^2) (2*a 1*a 0) (a 0^2-t^2)
  · rintro ⟨h1,h2,h0⟩
    rcases mul_eq_zero.mp h2 with h|h
    · have hy := (mul_eq_zero.mp h).resolve_left (by norm_num)
      apply ha
      ext i
      fin_cases i
      · change a 0 = 0; nlinarith
      · change a 1 = 0; nlinarith
    · apply ha
      ext i
      fin_cases i
      · change a 0 = 0; nlinarith
      · change a 1 = 0; nlinarith
  · intro x hx
    have hs := congrArg (fun v : ℝ => v^2) (hc x hx)
    rw [dot_def] at hs
    linear_combination hs - t^2 * (half_unit (hp x hx))

lemma area_mulVec (M : Mat) (x y : V2) : area (M *ᵥ x) (M *ᵥ y)=M.det * area x y := by
  simp [area, mulVec, dotProduct, Matrix.det_fin_two, Fin.sum_univ_two]
  ring

lemma similar_transpose_iff (M : Mat) : Similar M.transpose ↔ Similar M := by
  rw [similar_iff_zero, similar_iff_zero]
  simp only [Matrix.transpose_apply]
  ring_nf

lemma gram_ne_scalar (M : Mat) (hM : ¬Similar M) (k : ℝ) : M.transpose*M ≠ k • 1 := by
  intro hh
  apply hM
  apply (similar_transpose_iff _).mp
  have ha := congrFun (congrFun hh 0) 0
  have hb := congrFun (congrFun hh 1) 1
  have hc := congrFun (congrFun hh 0) 1
  simp [Matrix.mul_apply,Fin.sum_univ_two] at ha hb hc
  constructor
  · simp only [Matrix.transpose_apply]; nlinarith only [ha,hb]
  · exact hc

/-- A nonconstant quadratic norm has uniformly small level sets on a semicircle. -/
lemma card_n2_level (S : Finset V2) (M : Mat) (k : ℝ) (hg : M.transpose * M ≠ k • 1)
    (hp : ∀ x∈S,half x) (hm : ∀ x∈S,n2 (M *ᵥ x) = k) : S.card ≤ 2 := by
  apply card_quad_le S hp (M 0 1^2 + M 1 1^2-k)
    (2*(M 0 0*M 0 1+ M 1 0*M 1 1)) (M 0 0^2+M 1 0^2-k)
  · rintro ⟨a,b,c⟩
    apply hg
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      nlinarith only [a,b,c]
  · intro x hx
    have e := hm x hx
    simp [n2_def] at e
    linear_combination e - k*(half_unit (hp x hx))

/-- Two independent linear dot equations give at most two pairs on the front semicircle,
unless the length of the first testing covector is unchanged. -/
lemma codegree (S : Finset (V2 × V2)) (a b c d : V2) (hbd : area b d ≠ 0)
    (hneq : n2 a ≠ n2 b) (hunit : ∀ p ∈ S,half p.1 ∧ half p.2)
    (hab : ∀ p∈S, a ⬝ᵥ p.1 = b ⬝ᵥ p.2) (hcd : ∀ p∈S,c ⬝ᵥ p.1 = d ⬝ᵥ p.2) : S.card ≤ 2 := by
  classical
  let P : Mat := ![a,c]
  let Q : Mat := ![b,d]
  have hQ : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by rwa [Matrix.det_fin_two])
  let T := Q⁻¹ * P
  have he : Q*T=P := by dsimp [T]; rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hQ,Matrix.one_mul]
  have hG : T.transpose*T ≠ (1 : ℝ) • 1 := by
    simp only [one_smul]
    intro h
    have h' : T*T.transpose = 1 := (mul_eq_one_comm.mp h)
    have hh : P*P.transpose = Q*Q.transpose := by
      nth_rw 1 [← he]
      nth_rw 1 [← he]
      rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc T, h', Matrix.one_mul]
    have hNorm := congrFun (congrFun hh 0) 0
    exact hneq hNorm
  have hw (p) (hp:p∈S) : T *ᵥ p.1 = p.2 := by
    apply Matrix.mulVec_injective_of_det_ne_zero (isUnit_iff_ne_zero.mp hQ)
    rw [Matrix.mulVec_mulVec,he]
    ext i; fin_cases i
    · exact hab p hp
    · exact hcd p hp
  have hI : (S : Set (V2×V2)).InjOn Prod.fst := by
    intro x hx y hy e
    exact Prod.ext e (by rw [←hw x hx, ←hw y hy,e])
  rw [← card_image_of_injOn hI]
  apply card_n2_level _ T 1 hG
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (hunit p hp).1
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    rw [hw p hp]
    exact (hunit p hp).2.2

def up (a x : V2) : Prop := area a x ≤ 0

lemma dot_change (a u v : V2) (hu : half u) (hv : half v) :
    (a ⬝ᵥ u - a ⬝ᵥ v)*(1+u ⬝ᵥ v)=area u v*(area a u + area a v) := by
  simp only [dot_def,area]
  linear_combination (a 0*v 0+a 1*v 1)*(half_unit hu) - (a 0*u 0+a 1*u 1)*(half_unit hv)

lemma one_plus_dot_pos {u v : V2} (hu : half u) (hv : half v) : 0 < 1+u ⬝ᵥ v := by
  rw [dot_def]
  have h0 : 0 < (u 0+v 0)^2 := sq_pos_of_pos (add_pos hu.1 hv.1)
  nlinarith only [half_unit hu,half_unit hv,h0,sq_nonneg (u 1+v 1)]

lemma area_pair_test (a u v : V2) (h : area u v ≠ 0) (h1 : area a u = 0) (h2 : area a v = 0) : a = 0 := by
  ext i; fin_cases i
  · change a 0=0
    apply (mul_eq_zero.mp (show area u v * a 0 = 0 from ?_)).resolve_left h
    dsimp [area] at *
    linear_combination -v 0*h1 + u 0*h2
  · change a 1=0
    apply (mul_eq_zero.mp (show area u v * a 1 = 0 from ?_)).resolve_left h
    dsimp [area] at *
    linear_combination -v 1*h1 + u 1*h2

/-- A row functional is monotone separately on its two sign arcs. -/
lemma dot_lt_of_up {a u v : V2} (ha:a≠0) (hu : half u) (hv : half v) (hs : slope u < slope v)
    (h1 : up a u) (h2 : up a v) : a ⬝ᵥ u < a ⬝ᵥ v := by
  have h:=area_pos hu hv hs
  have ht : area a u + area a v < 0 := lt_of_le_of_ne (add_nonpos h1 h2) (fun e => ha <|
    area_pair_test _ _ _ h.ne' (by linarith [show area a u≤0 from h1,show area a v≤0 from h2])
      (by linarith [show area a u≤0 from h1,show area a v≤0 from h2]))
  have hneg := mul_neg_of_pos_of_neg h ht
  rw [← dot_change _ _ _ hu hv] at hneg
  by_contra! hbad
  exact hneg.not_ge (mul_nonneg (sub_nonneg.mpr hbad) (one_plus_dot_pos hu hv).le)

lemma dot_gt_of_not_up {a u v : V2} (hu : half u) (hv : half v) (hs : slope u < slope v)
    (h1 : ¬up a u) (h2 : ¬up a v) : a ⬝ᵥ v < a ⬝ᵥ u := by
  have h:=area_pos hu hv hs
  have ht : 0 < area a u + area a v := add_pos (lt_of_not_ge h1) (lt_of_not_ge h2)
  have hpos := mul_pos h ht
  rw [← dot_change _ _ _ hu hv] at hpos
  by_contra! hbad
  exact hpos.not_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad) (one_plus_dot_pos hu hv).le)

end Erdos1083.Hopf4.Ellipse
