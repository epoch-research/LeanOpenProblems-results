import FormalConjecturesUtil

/-!
# A finite obstruction for the four-by-four sum/difference web

The coordinates are homogeneous real three-vectors.  The determinant convention is
that the three vectors are rows (equivalently, columns, by transposition).
This file concerns a finite incidence obstruction only, not a density/extraction
statement or the settlement of an extremal problem.
-/

set_option backward.isDefEq.respectTransparency false

namespace WebObstruction

open Matrix

abbrev Vec := Fin 3 → ℝ

/-- The ordinary three-by-three determinant of three homogeneous vectors. -/
def det (p q r : Vec) : ℝ := Matrix.det ![p, q, r]

lemma det_formula (p q r : Vec) :
    det p q r = p 0 * q 1 * r 2 - p 0 * q 2 * r 1 -
      p 1 * q 0 * r 2 + p 1 * q 2 * r 0 +
      p 2 * q 0 * r 1 - p 2 * q 1 * r 0 := by
  simp [det, Matrix.det_fin_three]

/-- Collinearity, including points at infinity. -/
def Collinear (p q r : Vec) : Prop := det p q r = 0

/-- Nonzero rescaling of homogeneous vectors. For nonzero vectors this is equality
of the represented projective points. -/
def Rep (p q : Vec) : Prop := ∃ a : ℝ, a ≠ 0 ∧ p = a • q

lemma Rep.refl (p : Vec) : Rep p p := ⟨1, one_ne_zero, by simp⟩

lemma det_smul (a b c : ℝ) (p q r : Vec) :
    det (a • p) (b • q) (c • r) = a * b * c * det p q r := by
  simp only [det_formula, Pi.smul_apply, smul_eq_mul]
  ring

lemma Rep.collinear {p q r p' q' r' : Vec}
    (hp : Rep p p') (hq : Rep q q') (hr : Rep r r')
    (h : Collinear p q r) : Collinear p' q' r' := by
  rcases hp with ⟨a, ha, rfl⟩
  rcases hq with ⟨b, hb, rfl⟩
  rcases hr with ⟨c, hc, rfl⟩
  unfold Collinear at *
  rw [det_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hc)

/-- The sixteen labels retained in the reduced pattern. -/
inductive Label
  | a0 | a1 | a2 | a3 | b0 | b1 | b2 | b3
  | c1 | c2 | c3 | c4 | c5 | dm | d0 | dp
  deriving DecidableEq, Fintype

open Label

/-- Distinct projective points, not merely distinct vector representatives. -/
def Distinct {ι : Type*} (P : ι → Vec) : Prop :=
  ∀ i j, i ≠ j → P i ⨯₃ P j ≠ 0

/-- Every nonzero linear form has at most four named zeros. -/
def NoFive {ι : Type*} (P : ι → Vec) : Prop :=
  ∀ l : Vec →ₗ[ℝ] ℝ, l ≠ 0 → ∀ S : Finset ι,
    (∀ i ∈ S, l (P i) = 0) → S.card ≤ 4

/-- The eight quadruple and eight triple incidences of the reduced pattern. -/
structure Incidences (P : Label → Vec) : Prop where
  d00 : Collinear (P a0) (P b0) (P d0)
  c01 : Collinear (P a0) (P b1) (P c1)
  d01 : Collinear (P a0) (P b1) (P dm)
  c02 : Collinear (P a0) (P b2) (P c2)
  c03 : Collinear (P a0) (P b3) (P c3)
  c10 : Collinear (P a1) (P b0) (P c1)
  d10 : Collinear (P a1) (P b0) (P dp)
  c11 : Collinear (P a1) (P b1) (P c2)
  d11 : Collinear (P a1) (P b1) (P d0)
  c12 : Collinear (P a1) (P b2) (P c3)
  d12 : Collinear (P a1) (P b2) (P dm)
  c13 : Collinear (P a1) (P b3) (P c4)
  c20 : Collinear (P a2) (P b0) (P c2)
  c21 : Collinear (P a2) (P b1) (P c3)
  d21 : Collinear (P a2) (P b1) (P dp)
  c22 : Collinear (P a2) (P b2) (P c4)
  d22 : Collinear (P a2) (P b2) (P d0)
  c23 : Collinear (P a2) (P b3) (P c5)
  d23 : Collinear (P a2) (P b3) (P dm)
  c30 : Collinear (P a3) (P b0) (P c3)
  c31 : Collinear (P a3) (P b1) (P c4)
  c32 : Collinear (P a3) (P b2) (P c5)
  d32 : Collinear (P a3) (P b2) (P dp)
  d33 : Collinear (P a3) (P b3) (P d0)

/-- Exact elimination, with no exclusion of `u = 0` or `w = 0`.  Some
normalization exclusions (`t ≠ 0,1` and `t-u+1 ≠ 0`) are not needed here. -/
theorem elimination (t u w : ℝ) (hu1 : u ≠ 1) (hu2 : u ≠ 2) (htu : t ≠ u)
    (h1 : (u - 2) * (t*w-t+u^2-2*u-w+2) = 0)
    (h2 : (t-u) * (u^2-2*u+w) = 0)
    (h3 : -(u-1)*(u+w-2)*(t*w-t+u^2+u*w-3*u-w+2) = 0) :
    t = 2 ∧ u = 0 ∧ w = 0 := by
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hu2' : u - 2 ≠ 0 := sub_ne_zero.mpr hu2
  have hw : u^2 - 2*u + w = 0 :=
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr htu)
  have h1' := (mul_eq_zero.mp h1).resolve_left hu2'
  have htprod : (t-2)*(u-1)^2 = 0 := by
    linear_combination (t-1)*hw - h1'
  have ht : t = 2 := by
    have := (mul_eq_zero.mp htprod).resolve_right (pow_ne_zero 2 hu1')
    linarith
  have huprod : u * (u-1)^4 * (u-2) = 0 := by
    rw [ht] at h3
    linear_combination -h3 +
      (u^4-4*u^3+5*u^2+w*(1-u^2)-2)*hw
  have hu : u = 0 := by
    exact (mul_eq_zero.mp ((mul_eq_zero.mp huprod).resolve_right hu2')).resolve_right
      (pow_ne_zero 4 hu1')
  refine ⟨ht, hu, ?_⟩
  rw [hu] at hw
  simpa using hw

/-- Three line covectors annihilating a common nonzero vector have zero determinant. -/
lemma det_zero_of_common_kernel (l m n p : Vec) (hp : p ≠ 0)
    (hl : l ⬝ᵥ p = 0) (hm : m ⬝ᵥ p = 0) (hn : n ⬝ᵥ p = 0) :
    det l m n = 0 := by
  by_contra h
  have hi : Function.Injective (Matrix.mulVec ![l, m, n]) :=
    Matrix.mulVec_injective_iff.mpr (Matrix.linearIndependent_cols_of_det_ne_zero h)
  apply hp
  apply hi
  ext i
  fin_cases i <;> simp [Matrix.mulVec, hl, hm, hn]

/-- The coordinate covector `(-1,1,-1)`, defining `Y-X-Z=0`. -/
def finalLine : Vec →ₗ[ℝ] ℝ where
  toFun p := p 1 - p 0 - p 2
  map_add' p q := by simp; ring
  map_smul' a p := by simp; ring

lemma finalLine_ne_zero : finalLine ≠ 0 := by
  intro h
  have := congrArg (fun l : Vec →ₗ[ℝ] ℝ => l ![1,0,0]) h
  change (0 : ℝ) - 1 - 0 = 0 at this
  norm_num at this

/-- The last two intersections really lie on the final line. Their representatives
need not already have last coordinate one. -/
lemma last_intersections (p q : Vec)
    (hp1 : Collinear ![0,1,0] ![3,3,1] p)
    (hp2 : Collinear ![1,2,0] ![2,2,1] p)
    (hq1 : Collinear ![1,2,0] ![3,3,1] q)
    (hq2 : Collinear ![2,3,0] ![2,2,1] q) :
    finalLine p = 0 ∧ finalLine q = 0 := by
  simp [Collinear, det_formula] at hp1 hp2 hq1 hq2
  simp only [finalLine, LinearMap.coe_mk, AddHom.coe_mk]
  constructor <;> linarith

/-- The audit's exact normal form, stated projectively rather than fixing scales. -/
structure NormalForm (P : Label → Vec) (t u w : ℝ) : Prop where
  a0 : Rep (P Label.a0) ![1,0,0]
  a1 : Rep (P Label.a1) ![0,1,0]
  a2 : Rep (P Label.a2) ![1,t,u]
  a3 : Rep (P Label.a3) ![2-u,t-u+1,w]
  b0 : Rep (P Label.b0) ![0,0,1]
  b1 : Rep (P Label.b1) ![1,1,1]
  b2 : Rep (P Label.b2) ![2-u,t,1]
  b3 : Rep (P Label.b3) ![3-u-w,t-u+1,1]
  c1 : Rep (P Label.c1) ![0,1,1]
  c2 : Rep (P Label.c2) ![1,t,1]
  c3 : Rep (P Label.c3) ![2-u,t-u+1,1]
  dm : Rep (P Label.dm) ![2-u,1,1]
  d0 : Rep (P Label.d0) ![1,0,1]
  dp : Rep (P Label.dp) ![0,t-1,u-1]

lemma Rep.zero_form {p q : Vec} (h : Rep p q) (l : Vec →ₗ[ℝ] ℝ)
    (hq : l q = 0) : l p = 0 := by
  rcases h with ⟨a, _, rfl⟩
  simp [hq]

/-- A substantive normalized obstruction: the incidence equations force the
allowed branch `(t,u,w)=(2,0,0)`, and then all five C-points lie on `Y-X-Z=0`. -/
theorem normal_form_five_collinear (P : Label → Vec) (t u w : ℝ)
    (hN : NormalForm P t u w) (hI : Incidences P)
    (hc4 : P c4 ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ 2) (htu : t ≠ u) :
    t = 2 ∧ u = 0 ∧ w = 0 ∧
      ∀ i ∈ ({c1,c2,c3,c4,c5} : Finset Label), finalLine (P i) = 0 := by
  have h1 := hN.a3.collinear hN.b2 hN.dp hI.d32
  have h2 := hN.a2.collinear hN.b3 hN.dm hI.d23
  have h31 := hN.a1.collinear hN.b3 (Rep.refl _) hI.c13
  have h32 := hN.a2.collinear hN.b2 (Rep.refl _) hI.c22
  have h33 := hN.a3.collinear hN.b1 (Rep.refl _) hI.c31
  have h3 : det (![0,1,0] ⨯₃ ![3-u-w,t-u+1,1])
      (![1,t,u] ⨯₃ ![2-u,t,1])
      (![2-u,t-u+1,w] ⨯₃ ![1,1,1]) = 0 := by
    apply det_zero_of_common_kernel _ _ _ (P c4) hc4
    all_goals
      rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]
    · exact h31
    · exact h32
    · exact h33
  have e1 : (u-2)*(t*w-t+u^2-2*u-w+2) = 0 := by
    unfold Collinear at h1
    simp only [det_formula, Matrix.cons_val] at h1
    linear_combination -h1
  have e2 : (t-u)*(u^2-2*u+w) = 0 := by
    unfold Collinear at h2
    simp only [det_formula, Matrix.cons_val] at h2
    linear_combination h2
  have e3 : -(u-1)*(u+w-2)*(t*w-t+u^2+u*w-3*u-w+2) = 0 := by
    simp only [cross_apply, det_formula, Matrix.cons_val] at h3
    linear_combination h3
  obtain ⟨rfl, rfl, rfl⟩ := elimination t u w hu1 hu2 htu e1 e2 e3
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h4 := hN.a1.collinear hN.b3 (Rep.refl _) hI.c13
  have h4' := hN.a2.collinear hN.b2 (Rep.refl _) hI.c22
  have h5 := hN.a2.collinear hN.b3 (Rep.refl _) hI.c23
  have h5' := hN.a3.collinear hN.b2 (Rep.refl _) hI.c32
  norm_num at h4 h4' h5 h5'
  obtain ⟨hc4', hc5'⟩ := last_intersections (P c4) (P c5) h4 h4' h5 h5'
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hN.c1.zero_form finalLine (by change (1 : ℝ)-0-1 = 0; norm_num)
  · exact hN.c2.zero_form finalLine (by change (2 : ℝ)-1-1 = 0; norm_num)
  · exact hN.c3.zero_form finalLine (by change (2 : ℝ)-0+1-(2-0)-1 = 0; norm_num)
  · exact hc4'
  · exact hc5'

/-- The normalized reduced pattern cannot have no five collinear. -/
theorem normal_form_forbidden (P : Label → Vec) (t u w : ℝ)
    (hN : NormalForm P t u w) (hI : Incidences P)
    (hc4 : P c4 ≠ 0) (hu1 : u ≠ 1) (hu2 : u ≠ 2) (htu : t ≠ u)
    (h5 : NoFive P) : False := by
  have h := (normal_form_five_collinear P t u w hN hI hc4 hu1 hu2 htu).2.2.2
  have hc := h5 finalLine finalLine_ne_zero {c1,c2,c3,c4,c5} h
  have hcard : ({c1,c2,c3,c4,c5} : Finset Label).card = 5 := by decide
  rw [hcard] at hc
  omega


lemma Rep.trans {p q r : Vec} (hpq : Rep p q) (hqr : Rep q r) : Rep p r := by
  rcases hpq with ⟨a, ha, rfl⟩
  rcases hqr with ⟨b, hb, rfl⟩
  exact ⟨a*b, mul_ne_zero ha hb, by simp [smul_smul]⟩

lemma rep_of_smul {p q : Vec} (hp : p ≠ 0) (a : ℝ) (h : p = a • q) : Rep p q := by
  refine ⟨a, ?_, h⟩
  intro ha
  apply hp
  simp [ha] at h
  exact h

/-- Exact projective representatives for the last two C-points. This includes
all points at infinity during the argument: nonzeroness forces the final scale. -/
lemma last_intersection_representatives (p q : Vec) (hp : p ≠ 0) (hq : q ≠ 0)
    (hp1 : Collinear ![0,1,0] ![3,3,1] p)
    (hp2 : Collinear ![1,2,0] ![2,2,1] p)
    (hq1 : Collinear ![1,2,0] ![3,3,1] q)
    (hq2 : Collinear ![2,3,0] ![2,2,1] q) :
    Rep p ![3,4,1] ∧ Rep q ![4,5,1] := by
  simp [Collinear, det_formula, Matrix.cons_val] at hp1 hp2 hq1 hq2
  constructor
  · apply rep_of_smul hp (p 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> linarith
  · apply rep_of_smul hq (q 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> linarith

lemma Distinct.nonzero {P : Label → Vec} (hD : Distinct P) (i : Label) : P i ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Label, i ≠ j := by
    by_cases h : i = a0
    · exact ⟨a1, by simp [h]⟩
    · exact ⟨a0, h⟩
  intro hi
  have := hD i j hj
  simp [hi] at this

lemma Distinct.not_smul {P : Label → Vec} (hD : Distinct P) {i j : Label}
    (hij : i ≠ j) {q : Vec} (hq : Rep (P j) q) (a : ℝ) : P i ≠ a • q := by
  rcases hq with ⟨b, _, hq⟩
  intro hp
  have := hD i j hij
  simp [hp, hq] at this

lemma Distinct.rep_cross {P : Label → Vec} (hD : Distinct P) {i j : Label}
    (hij : i ≠ j) {p q : Vec} (hp : Rep (P i) p) (hq : Rep (P j) q) : p ⨯₃ q ≠ 0 := by
  rcases hp with ⟨a, _, hp⟩
  rcases hq with ⟨b, _, hq⟩
  intro hz
  have := hD i j hij
  simp [hp, hq, hz] at this

lemma normalize_x (p : Vec) (hp : p 0 ≠ 0) (a : ℝ) (ha : a ≠ 0) :
    ∃ y z : ℝ, Rep p ![a,y,z] := by
  refine ⟨a * p 1 / p 0, a * p 2 / p 0, p 0 / a, div_ne_zero hp ha, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> field_simp

lemma normalize_z (p : Vec) (hp : p 2 ≠ 0) :
    ∃ x y : ℝ, Rep p ![x,y,1] := by
  refine ⟨p 0 / p 2, p 1 / p 2, p 2, hp, ?_⟩
  ext i
  fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> field_simp

/-- Only the four frame representatives are specified here; no derived normal
form, parameter inequalities, or other coordinates are assumed. -/
structure Frame (P : Label → Vec) : Prop where
  a0 : Rep (P Label.a0) ![1,0,0]
  a1 : Rep (P Label.a1) ![0,1,0]
  b0 : Rep (P Label.b0) ![0,0,1]
  b1 : Rep (P Label.b1) ![1,1,1]

/-- Derivation of the normal form from a valid projective frame. All six
exceptional branches are accounted for. -/
theorem normal_form_of_frame (P : Label → Vec) (hF : Frame P)
    (hD : Distinct P) (hI : Incidences P) (h5 : NoFive P) :
    ∃ t u w : ℝ, NormalForm P t u w ∧
      t ≠ 0 ∧ t ≠ 1 ∧ t ≠ u ∧ u ≠ 1 ∧ u ≠ 2 ∧ t-u+1 ≠ 0 := by
  have hc1a := hF.a0.collinear hF.b1 (Rep.refl _) hI.c01
  have hc1b := hF.a1.collinear hF.b0 (Rep.refl _) hI.c10
  simp [Collinear, det_formula, Matrix.cons_val] at hc1a hc1b
  have hc1 : Rep (P c1) ![0,1,1] := by
    apply rep_of_smul (hD.nonzero c1) (P c1 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> linarith
  have hd0a := hF.a0.collinear hF.b0 (Rep.refl _) hI.d00
  have hd0b := hF.a1.collinear hF.b1 (Rep.refl _) hI.d11
  simp [Collinear, det_formula, Matrix.cons_val] at hd0a hd0b
  have hd0 : Rep (P d0) ![1,0,1] := by
    apply rep_of_smul (hD.nonzero d0) (P d0 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> linarith
  have hc2a := hF.a1.collinear hF.b1 (Rep.refl _) hI.c11
  simp [Collinear, det_formula, Matrix.cons_val] at hc2a
  have hc2z : P c2 2 ≠ 0 := by
    intro hz
    apply hD.not_smul (by decide : c2 ≠ a1) hF.a1 (P c2 1)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hz]
    linarith
  obtain ⟨x,t,hc2⟩ := normalize_z (P c2) hc2z
  have hct := hF.a1.collinear hF.b1 hc2 hI.c11
  have hx : x = 1 := by
    simp [Collinear, det_formula, Matrix.cons_val] at hct
    linarith
  subst x
  have ht0 : t ≠ 0 := by
    intro ht
    have h := hD.rep_cross (by decide : c2 ≠ d0) hc2 hd0
    simp [ht] at h
  have ht1 : t ≠ 1 := by
    intro ht
    have h := hD.rep_cross (by decide : c2 ≠ b1) hc2 hF.b1
    simp [ht] at h
  have ha2a := (Rep.refl _).collinear hF.b0 hc2 hI.c20
  simp [Collinear, det_formula, Matrix.cons_val] at ha2a
  have ha2x : P a2 0 ≠ 0 := by
    intro hx
    simp [hx] at ha2a
    apply hD.not_smul (by decide : a2 ≠ b0) hF.b0 (P a2 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hx]
    linarith
  obtain ⟨y,u,ha2⟩ := normalize_x (P a2) ha2x 1 one_ne_zero
  have hat := ha2.collinear hF.b0 hc2 hI.c20
  have hy : y = t := by
    simp [Collinear, det_formula, Matrix.cons_val] at hat
    linarith
  subst y
  have hu1 : u ≠ 1 := by
    intro hu
    have h := hD.rep_cross (by decide : a2 ≠ c2) ha2 hc2
    simp [hu] at h
  have hb2a := hF.a0.collinear (Rep.refl _) hc2 hI.c02
  simp [Collinear, det_formula, Matrix.cons_val] at hb2a
  have hb2z : P b2 2 ≠ 0 := by
    intro hz
    simp [hz] at hb2a
    apply hD.not_smul (by decide : b2 ≠ a0) hF.a0 (P b2 0)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hz]
    linarith
  obtain ⟨v,y,hb2⟩ := normalize_z (P b2) hb2z
  have hbt := hF.a0.collinear hb2 hc2 hI.c02
  have hy : y = t := by
    simp [Collinear, det_formula, Matrix.cons_val] at hbt
    linarith
  subst y
  have hbt := ha2.collinear hb2 hd0 hI.d22
  have hv : v = 2-u := by
    have hh : t*(u+v-2) = 0 := by
      simp [Collinear, det_formula, Matrix.cons_val] at hbt
      linear_combination -hbt
    have := (mul_eq_zero.mp hh).resolve_left ht0
    linarith
  subst v
  have hdm1 := hF.a0.collinear hF.b1 (Rep.refl _) hI.d01
  have hdm2 := hF.a1.collinear hb2 (Rep.refl _) hI.d12
  simp [Collinear, det_formula, Matrix.cons_val] at hdm1 hdm2
  have hdm : Rep (P dm) ![2-u,1,1] := by
    apply rep_of_smul (hD.nonzero dm) (P dm 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val] <;> linarith
  have hu2 : u ≠ 2 := by
    intro hu
    have h := hD.rep_cross (by decide : dm ≠ c1) hdm hc1
    simp [hu] at h
  have hdp1 := hF.a1.collinear hF.b0 (Rep.refl _) hI.d10
  have hdp2 := ha2.collinear hF.b1 (Rep.refl _) hI.d21
  simp [Collinear, det_formula, Matrix.cons_val] at hdp1 hdp2
  have hdp : Rep (P dp) ![0,t-1,u-1] := by
    apply rep_of_smul (hD.nonzero dp) (P dp 2 / (u-1))
    have hu : u-1 ≠ 0 := sub_ne_zero.mpr hu1
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val]
    · exact hdp1
    · rw [div_mul_eq_mul_div]
      apply (eq_div_iff hu).mpr
      linear_combination hdp2 - (t-u)*hdp1
    · field_simp
  have htu : t ≠ u := by
    intro ht
    have h := hD.rep_cross (by decide : dp ≠ c1) hdp hc1
    simp [ht, cross_apply, Matrix.cons_val] at h
  have hc3a := hF.a1.collinear hb2 (Rep.refl _) hI.c12
  simp [Collinear, det_formula, Matrix.cons_val] at hc3a
  have hc3z : P c3 2 ≠ 0 := by
    intro hz
    simp [hz] at hc3a
    apply hD.not_smul (by decide : c3 ≠ a1) hF.a1 (P c3 1)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hz]
    linarith
  obtain ⟨x,y,hc3⟩ := normalize_z (P c3) hc3z
  have hct := hF.a1.collinear hb2 hc3 hI.c12
  have hx : x = 2-u := by
    simp [Collinear, det_formula, Matrix.cons_val] at hct
    linarith
  subst x
  have hct := ha2.collinear hF.b1 hc3 hI.c21
  have hy : y = t-u+1 := by
    have hh : (u-1)*(y-(t-u+1)) = 0 := by
      simp [Collinear, det_formula, Matrix.cons_val] at hct
      linear_combination hct
    have := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hu1)
    linarith
  subst y
  have ha3a := (Rep.refl _).collinear hF.b0 hc3 hI.c30
  simp [Collinear, det_formula, Matrix.cons_val] at ha3a
  have ha3x : P a3 0 ≠ 0 := by
    intro hx
    have hy : P a3 1 = 0 := by
      have hh : (2-u)*P a3 1 = 0 := by linear_combination ha3a + (t-u+1)*hx
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hu2))
    apply hD.not_smul (by decide : a3 ≠ b0) hF.b0 (P a3 2)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hx, hy]
  obtain ⟨y,w,ha3⟩ := normalize_x (P a3) ha3x (2-u) (sub_ne_zero.mpr (Ne.symm hu2))
  have hat := ha3.collinear hF.b0 hc3 hI.c30
  have hy : y = t-u+1 := by
    have hh : (2-u)*(y-(t-u+1)) = 0 := by
      simp [Collinear, det_formula, Matrix.cons_val] at hat
      linear_combination hat
    have := (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (Ne.symm hu2))
    linarith
  subst y
  have hs : t-u+1 ≠ 0 := by
    intro hs
    let l : Vec →ₗ[ℝ] ℝ := LinearMap.proj 1
    have hl : l ≠ 0 := by
      intro hh
      have hh' := congrArg (fun f : Vec →ₗ[ℝ] ℝ => f ![0,1,0]) hh
      change (1 : ℝ) = 0 at hh'
      norm_num at hh'
    have hc := h5 l hl {a0,b0,d0,c3,a3} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · exact hF.a0.zero_form l rfl
      · exact hF.b0.zero_form l rfl
      · exact hd0.zero_form l rfl
      · exact hc3.zero_form l hs
      · exact ha3.zero_form l hs)
    have hc' : ({a0,b0,d0,c3,a3} : Finset Label).card = 5 := by decide
    rw [hc'] at hc
    omega
  have hb3a := hF.a0.collinear (Rep.refl _) hc3 hI.c03
  simp [Collinear, det_formula, Matrix.cons_val] at hb3a
  have hb3z : P b3 2 ≠ 0 := by
    intro hz
    simp [hz] at hb3a
    apply hD.not_smul (by decide : b3 ≠ a0) hF.a0 (P b3 0)
    ext i
    fin_cases i <;> simp [Pi.smul_apply, Matrix.cons_val, hz]
    linarith
  obtain ⟨r,y,hb3⟩ := normalize_z (P b3) hb3z
  have hbt := hF.a0.collinear hb3 hc3 hI.c03
  have hy : y = t-u+1 := by
    simp [Collinear, det_formula, Matrix.cons_val] at hbt
    linarith
  subst y
  have hbt := ha3.collinear hb3 hd0 hI.d33
  have hr : r = 3-u-w := by
    have hh : (t-u+1)*(r+u+w-3) = 0 := by
      simp [Collinear, det_formula, Matrix.cons_val] at hbt
      linear_combination -hbt
    have := (mul_eq_zero.mp hh).resolve_left hs
    linarith
  subst r
  exact ⟨t,u,w,⟨hF.a0,hF.a1,ha2,ha3,hF.b0,hF.b1,hb2,hb3,hc1,hc2,hc3,hdm,hd0,hdp⟩,
    ht0,ht1,htu,hu1,hu2,hs⟩

/-- An obstruction with only the projective frame fixed, not the derived normal form. -/
theorem framed_forbidden (P : Label → Vec) (hF : Frame P)
    (hD : Distinct P) (hI : Incidences P) (h5 : NoFive P) : False := by
  obtain ⟨t,u,w,hN,_,_,htu,hu1,hu2,_⟩ := normal_form_of_frame P hF hD hI h5
  exact normal_form_forbidden P t u w hN hI (hD.nonzero c4) hu1 hu2 htu h5


lemma det_cycle (p q r : Vec) : det p q r = det q r p := by
  simp only [det_formula]
  ring

lemma det_swap (p q r : Vec) : det p q r = - det q p r := by
  simp only [det_formula]
  ring

@[simp] lemma det_same12 (p q : Vec) : det p p q = 0 := by
  simp only [det_formula]
  ring

@[simp] lemma det_same13 (p q : Vec) : det p q p = 0 := by
  simp only [det_formula]
  ring

@[simp] lemma det_same23 (p q : Vec) : det p q q = 0 := by
  simp only [det_formula]
  ring

/-- Collinearity is preserved by any linear map, hence by a projective change of frame. -/
lemma Collinear.map {p q r : Vec} (h : Collinear p q r) (f : Vec →ₗ[ℝ] Vec) :
    Collinear (f p) (f q) (f r) := by
  have he : Matrix.of ![f p,f q,f r] = Matrix.of ![p,q,r] * (LinearMap.toMatrix' f)ᵀ := by
    rw [← LinearMap.toMatrix'_mulVec f p, ← LinearMap.toMatrix'_mulVec f q,
      ← LinearMap.toMatrix'_mulVec f r]
    ext i j
    fin_cases i <;>
      simp only [Fin.reduceFinMk, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.cons_val, mul_comm]
  change Matrix.det (Matrix.of ![f p,f q,f r]) = 0
  rw [he, Matrix.det_mul]
  change det p q r * _ = 0
  rw [h, zero_mul]

lemma Distinct.map {P : Label → Vec} (hD : Distinct P) (e : Vec ≃ₗ[ℝ] Vec) :
    Distinct (fun i => e (P i)) := by
  intro i j hij
  apply crossProduct_ne_zero_iff_linearIndependent.mpr
  have hni : e (P i) ≠ 0 := fun h => hD.nonzero i (e.map_eq_zero_iff.mp h)
  apply (LinearIndependent.pair_iff' hni).mpr
  intro a h
  apply hD.not_smul (Ne.symm hij) (Rep.refl _) a
  apply e.injective
  simpa using h.symm

lemma NoFive.map {P : Label → Vec} (h5 : NoFive P) (e : Vec ≃ₗ[ℝ] Vec) :
    NoFive (fun i => e (P i)) := by
  intro l hl S hS
  have hl' : l.comp e.toLinearMap ≠ 0 := by
    intro hh
    apply hl
    apply LinearMap.ext
    intro v
    obtain ⟨p,rfl⟩ := e.surjective v
    exact congrArg (fun f : Vec →ₗ[ℝ] ℝ => f p) hh
  exact h5 (l.comp e.toLinearMap) hl' S hS

lemma Incidences.map {P : Label → Vec} (hI : Incidences P) (f : Vec →ₗ[ℝ] Vec) :
    Incidences (fun i => f (P i)) := by
  constructor
  · exact hI.d00.map f
  · exact hI.c01.map f
  · exact hI.d01.map f
  · exact hI.c02.map f
  · exact hI.c03.map f
  · exact hI.c10.map f
  · exact hI.d10.map f
  · exact hI.c11.map f
  · exact hI.d11.map f
  · exact hI.c12.map f
  · exact hI.d12.map f
  · exact hI.c13.map f
  · exact hI.c20.map f
  · exact hI.c21.map f
  · exact hI.d21.map f
  · exact hI.c22.map f
  · exact hI.d22.map f
  · exact hI.c23.map f
  · exact hI.d23.map f
  · exact hI.c30.map f
  · exact hI.c31.map f
  · exact hI.c32.map f
  · exact hI.d32.map f
  · exact hI.d33.map f

/-- Cramer's three coordinate numerators, without division. -/
def coordinates (a b c : Vec) : Vec →ₗ[ℝ] Vec where
  toFun p := ![det p b c, det a p c, det a b p]
  map_add' p q := by
    ext i
    fin_cases i <;> simp [det_formula, Matrix.cons_val] <;> ring
  map_smul' k p := by
    ext i
    fin_cases i <;> simp [det_formula, Matrix.cons_val] <;> ring

lemma coordinates_identity (a b c p : Vec) :
    (coordinates a b c p) 0 • a + (coordinates a b c p) 1 • b +
      (coordinates a b c p) 2 • c = det a b c • p := by
  ext i
  fin_cases i <;> simp [coordinates, det_formula, Matrix.cons_val] <;> ring

lemma coordinates_injective (a b c : Vec) (h : det a b c ≠ 0) :
    Function.Injective (coordinates a b c) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro p hp
  have he := coordinates_identity a b c p
  rw [hp] at he
  simp only [Pi.zero_apply, zero_smul, add_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left h

lemma coordinates_a (a b c : Vec) : coordinates a b c a = ![det a b c,0,0] := by
  simp [coordinates]

lemma coordinates_b (a b c : Vec) : coordinates a b c b = ![0,det a b c,0] := by
  simp [coordinates]

lemma coordinates_c (a b c : Vec) : coordinates a b c c = ![0,0,det a b c] := by
  simp [coordinates]

/-- Coordinatewise division is linear, including at points at infinity. -/
noncomputable def divideCoordinates (v : Vec) : Vec →ₗ[ℝ] Vec where
  toFun p i := p i / v i
  map_add' p q := by ext i; simp [add_div]
  map_smul' k p := by ext i; simp [mul_div_assoc]

lemma divideCoordinates_injective (v : Vec) (hv : ∀ i, v i ≠ 0) :
    Function.Injective (divideCoordinates v) := by
  intro p q h
  ext i
  have hh := congrArg (fun x : Vec => x i * v i) h
  simpa [divideCoordinates, hv i] using hh

/-- Elementary projective frame normalization. The four determinant conditions
are precisely noncollinearity of the four triples in the frame. -/
theorem normalize_frame (P : Label → Vec)
    (h0 : det (P a0) (P a1) (P b0) ≠ 0)
    (h1 : det (P b1) (P a1) (P b0) ≠ 0)
    (h2 : det (P a0) (P b1) (P b0) ≠ 0)
    (h3 : det (P a0) (P a1) (P b1) ≠ 0) :
    ∃ e : Vec ≃ₗ[ℝ] Vec, Frame (fun i => e (P i)) := by
  let c := coordinates (P a0) (P a1) (P b0)
  let v := c (P b1)
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  let f := (divideCoordinates v).comp c
  have hf : Function.Injective f :=
    (divideCoordinates_injective v hv).comp (coordinates_injective _ _ _ h0)
  let e : Vec ≃ₗ[ℝ] Vec := LinearEquiv.ofInjectiveEndo f hf
  refine ⟨e, ?_⟩
  have hea : e (P a0) = divideCoordinates v ![det (P a0) (P a1) (P b0),0,0] := by
    change divideCoordinates v (c (P a0)) = _
    rw [show c (P a0) = _ from coordinates_a _ _ _]
  have heb : e (P a1) = divideCoordinates v ![0,det (P a0) (P a1) (P b0),0] := by
    change divideCoordinates v (c (P a1)) = _
    rw [show c (P a1) = _ from coordinates_b _ _ _]
  have hec : e (P b0) = divideCoordinates v ![0,0,det (P a0) (P a1) (P b0)] := by
    change divideCoordinates v (c (P b0)) = _
    rw [show c (P b0) = _ from coordinates_c _ _ _]
  constructor
  · refine ⟨det (P a0) (P a1) (P b0) / v 0, div_ne_zero h0 (hv 0), ?_⟩
    rw [hea]
    ext i
    fin_cases i <;> simp [divideCoordinates, Matrix.cons_val]
  · refine ⟨det (P a0) (P a1) (P b0) / v 1, div_ne_zero h0 (hv 1), ?_⟩
    rw [heb]
    ext i
    fin_cases i <;> simp [divideCoordinates, Matrix.cons_val]
  · refine ⟨det (P a0) (P a1) (P b0) / v 2, div_ne_zero h0 (hv 2), ?_⟩
    rw [hec]
    ext i
    fin_cases i <;> simp [divideCoordinates, Matrix.cons_val]
  · refine ⟨1, one_ne_zero, ?_⟩
    change divideCoordinates v v = _
    ext i
    fin_cases i <;> simp [divideCoordinates, Matrix.cons_val, hv]


/-- The nonzero covector of the join of two projectively distinct points. -/
def join (p q : Vec) : Vec →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ (p ⨯₃ q)

lemma join_apply (p q r : Vec) : join p q r = det p q r := by
  change (p ⨯₃ q) ⬝ᵥ r = det p q r
  rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]
  rfl

lemma join_ne_zero {p q : Vec} (hpq : p ⨯₃ q ≠ 0) : join p q ≠ 0 := by
  intro h
  apply hpq
  ext i
  have hh := congrArg (fun f : Vec →ₗ[ℝ] ℝ => f (Pi.single i 1)) h
  change (p ⨯₃ q) ⬝ᵥ Pi.single i 1 = 0 at hh
  simpa using hh

lemma extra_point_not_collinear (P : Label → Vec) (hD : Distinct P) (h5 : NoFive P)
    (i j k l m : Label) (hij : i ≠ j)
    (hcard : ({i,j,k,l,m} : Finset Label).card = 5)
    (hk : Collinear (P i) (P j) (P k))
    (hl : Collinear (P i) (P j) (P l)) : det (P i) (P j) (P m) ≠ 0 := by
  intro hm
  have hc := h5 (join (P i) (P j)) (join_ne_zero (hD i j hij)) {i,j,k,l,m} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [join_apply]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact det_same13 _ _
    · exact det_same23 _ _
    · exact hk
    · exact hl
    · exact hm)
  rw [hcard] at hc
  omega

/-- The four frame triples are noncollinear as a consequence of just the two
retained quadruples and the no-five hypothesis. -/
theorem frame_nondegenerate (P : Label → Vec) (hD : Distinct P)
    (hI : Incidences P) (h5 : NoFive P) :
    det (P a0) (P a1) (P b0) ≠ 0 ∧
    det (P b1) (P a1) (P b0) ≠ 0 ∧
    det (P a0) (P b1) (P b0) ≠ 0 ∧
    det (P a0) (P a1) (P b1) ≠ 0 := by
  have h0 := extra_point_not_collinear P hD h5 a1 b0 c1 dp a0
    (by decide) (by decide) hI.c10 hI.d10
  have h1 := extra_point_not_collinear P hD h5 a1 b0 c1 dp b1
    (by decide) (by decide) hI.c10 hI.d10
  have h2 := extra_point_not_collinear P hD h5 a0 b1 c1 dm b0
    (by decide) (by decide) hI.c01 hI.d01
  have h3 := extra_point_not_collinear P hD h5 a0 b1 c1 dm a1
    (by decide) (by decide) hI.c01 hI.d01
  refine ⟨?_, ?_, h2, ?_⟩
  · rwa [det_cycle]
  · rwa [det_cycle]
  · intro h
    apply h3
    calc
      det (P a0) (P b1) (P a1) = -det (P a0) (P a1) (P b1) := by
        simp only [det_formula]
        ring
      _ = 0 := by rw [h, neg_zero]

/-- **The geometric sixteen-point obstruction.** No coordinate normalization is
assumed. Distinctness means nonproportional homogeneous vectors; `NoFive` says
that a nonzero real linear form vanishes on at most four named points.

Only the reduced pattern's 24 determinant incidences are used. -/
theorem reduced_web_forbidden (P : Label → Vec)
    (hD : Distinct P) (hI : Incidences P) (h5 : NoFive P) : False := by
  obtain ⟨h0,h1,h2,h3⟩ := frame_nondegenerate P hD hI h5
  obtain ⟨e,hF⟩ := normalize_frame P h0 h1 h2 h3
  exact framed_forbidden (fun i => e (P i)) hF (hD.map e)
    (hI.map e.toLinearMap) (h5.map e)

/-- The twenty-two labels of the full square web. `d 0,...,d 6` stand for
`D_{-3},...,D_3`. -/
inductive FullLabel
  | a (i : Fin 4) | b (j : Fin 4) | c (k : Fin 7) | d (k : Fin 7)
  deriving DecidableEq, Fintype

/-- The sum index `i+j`. -/
def sumIndex (i j : Fin 4) : Fin 7 := ⟨i.val+j.val, by omega⟩

/-- The shifted difference index `i-j+3`; natural subtraction is harmless
because `j ≤ 3`. -/
def differenceIndex (i j : Fin 4) : Fin 7 := ⟨i.val+(3-j.val), by omega⟩

/-- The stored difference index really is the integer difference shifted by three. -/
lemma differenceIndex_int (i j : Fin 4) :
    ((differenceIndex i j).val : ℤ) = (i.val : ℤ) - (j.val : ℤ) + 3 := by
  unfold differenceIndex
  dsimp
  omega

/-- All sixteen prescribed quadruples, as two determinant equations per cell. -/
structure FullIncidences (P : FullLabel → Vec) : Prop where
  sum : ∀ i j : Fin 4, Collinear (P (.a i)) (P (.b j)) (P (.c (sumIndex i j)))
  diff : ∀ i j : Fin 4, Collinear (P (.a i)) (P (.b j)) (P (.d (differenceIndex i j)))

/-- Inclusion of the retained sixteen labels in the full web. -/
def includeLabel : Label → FullLabel
  | a0 => .a 0 | a1 => .a 1 | a2 => .a 2 | a3 => .a 3
  | b0 => .b 0 | b1 => .b 1 | b2 => .b 2 | b3 => .b 3
  | c1 => .c 1 | c2 => .c 2 | c3 => .c 3 | c4 => .c 4 | c5 => .c 5
  | dm => .d 2 | d0 => .d 3 | dp => .d 4

lemma includeLabel_injective : Function.Injective includeLabel := by decide

lemma Distinct.restrict {ι κ : Type*} {P : ι → Vec} (hD : Distinct P)
    (f : κ → ι) (hf : Function.Injective f) : Distinct (P ∘ f) := by
  intro i j hij
  exact hD (f i) (f j) (fun h => hij (hf h))

lemma NoFive.restrict {ι κ : Type*} {P : ι → Vec} (h5 : NoFive P)
    (f : κ → ι) (hf : Function.Injective f) : NoFive (P ∘ f) := by
  classical
  intro l hl S hS
  have hc := h5 l hl (S.image f) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact hS j hj)
  rwa [Finset.card_image_of_injective S hf] at hc

lemma FullIncidences.restrict {P : FullLabel → Vec} (hI : FullIncidences P) :
    Incidences (P ∘ includeLabel) := by
  constructor
  · exact hI.diff 0 0
  · exact hI.sum 0 1
  · exact hI.diff 0 1
  · exact hI.sum 0 2
  · exact hI.sum 0 3
  · exact hI.sum 1 0
  · exact hI.diff 1 0
  · exact hI.sum 1 1
  · exact hI.diff 1 1
  · exact hI.sum 1 2
  · exact hI.diff 1 2
  · exact hI.sum 1 3
  · exact hI.sum 2 0
  · exact hI.sum 2 1
  · exact hI.diff 2 1
  · exact hI.sum 2 2
  · exact hI.diff 2 2
  · exact hI.sum 2 3
  · exact hI.diff 2 3
  · exact hI.sum 3 0
  · exact hI.sum 3 1
  · exact hI.sum 3 2
  · exact hI.diff 3 2
  · exact hI.diff 3 3

/-- **The full side-four sum/difference web is forbidden** under the no-five
hypothesis. This is a finite geometric auxiliary theorem, with no density or
extraction hypothesis and no claim about the original extremal conjecture. -/
theorem side_four_web_forbidden (P : FullLabel → Vec)
    (hD : Distinct P) (hI : FullIncidences P) (h5 : NoFive P) : False := by
  exact reduced_web_forbidden (P ∘ includeLabel)
    (hD.restrict includeLabel includeLabel_injective) hI.restrict
    (h5.restrict includeLabel includeLabel_injective)

/-- For a finite label set, `NoFive` is exactly the bound on the number of named
zeros of each nonzero linear form. -/
theorem noFive_iff_card {ι : Type*} [Fintype ι] (P : ι → Vec) :
    NoFive P ↔ ∀ l : Vec →ₗ[ℝ] ℝ, l ≠ 0 →
      (Finset.univ.filter (fun i => l (P i) = 0)).card ≤ 4 := by
  classical
  constructor
  · intro h l hl
    exact h l hl _ (by intro i hi; exact (Finset.mem_filter.mp hi).2)
  · intro h l hl S hS
    apply le_trans (Finset.card_le_card ?_) (h l hl)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS i hi⟩

/-- Positive form of the full obstruction: an actual nonzero line covector
vanishes on at least five of the twenty-two distinct projective points. -/
theorem side_four_web_has_five (P : FullLabel → Vec)
    (hD : Distinct P) (hI : FullIncidences P) :
    ∃ l : Vec →ₗ[ℝ] ℝ, l ≠ 0 ∧
      5 ≤ (Finset.univ.filter (fun i => l (P i) = 0)).card := by
  classical
  by_contra h
  push Not at h
  apply side_four_web_forbidden P hD hI
  apply (noFive_iff_card P).mpr
  intro l hl
  exact Nat.le_of_lt_succ (h l hl)

end WebObstruction
