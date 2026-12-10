import FormalConjecturesUtil

/-! # Orthogonal projections between oriented two-planes in four-space

The six Plücker coordinates split into two unit three-vectors.  Their dot
products determine whether the projection is a similarity, its determinant,
and (for a common coordinate) its similarity ratio.  We use ordinary real
coordinates, so the projection matrix acts on unit-circle parametrizations.
-/

namespace Erdos1083.Hopf4

open Matrix
abbrev V (n : ℕ) := Fin n → ℝ

/-- Orthonormal parametrization of a great circle of the unit 3-sphere. -/
structure Frame where
  a : V 4
  b : V 4
  aa : a ⬝ᵥ a = 1
  bb : b ⬝ᵥ b = 1
  ab : a ⬝ᵥ b = 0

@[simp] theorem Frame.ba (F : Frame) : F.b ⬝ᵥ F.a = 0 := by
  rw [dotProduct_comm, F.ab]

/-- Coordinates of a decomposable 2-form in the order 01 02 03 12 13 23. -/
def wedge (a b : V 4) : V 6 :=
  ![a 0*b 1-a 1*b 0, a 0*b 2-a 2*b 0, a 0*b 3-a 3*b 0,
    a 1*b 2-a 2*b 1, a 1*b 3-a 3*b 1, a 2*b 3-a 3*b 2]

def Frame.pl (F : Frame) : V 6 := wedge F.a F.b

def plus (w : V 6) : V 3 := ![w 0+w 5,w 1-w 4,w 2+w 3]
def minus (w : V 6) : V 3 := ![w 0-w 5,w 1+w 4,w 2-w 3]
def dual (w : V 6) : V 6 := ![w 5,-w 4,w 3,w 2,-w 1,w 0]

def Frame.u (F : Frame) := plus F.pl
def Frame.v (F : Frame) := minus F.pl

/-- The cross Gram matrix between two frames. -/
def proj (F G : Frame) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![F.a ⬝ᵥ G.a, F.a ⬝ᵥ G.b; F.b ⬝ᵥ G.a, F.b ⬝ᵥ G.b]

lemma wedge_dot (a b c d : V 4) : wedge a b ⬝ᵥ wedge c d =
    (a ⬝ᵥ c)*(b ⬝ᵥ d) - (a ⬝ᵥ d)*(b ⬝ᵥ c) := by
  simp [wedge, dotProduct, Fin.sum_univ_succ]
  ring

lemma wedge_dual_self (a b : V 4) : wedge a b ⬝ᵥ dual (wedge a b) = 0 := by
  simp [wedge, dual, dotProduct, Fin.sum_univ_succ]
  ring

lemma plus_dot (x y : V 6) : plus x ⬝ᵥ plus y = x ⬝ᵥ y + x ⬝ᵥ dual y := by
  simp [dotProduct,plus,dual,Fin.sum_univ_succ]
  ring

lemma minus_dot (x y : V 6) : minus x ⬝ᵥ minus y = x ⬝ᵥ y - x ⬝ᵥ dual y := by
  simp [dotProduct,minus,dual,Fin.sum_univ_succ]
  ring

@[simp] lemma Frame.pl_dot_self (F : Frame) : F.pl ⬝ᵥ F.pl = 1 := by
  rw [Frame.pl, wedge_dot, F.aa, F.bb, F.ab, F.ba]
  norm_num

@[simp] lemma Frame.u_dot_self (F : Frame) : F.u ⬝ᵥ F.u = 1 := by
  rw [Frame.u, plus_dot, F.pl_dot_self, Frame.pl, wedge_dual_self,add_zero]

@[simp] lemma Frame.v_dot_self (F : Frame) : F.v ⬝ᵥ F.v = 1 := by
  rw [Frame.v, minus_dot, F.pl_dot_self, Frame.pl, wedge_dual_self,sub_zero]

lemma pl_dot_eq_det (F G : Frame) : F.pl ⬝ᵥ G.pl = (proj F G).det := by
  simp [proj, Frame.pl, wedge_dot]

lemma poles_sum (F G : Frame) : F.u ⬝ᵥ G.u + F.v ⬝ᵥ G.v = 2*(proj F G).det := by
  rw [Frame.u, Frame.u, plus_dot, Frame.v, Frame.v, minus_dot, ← pl_dot_eq_det]
  ring

/- Interior, control determinant signs by working with the stacked frame matrix. -/
def rows (a b c d : V 4) : Matrix (Fin 4) (Fin 4) ℝ := ![a,b,c,d]

lemma wedge_dual_dot_eq_det (a b c d : V 4) : wedge a b ⬝ᵥ dual (wedge c d) =
    (rows a b c d).det := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,rows,wedge,dual,dotProduct]
  ring!

/-- Squared norm of a determinant of four unit vectors in two orthogonal pairs. -/
lemma gram_complement (F G : Frame) :
    (F.pl ⬝ᵥ dual G.pl)^2 = 1 - ((proj F G 0 0)^2 + (proj F G 0 1)^2 +
        (proj F G 1 0)^2 + (proj F G 1 1)^2) + (proj F G).det^2 := by
  let M := rows F.a F.b G.a G.b
  let a := F.a ⬝ᵥ G.a
  let b := F.a ⬝ᵥ G.b
  let c := F.b ⬝ᵥ G.a
  let d := F.b ⬝ᵥ G.b
  have gram : M * M.transpose = !![1,0,a,b;0,1,c,d;a,c,1,0;b,d,0,1] := by
    ext i j
    change M i ⬝ᵥ M j = _
    fin_cases i <;> fin_cases j <;> first | rfl | exact F.aa | exact F.bb | exact F.ab | exact F.ba | exact G.aa | exact G.bb | exact G.ab | exact G.ba | apply dotProduct_comm
  change (wedge F.a F.b ⬝ᵥ dual (wedge G.a G.b))^2 = _
  rw [wedge_dual_dot_eq_det]
  rw [Matrix.det_fin_two]
  change M.det^2 = 1-(a^2+b^2+c^2+d^2)+(a*d-b*c)^2
  rw [sq]
  calc
    M.det * M.det = (M*M.transpose).det := by rw [Matrix.det_mul, Matrix.det_transpose]
    _ = _ := by
      rw [gram, Matrix.det_succ_row_zero]
      have hv : (2 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := rfl
      have hw : (3 : Fin 4).succAbove (2 : Fin 3) = (2 : Fin 4) := rfl
      simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, hv, hw]
      ring!

/-- Vanishing of a factor `(1-u·u')(1-v·v')` specifies a common positive Hopf pole. -/
lemma poles_minus (F G : Frame) : (1-F.u ⬝ᵥ G.u) * (1-F.v ⬝ᵥ G.v) =
    ((proj F G 0 0) - (proj F G 1 1))^2 + ((proj F G 0 1) + (proj F G 1 0))^2 := by
  simp only [Frame.u,Frame.v,plus_dot,minus_dot,pl_dot_eq_det]
  have h := gram_complement F G
  rw [Matrix.det_fin_two] at h ⊢
  nlinarith only [h]

lemma poles_plus (F G : Frame) : (1+F.u ⬝ᵥ G.u) * (1+F.v ⬝ᵥ G.v) =
    ((proj F G 0 0) + (proj F G 1 1))^2 + ((proj F G 0 1) - (proj F G 1 0))^2 := by
  simp only [Frame.u,Frame.v,plus_dot,minus_dot,pl_dot_eq_det]
  have h := gram_complement F G
  rw [Matrix.det_fin_two] at h ⊢
  nlinarith only [h]

/-- The two row vectors are perpendicular and have equal lengths:
precisely the real `2 × 2` scalar similarities (including the zero map). -/
def Similar (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M 0 0 ^2 + M 0 1 ^2 = M 1 0 ^2 + M 1 1 ^2 ∧ M 0 0*M 1 0 + M 0 1*M 1 1 = 0

/-- Equality up to the antipodal involution. -/
def SamePole {n : ℕ} (x y : V n) : Prop := x = y ∨ x = -y

lemma unit_dot_one_iff {n : ℕ} {x y : V n} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ y = 1 ↔ x = y := by
  refine ⟨fun h ↦ sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_), ?_⟩
  · rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x, hx, hy, h]
    norm_num
  · rintro rfl
    exact hx

lemma unit_dot_neg_one_iff {n : ℕ} {x y : V n} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    x ⬝ᵥ y = -1 ↔ x = -y := by
  have h := @unit_dot_one_iff n x (-y) hx (by simpa only [neg_dotProduct_neg] using hy)
  simpa only [dotProduct_neg,neg_eq_iff_eq_neg] using h

lemma similar_iff_zero (M : Matrix (Fin 2) (Fin 2) ℝ) : Similar M ↔
    ((M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2 = 0 ∨ (M 0 0+M 1 1)^2 + (M 0 1-M 1 0)^2 = 0) := by
  rw [← mul_eq_zero]
  have h : ((M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2) * ((M 0 0+M 1 1)^2 + (M 0 1-M 1 0)^2) =
      ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))^2 + 4*(M 0 0*M 1 0+M 0 1*M 1 1)^2 := by ring
  rw [h]
  constructor
  · rintro ⟨hr,hs⟩
    simp only [hr, hs, sub_self,zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  · intro h
    constructor
    · nlinarith only [h, sq_nonneg (M 0 0*M 1 0+M 0 1*M 1 1),
        sq_nonneg ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))]
    · nlinarith only [h, sq_nonneg ((M 0 0^2+M 0 1^2)-(M 1 0^2+M 1 1^2))]

/-- Two great-circle frames project to one another by a scalar similarity
iff their planes belong to a common (left or right) Hopf fibration. -/
theorem similar_iff_shared_pole (F G : Frame) : Similar (proj F G) ↔
    SamePole F.u G.u ∨ SamePole F.v G.v := by
  rw [similar_iff_zero, ← poles_minus, ← poles_plus, mul_eq_zero, mul_eq_zero]
  have u1 := unit_dot_one_iff F.u_dot_self G.u_dot_self
  have v1 := unit_dot_one_iff F.v_dot_self G.v_dot_self
  have u2 := unit_dot_neg_one_iff F.u_dot_self G.u_dot_self
  have v2 := unit_dot_neg_one_iff F.v_dot_self G.v_dot_self
  simp only [SamePole]
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl (u1.mp (by linarith)))
    · exact Or.inr (Or.inl (v1.mp (by linarith)))
    · exact Or.inl (Or.inr (u2.mp (by linarith)))
    · exact Or.inr (Or.inr (v2.mp (by linarith)))
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl (by rw [u1.mpr h]; ring))
    · exact Or.inr (Or.inl (by rw [u2.mpr h]; ring))
    · exact Or.inl (Or.inr (by rw [v1.mpr h]; ring))
    · exact Or.inr (Or.inr (by rw [v2.mpr h]; ring))

private lemma normsq_of_direct (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h : (M 0 0-M 1 1)^2 + (M 0 1+M 1 0)^2 = 0) (t : V 2) :
    (M *ᵥ t) ⬝ᵥ (M *ᵥ t) = M.det * (t ⬝ᵥ t) := by
  have h₁ : M 0 0 = M 1 1 := by nlinarith [sq_nonneg (M 0 1+M 1 0)]
  have h₂ : M 0 1 = -(M 1 0) := by nlinarith [sq_nonneg (M 0 0-M 1 1)]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two, h₁, h₂]
  ring

/-- The squared projection ratio in a fixed Hopf line family. -/
theorem projected_sq_of_shared_left (F G : Frame) (h : F.u = G.u) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + F.v ⬝ᵥ G.v)/2) * (t ⬝ᵥ t) := by
  have a := poles_minus F G
  rw [h, G.u_dot_self] at a
  have b := poles_sum F G
  rw [h,G.u_dot_self] at b
  rw [normsq_of_direct (proj F G) (by simpa only [sub_self,zero_mul] using a.symm) t]
  congr 1
  linarith

theorem projected_sq_of_shared_right (F G : Frame) (h : F.v = G.v) (t : V 2) :
    (proj F G *ᵥ t) ⬝ᵥ (proj F G *ᵥ t) = ((1 + F.u ⬝ᵥ G.u)/2) * (t ⬝ᵥ t) := by
  have a := poles_minus F G
  rw [h, G.v_dot_self] at a
  have b := poles_sum F G
  rw [h,G.v_dot_self] at b
  rw [normsq_of_direct (proj F G) (by simpa only [sub_self,mul_zero] using a.symm) t]
  congr 1
  linarith

/-- Conversion between plane coordinates and their ambient realization. -/
def Frame.point (F : Frame) (t : V 2) : V 4 := t 0 • F.a + t 1 • F.b
def Frame.coords (F : Frame) (x : V 4) : V 2 := ![F.a ⬝ᵥ x,F.b ⬝ᵥ x]

theorem coords_point (F G : Frame) (t : V 2) :
    F.coords (G.point t) = proj F G *ᵥ t := by
  ext i
  fin_cases i <;> simp [Frame.coords,Frame.point,proj,Matrix.mulVec,Fin.sum_univ_succ,dotProduct] <;> ring

@[simp] theorem coords_point_self (F : Frame) (t : V 2) :
    F.coords (F.point t) = t := by
  rw [coords_point]
  have hs : proj F F = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact F.aa | exact F.bb | exact F.ab | exact F.ba
  rw [hs, Matrix.one_mulVec]

theorem Frame.point_injective (F : Frame) : Function.Injective F.point :=
  Function.LeftInverse.injective (fun _ => coords_point_self F _)

theorem dot_point_left (F : Frame) (t : V 2) (x : V 4) :
    (F.point t) ⬝ᵥ x = t ⬝ᵥ F.coords x := by
  rw [Frame.point,add_dotProduct,smul_dotProduct,smul_dotProduct]
  change t 0 * (F.a ⬝ᵥ x) + t 1 * (F.b ⬝ᵥ x) = t ⬝ᵥ F.coords x
  rw [Frame.coords,show t ⬝ᵥ ![F.a ⬝ᵥ x,F.b ⬝ᵥ x] = t 0*(F.a ⬝ᵥ x)+t 1*(F.b ⬝ᵥ x) by
    rw [dotProduct, Fin.sum_univ_two]; rfl]

theorem point_dot_point (F G : Frame) (t s : V 2) :
    F.point t ⬝ᵥ G.point s = t ⬝ᵥ (proj F G *ᵥ s) := by rw [dot_point_left,coords_point]

@[simp] theorem point_dot_point_self (F : Frame) (t s : V 2) :
    F.point t ⬝ᵥ F.point s = t ⬝ᵥ s := by rw [dot_point_left,coords_point_self]

/-- Opposite orientation on the same circle. -/
def Frame.flip (F : Frame) : Frame := ⟨F.b,F.a,F.bb,F.aa,F.ba⟩

lemma wedge_swap (a b : V 4) : wedge b a = -wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

@[simp] lemma Frame.u_flip (F : Frame) : F.flip.u = -F.u := by
  ext i; fin_cases i <;> simp [Frame.flip,Frame.u,Frame.pl,wedge_swap F.a F.b,plus] <;> ring

@[simp] lemma Frame.v_flip (F : Frame) : F.flip.v = -F.v := by
  ext i; fin_cases i <;> simp [Frame.flip,Frame.v,Frame.pl,wedge_swap F.a F.b,minus] <;> ring

lemma Frame.point_flip (F : Frame) (s t : ℝ) : F.flip.point ![s,t] = F.point ![t,s] := by
  simp [Frame.point,Frame.flip,add_comm]

/-- `coords` of a genuine two-dimensional subspace agree with our dot product. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
lemma inner_eq_dot {n} (x y : E n) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

noncomputable def Frame.ofBasis (S : Submodule ℝ (E 4)) (B : OrthonormalBasis (Fin 2) ℝ S) : Frame where
  a := ((B 0 : S) : E 4).ofLp
  b := ((B 1 : S) : E 4).ofLp
  aa := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 0 0
  bb := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 1 1
  ab := by
    rw [← inner_eq_dot]
    exact (orthonormal_iff_ite.mp B.orthonormal) 0 1

noncomputable def Frame.ofPlane (S : Submodule ℝ (E 4)) (h : Module.finrank ℝ S = 2) : Frame :=
  Frame.ofBasis S ((stdOrthonormalBasis ℝ S).reindex (finCongr h))

theorem point_ofBasis_repr (S : Submodule ℝ (E 4)) (B : OrthonormalBasis (Fin 2) ℝ S) (x : S) :
    (Frame.ofBasis S B).point ((B.repr x).ofLp) = (x : E 4).ofLp := by
  have h := B.sum_repr x
  rw [Fin.sum_univ_two] at h
  exact congrArg (fun y : S => (y : E 4).ofLp) h

/-- Every point of the two-plane is parametrized with its dot norm preserved. -/
theorem exists_point_ofPlane (S : Submodule ℝ (E 4)) (h : Module.finrank ℝ S = 2)
    (x : E 4) (hx : x ∈ S) : ∃ t : V 2, (Frame.ofPlane S h).point t = x.ofLp ∧
    t ⬝ᵥ t = inner ℝ x x := by
  let B := (stdOrthonormalBasis ℝ S).reindex (finCongr h)
  let t := (B.repr ⟨x,hx⟩).ofLp
  have h' : (Frame.ofPlane S h).point t = x.ofLp := point_ofBasis_repr S B ⟨x,hx⟩
  exact ⟨t,h',by rw [inner_eq_dot, ← h', point_dot_point_self]⟩

end Erdos1083.Hopf4
