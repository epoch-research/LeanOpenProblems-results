import Submission.Proof.PhysicalSeedProgram
import Submission.Proof.MatchedSlice

/-! Rational Cartesian fractions and their fixed Gaussian change to the two
split coordinates. Bounds are for unreduced polynomials in the actual seed
variables. No scalar of the ordinary placement is a row coefficient. -/
namespace Audit104.PhysicalSeed
noncomputable section
open MatchedSlice MvPolynomial HeightCalibrate SeedAmplify
open scoped ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine

abbrev Cartesian (b : ℕ) := Bool → Fraction b ℚ

def Bounded {b : ℕ} {k : Type*} [Field k] (r : Fraction b k) (B : ℕ) :=
  r.num.totalDegree ≤ B ∧ r.den.totalDegree ≤ B

abbrev ordinary {b : ℕ} (s : Fin b → ℝ) : Fin b → ℂ := fun i => s i

def FitsCart {b : ℕ} (c : Cartesian b) (s : Fin b → ℝ) (z : ℂ) := ∀ a,
  (c a).regular (ordinary s) ∧ (c a).atSeed (ordinary s) = ((xy z a : ℝ) : ℂ)

private theorem cast_eval {b : ℕ} (s : Fin b → ℝ) (p : Row b ℚ) :
    aeval (ordinary s) p = (Expr.readPoly s p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Expr.readPoly]
  | add _ _ h g => simp [h,g]
  | mul_X _ _ h => simp [h,Expr.readPoly,ordinary]

theorem cartesian_of_computes {b B : ℕ} {s : Fin b → ℝ} {z : ℂ} (h : Computes s B z) :
    ∃ c : Cartesian b, FitsCart c s z ∧ ∀ a, Bounded (c a) B := by
  choose e sz de val using h
  let c : Cartesian b := fun a => ⟨(e a).fraction.1,(e a).fraction.2⟩
  refine ⟨c,fun a => ?_,fun a => ⟨(e a).degree_bound.1.trans (sz a),(e a).degree_bound.2.trans (sz a)⟩⟩
  obtain ⟨nz,eq⟩ := (e a).fraction_spec s (de a)
  change aeval (ordinary s) _ ≠ 0 ∧ aeval (ordinary s) _ / aeval (ordinary s) _ = _
  simp only [c,cast_eval,ne_eq,Complex.ofReal_eq_zero,← Complex.ofReal_div,Complex.ofReal_inj]
  exact ⟨nz,(div_eq_iff nz).mpr ((val a) ▸ eq)⟩

def zeroCart (b : ℕ) : Cartesian b := fun _ => .poly 0

theorem zeroCart_spec {b : ℕ} (s : Fin b → ℝ) (B : ℕ) : FitsCart (zeroCart b) s 0 ∧ ∀ a, Bounded (zeroCart b a) B := by
  constructor
  · intro a; cases a <;> simp [zeroCart,Fraction.poly,Fraction.regular,Fraction.atSeed,Fraction.value,xy]
  · intro a; simp [Bounded,zeroCart,Fraction.poly]

def ii : Gaussian := ⟨Complex.I,IntermediateField.mem_adjoin_simple_self ℚ Complex.I⟩
abbrev extend {b : ℕ} (p : Row b ℚ) : Row b Gaussian := MvPolynomial.map (algebraMap ℚ Gaussian) p

def extendFrac {b : ℕ} (r : Fraction b ℚ) : Fraction b Gaussian := ⟨extend r.num,extend r.den⟩

@[simp] theorem read_extend {b : ℕ} (s : Fin b → ℂ) (p : Row b ℚ) : aeval s (extend p) = aeval s p := by
  change eval₂ _ _ (MvPolynomial.map _ _) = eval₂ _ _ _
  rw [eval₂_map]; congr 1

theorem extend_bound {b B : ℕ} {r : Fraction b ℚ} (h : Bounded r B) : Bounded (extendFrac r) B :=
  ⟨(Finset.sup_mono (support_map_subset ..)).trans h.1,(Finset.sup_mono (support_map_subset ..)).trans h.2⟩

/-- `x+k*y`, on the product denominator. -/
def mix {b : ℕ} (x y : Fraction b Gaussian) (k : Gaussian) : Fraction b Gaussian :=
  ⟨x.num*y.den+C k*(y.num*x.den),x.den*y.den⟩

theorem mix_value {b : ℕ} {L : Type*} [Field L] (x y : Fraction b Gaussian) (k : Gaussian)
    (ev : Row b Gaussian →+* L) (hx : ev x.den ≠ 0) (hy : ev y.den ≠ 0) :
    (mix x y k).value ev = x.value ev + ev (C k)*y.value ev := by
  simp only [mix,Fraction.value,map_add,map_mul]; field_simp

theorem mix_bound {b B : ℕ} {x y : Fraction b Gaussian} (k : Gaussian) (hx : Bounded x B) (hy : Bounded y B) :
    Bounded (mix x y k) (B+B) := by
  refine ⟨(totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (add_le_add hx.1 hy.2)) ?_),
    (totalDegree_mul ..).trans (add_le_add hx.2 hy.2)⟩
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact (totalDegree_mul ..).trans (add_le_add hy.1 hx.2))

def split {b : ℕ} (c : Cartesian b) : Split b Gaussian :=
  ⟨mix (extendFrac (c false)) (extendFrac (c true)) ii,mix (extendFrac (c false)) (extendFrac (c true)) (-ii)⟩

theorem split_bound {b B : ℕ} {c : Cartesian b} (h : ∀ a, Bounded (c a) B) :
    Bounded (split c).x (B+B) ∧ Bounded (split c).y (B+B) :=
  ⟨mix_bound _ (extend_bound (h false)) (extend_bound (h true)),mix_bound _ (extend_bound (h false)) (extend_bound (h true))⟩

theorem split_fits {b : ℕ} {c : Cartesian b} {s : Fin b → ℝ} {z : ℂ} (h : FitsCart c s z) :
    Split.Fits (split c) (ordinary s) z := by
  let ev := (aeval (R := Gaussian) (ordinary s)).toRingHom
  have nz (a) : ev (extendFrac (c a)).den ≠ 0 := by change aeval _ (extend _) ≠ 0; rw [read_extend]; exact (h a).1
  have val (a) : (extendFrac (c a)).value ev = (xy z a : ℂ) := by
    change aeval _ (extend _) / aeval _ (extend _) = _; simp only [read_extend]; exact (h a).2
  have calcval (k : Gaussian) : (mix (extendFrac (c false)) (extendFrac (c true)) k).value ev =
      (z.re : ℂ)+(k:ℂ)*(z.im:ℂ) := by rw [mix_value _ _ _ _ (nz _) (nz _),val,val]; simp [ev,xy,IntermediateField.algebraMap_apply]
  have reg : ev ((extendFrac (c false)).den*(extendFrac (c true)).den) ≠ 0 := by rw [map_mul]; exact mul_ne_zero (nz _) (nz _)
  refine ⟨reg,reg,(calcval ii).trans ?_,(calcval (-ii)).trans ?_⟩
  · change (z.re:ℂ)+Complex.I*(z.im:ℂ)=z; rw [mul_comm,Complex.re_add_im]
  · apply Complex.ext <;> simp [ii,Complex.mul_re,Complex.mul_im]

/-- Uniform degree of the literal cleared split unit equation. -/
theorem diff_bound {b B : ℕ} {k : Type*} [Field k] {x y : Fraction b k} (hx : Bounded x B) (hy : Bounded y B) :
    Bounded (x.diff y) (B+B) :=
  ⟨(totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (add_le_add hx.1 hy.2))
    ((totalDegree_mul ..).trans (add_le_add hy.1 hx.2))), (totalDegree_mul ..).trans (add_le_add hx.2 hy.2)⟩

theorem bar_degree {b B : ℕ} {k : Type*} [Field k] {p q : Split b k} (px : Bounded p.x B) (py : Bounded p.y B)
    (qx : Bounded q.x B) (qy : Bounded q.y B) : (Split.barRow p q).totalDegree ≤ 4*B := by
  have u := diff_bound px qx; have v := diff_bound py qy
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (by linarith only [u.1,v.1]))
    ((totalDegree_mul ..).trans (by linarith only [u.2,v.2])))

/-- Recovery of an actual scalar seed costs the Cartesian height, *on the
field*, provided its Cartesian projection equation is a row. -/
theorem cart_point {b : ℕ} {L : Type*} [Field L] [CharZero L] [Algebra ℂ L] (c : Cartesian b) (ev : Row b Gaussian →+* L)
    (orient : ev (C ii) = algebraMap ℂ L Complex.I) (nz : ∀ a, ev (extendFrac (c a)).den ≠ 0) (a : Bool) :
    cart ((split c).point ev) a = (extendFrac (c a)).value ev := by
  have hi : algebraMap ℂ L Complex.I ≠ 0 := (map_ne_zero _).mpr Complex.I_ne_zero
  have neg : ev (C (-ii)) = -algebraMap ℂ L Complex.I := by rw [map_neg,map_neg,orient]
  cases a <;> simp only [cart,split,Split.point,Bool.false_eq_true,if_false,if_true,
    mix_value _ _ _ ev (nz false) (nz true),orient,neg,map_mul,map_ofNat] <;> field_simp <;> ring

end
end Audit104.PhysicalSeed
