import Submission.E101.Weld.TileSubfield

/-! # Choose rational coordinates only in the target field form

The rational lift of a projective transition is chosen *before* looking at
primes. For the identity choose the identity lift. Fallback values outside
the form have no arithmetic meaning. -/
namespace E101.Weld.SubfieldTest
open Matrix Local Function
open scoped Classical
noncomputable section
variable {K L : Type*} [Field K] [Field L] (φ : K →+* L) {m : ℕ}

def part (q : Vec m L) : Vec m K :=
  if h : Rational φ q then h.choose_spec.2.choose else 0

theorem part_spec {q : Vec m L} (h : Rational φ q) : ∃ c : L, c ≠ 0 ∧ q = c • (φ ∘ part φ q) :=
  ⟨h.choose,h.choose_spec.1,by simpa only [part,dif_pos h] using h.choose_spec.2.choose_spec⟩

theorem part_ne_zero {q : Vec m L} (h : Rational φ q) (nz : q ≠ 0) : part φ q ≠ 0 := by
  obtain ⟨c,_,eqn⟩ := part_spec φ h
  intro e; apply nz; rw [eqn,e]; funext j; simp

def matrixPart (M : (Mat m L)ˣ) : (Mat m K)ˣ :=
  if M = 1 then 1 else if h : Descends φ (M:Mat m L) then h.choose_spec.2.choose else 1

@[simp] theorem matrixPart_one : matrixPart φ (1 : (Mat m L)ˣ) = 1 := by simp [matrixPart]

theorem matrixPart_spec {M : (Mat m L)ˣ} (h : Descends φ (M:Mat m L)) :
    ∃ c : L, c ≠ 0 ∧ (M:Mat m L) = c • ((matrixPart φ M : Mat m K).map φ) := by
  by_cases eqn : M = 1
  · subst M; exact ⟨1,one_ne_zero,by simp⟩
  · exact ⟨h.choose,h.choose_spec.1,by simpa only [matrixPart,if_neg eqn,dif_pos h] using h.choose_spec.2.choose_spec⟩

/-- Projectively proportional scalar extensions of two rational vectors
are already projectively proportional over the base field. -/
theorem scalar_down {x y : Vec m K} (hy : y ≠ 0) {c : L} (h : φ ∘ y = c • (φ ∘ x)) :
    ∃ a : K, a ≠ 0 ∧ y = a • x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have eqn (i) : φ (y i) = c * φ (x i) := congrFun h i
  have hx : x j ≠ 0 := by intro e; apply (map_ne_zero φ).2 hj; simp [eqn,e]
  refine ⟨y j/x j,div_ne_zero hj hx,?_⟩
  have val : c = φ (y j/x j) := by rw [map_div₀]; exact (eq_div_iff ((map_ne_zero φ).2 hx)).mpr (eqn j).symm
  funext i; apply φ.injective; rw [eqn i,val,Pi.smul_apply,smul_eq_mul,map_mul]

theorem rational_comparison {M : (Mat m L)ˣ} {x : Vec m K} {q : Vec m L} (nz : q ≠ 0)
    (h : Descends φ (M:Mat m L)) (hq : Rational φ q) {a : L} (place : q = a • (M:Mat m L).mulVec (φ ∘ x)) :
    ∃ b : K, b ≠ 0 ∧ part φ q = b • (matrixPart φ M : Mat m K).mulVec x := by
  obtain ⟨d,hd,dy⟩ := part_spec φ hq
  obtain ⟨c,_,mc⟩ := matrixPart_spec φ h
  apply scalar_down φ (part_ne_zero φ hq nz) (c := d⁻¹*(a*c))
  have mv : ((matrixPart φ M : Mat m K).map φ).mulVec (φ ∘ x) = φ ∘ (matrixPart φ M : Mat m K).mulVec x :=
    funext fun i => (φ.map_mulVec _ _ i).symm
  have eqn := place; rw [dy,mc,smul_mulVec,mv,← mul_smul] at eqn
  rw [mul_smul,← eqn,inv_smul_smul₀ hd]

end
end E101.Weld.SubfieldTest
