import Submission.E101.Weld.TileResidue
import Mathlib

/-! # Normalize an individual transition at one valuation

All coordinates are in the valued **field itself**. Thus a unit matrix
certificate also extends to its completion. No simultaneous choice of local
scalars across places or of lattices in a restricted product is involved. -/
namespace E101.Weld.Local
open Matrix Finset Function
open scoped Classical
noncomputable section
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
abbrev O := v.valuationSubring
abbrev F := IsLocalRing.ResidueField (O v)
abbrev red := IsLocalRing.residue (O v)
abbrev inc := (v.valuationSubring).subtype

/-- Totalized just for unused list slots. All uses on template entries carry
an integrality proof. -/
def liftInt (x : K) : O v := if h : v x ≤ 1 then ⟨x,h⟩ else 0

theorem coe_liftInt {x : K} (h : v x ≤ 1) : ((liftInt v x : O v) : K) = x := by simp [liftInt,h]

def reduce (x : K) : F v := red v (liftInt v x)

theorem red_ne_zero {x : O v} (hx : v (x:K) = 1) : red v x ≠ 0 := by
  rw [ne_eq,IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff]; simp [hx]

variable {ι : Type*} [Fintype ι]

/-- A scalar normalization of a nonzero finite vector (also used on the
entries of a matrix). It suffices to divide by an entry of largest value. -/
structure Primitive (x : ι → K) where
  scale : K
  nz : scale ≠ 0
  val : ι → O v
  represents : ∀ i, (val i : K) = scale * x i
  survives : red v ∘ val ≠ 0

def normalize {x : ι → K} (hx : x ≠ 0) : Primitive v x := by
  classical
  apply Classical.choice
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  obtain ⟨j,_,best⟩ := univ.exists_max_image (fun k => v (x k)) ⟨i,mem_univ _⟩
  have hj : v (x j) ≠ 0 := ne_of_gt ((zero_lt_iff.mpr ((v.ne_zero_iff).mpr hi)).trans_le (best i (mem_univ i)))
  have hn : x j ≠ 0 := v.ne_zero_iff.mp hj
  have fits (k) : v (x k/x j) ≤ 1 := by rw [v.map_div,div_le_one₀ (zero_lt_iff.mpr hj)]; exact best _ (mem_univ _)
  refine ⟨⟨(x j)⁻¹, inv_ne_zero hn, fun k => ⟨x k/x j,fits k⟩,fun k => by simp [div_eq_inv_mul],?_⟩⟩
  intro e
  have atj := congrFun e j
  have one : (⟨x j/x j,fits j⟩ : O v) = 1 := Subtype.ext (div_self hn)
  change red v ⟨_,_⟩ = 0 at atj; simp [one] at atj

omit [Fintype ι] in
/-- Two integral vectors on the same field-ray with surviving reductions.
The proportionality scalar is integral because the source has a unit slot;
its residue is nonzero because the target survives. -/
theorem parallel_reduce {x y : ι → O v} (hx : red v ∘ x ≠ 0) (hy : red v ∘ y ≠ 0)
    {c : K} (eqn : ∀ i, (y i : K) = c*(x i : K)) :
    ∃ b : F v, b ≠ 0 ∧ red v ∘ y = b • (red v ∘ x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have unit := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hi
  let a := y i * (↑(unit.unit⁻¹) : O v)
  have prod : a * x i = y i := by simp [a,mul_assoc]
  have ac : (a:K) = c := by
    have eq' := congrArg (inc v) prod
    change inc v (a*x i) = inc v (y i) at eq'
    rw [map_mul] at eq'; apply mul_right_cancel₀ (b := (x i:K)) _ (eq'.trans (eqn i))
    exact fun h => unit.ne_zero (Subtype.ext h)
  have res : red v ∘ y = red v a • (red v ∘ x) := by
    funext k
    have e : y k = a*x k := Subtype.ext (by change (y k:K) = (a:K)*(x k:K); rw [ac,eqn])
    change red v (y k) = red v a * red v (x k); rw [e,map_mul]
  exact ⟨red v a,fun h => hy (by simpa [h] using res),res⟩

abbrev Mat (m : ℕ) (K : Type*) := Matrix (Fin m) (Fin m) K
abbrev Vec (m : ℕ) (K : Type*) := Fin m → K

/-- Operational equality of lattice classes: the relative frame change is
in `Kˣ GL_m(O_v)`. This is stronger than a determinant size test. -/
def Match {m : ℕ} (M : Mat m K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ ∃ U : Mat m (O v), IsUnit U ∧ U.map (inc v) = c • M

structure Normal {m : ℕ} (M : Mat m K) where
  scale : K
  nz : scale ≠ 0
  integral : Mat m (O v)
  eqn : integral.map (inc v) = scale • M
  survives : integral.map (red v) ≠ 0

variable {v} {m : ℕ} {M : Mat m K}

def normal (v : Valuation K Γ) (hm : M ≠ 0) : Normal v M := by
  let A := normalize v (x := fun ij : Fin m × Fin m => M ij.1 ij.2) (fun h => hm (Matrix.ext fun i j => congrFun h (i,j)))
  refine ⟨A.scale,A.nz,fun i j => A.val (i,j),Matrix.ext fun i j => A.represents _,?_⟩
  exact fun e => A.survives (funext fun ij => congrFun (congrFun e ij.1) ij.2)

def identity (v : Valuation K Γ) [NeZero m] : Normal v (1 : Mat m K) :=
  ⟨1,one_ne_zero,1,by simp,by simp⟩

/-- Select identity literally at the target itself. All other individual
matrices may be normalized independently and at arbitrary valuations. -/
def normalGL (v : Valuation K Γ) [NeZero m] (U : (Mat m K)ˣ) : Normal v (U : Mat m K) :=
  if h : U = 1 then h ▸ identity v else normal v U.ne_zero

@[simp] theorem normalGL_one (v : Valuation K Γ) [NeZero m] : normalGL v (1 : (Mat m K)ˣ) = identity v := by
  simp [normalGL]

/-- Fallback at zero is never used for an actual target ray. -/
def project (v : Valuation K Γ) (x : Vec m K) : Vec m (F v) :=
  if h : x = 0 then 0 else red v ∘ (normalize v h).val

variable (B : Normal v M)

def Normal.T : Vec m (F v) →ₗ[F v] Vec m (F v) := Matrix.toLin' (B.integral.map (red v))

theorem Normal.nonzero : B.T ≠ 0 := fun h => B.survives (Matrix.toLin'.injective (h.trans (map_zero _).symm))

theorem identity_surj (v : Valuation K Γ) [NeZero m] : Surjective (identity v (m := m)).T := by
  change Surjective (Matrix.toLin' ((1 : Mat m (O v)).map (red v)))
  simp; exact fun x => ⟨x,rfl⟩

theorem Normal.match_of_surj (h : Surjective B.T) : Match v M := by
  have unit := Matrix.mulVec_surjective_iff_isUnit.mp (show Surjective (B.integral.map (red v)).mulVec from h)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp unit
  have hdet : red v B.integral.det ≠ 0 := by rw [RingHom.map_det]; exact hu.ne_zero
  exact ⟨B.scale,B.nz,B.integral,(Matrix.isUnit_iff_isUnit_det _).mpr ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hdet),B.eqn⟩

/-- Projective compatibility off the kernel is a theorem of valuation-ring
arithmetic, not an independence or generic-position assumption. -/
theorem Normal.parallel {x : Vec m (O v)} {y : Vec m K} (P : Primitive v y)
    {a : K} (eqn : y = a • M.mulVec (inc v ∘ x)) (surv : B.T (red v ∘ x) ≠ 0) :
    ∃ b : F v, b ≠ 0 ∧ red v ∘ P.val = b • B.T (red v ∘ x) := by
  let X := B.integral.mulVec x
  have eqX : red v ∘ X = B.T (red v ∘ x) := funext fun k => (red v).map_mulVec _ _ k
  rw [← eqX] at surv ⊢
  have incX : inc v ∘ X = B.scale • M.mulVec (inc v ∘ x) := by
    rw [← smul_mulVec,← B.eqn]; exact funext fun k => (inc v).map_mulVec _ _ k
  apply parallel_reduce v surv P.survives (c := P.scale*a/B.scale)
  intro i; have h := congrFun incX i
  change (X i:K) = B.scale * M.mulVec (inc v ∘ x) i at h
  rw [P.represents,congrFun eqn i,h,Pi.smul_apply,smul_eq_mul]; field_simp [B.nz]

end
end E101.Weld.Local
