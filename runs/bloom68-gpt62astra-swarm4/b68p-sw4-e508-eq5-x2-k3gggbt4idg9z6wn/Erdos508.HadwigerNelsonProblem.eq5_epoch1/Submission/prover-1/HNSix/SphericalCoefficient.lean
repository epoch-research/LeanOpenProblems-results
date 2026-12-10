import Submission.HNSix.SphericalHilbert

/-! The crossed-coordinate identity realizes the radial profile **in squared
radius** as an additive-line coefficient on each interval away from zero. -/
noncomputable section
namespace HNSix.Spherical
open Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x "," y "⟫" => inner ℝ x y

def coeff (π : TrRep ℂ E) (S : E) (z : ℂ) : ℝ := ⟪S,π.U z S⟫

def Radial (g : ℂ → ℝ) : Prop := ∀ z z', ‖z‖ = ‖z'‖ → g z = g z'

/-- Total function; only queried at positive arguments in the smoothing step. -/
def profile (g : ℂ → ℝ) (s : ℝ) := g (Real.sqrt s : ℂ)

theorem eq_profile {g : ℂ → ℝ} (hg : Radial g) (z : ℂ) : g z = profile g (‖z‖^2) := by
  apply hg; simp

theorem eq_profile_xy {g : ℂ → ℝ} (hg : Radial g) (x y : ℝ) :
    g ((x:ℂ) + (y:ℂ)*Complex.I) = profile g (x^2+y^2) := by
  rw [eq_profile hg,Complex.sq_norm,Complex.normSq_apply]; simp [sq]

/-- On `[a,b]`, `a>0`, a single pair of vectors works for every shift `s`.
The left vector is normalized by the mass `a` of the test interval `[-a,0]`. -/
theorem local_coefficient (Λ : LocalVolume) (π : TrRep ℂ E) (S : E)
    (hg : Radial (coeff π S)) {a b : ℝ} (ha : 0 < a) :
    ∃ B A : LocalHilbert Λ E, ∀ s ∈ Icc a b,
    profile (coeff π S) s = ⟪B,(LocalHilbert.rep Λ E).U s A⟫ := by
  let X (u : ℝ) : ℂ := (Real.sqrt u : ℂ)
  let Y (u : ℝ) : ℂ := (Real.sqrt (-u) : ℂ)*Complex.I
  let A := BoxVec.cut Λ π S X 0 b
  let B := BoxVec.cut Λ π S Y (-a) 0
  refine ⟨a⁻¹ • (B : LocalHilbert Λ E),(A : LocalHilbert Λ E),?_⟩
  intro s hs
  rw [real_inner_smul_left, LocalHilbert.shift_inner]
  let q := profile (coeff π S) s
  have htest (t : ℝ) : ⟪B.val t,A.val (t+s)⟫ = q * boxInd (-a) 0 t := by
    by_cases ht : t ∈ Icc (-a) 0
    · have hu : t+s ∈ Icc 0 b := ⟨by linarith [ht.1,hs.1], by linarith [ht.2,hs.2]⟩
      simp only [A,B,BoxVec.cut_val,indicator_of_mem ht,indicator_of_mem hu,boxInd,mul_one,π.inner_orbits]
      change coeff π S (X (t+s) - Y t) = q
      rw [eq_profile hg]
      have H : ‖X (t+s) - Y t‖^2 = s := by
        simp [X,Y,Complex.sq_norm,Complex.normSq_apply,← sq,Real.sq_sqrt hu.1,
          Real.sq_sqrt (neg_nonneg.mpr ht.2)]
      rw [H]
    · simp [B,BoxVec.cut_val,boxInd,ht]
  simp only [htest,Λ.smul q (BoxFn.box ..),Λ.box (-a) 0 (by linarith),zero_sub,neg_neg]
  change q = a⁻¹ * (q*a); field_simp

end HNSix.Spherical
