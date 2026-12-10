import Submission.Radial.Basic
import Submission.Radial.SqHilbert

/-!
# A line coefficient for the squared radius

On `Squared.Space M H` use two fields on half-open windows. On `[0,B+1)` put the orbit
of `h` at the real site `√x`; on `[-A/2,0)` put its orbit at the imaginary site `i√(-y)`.
When `y = x-z`, the distance between these sites is exactly `√z` on the overlap. Thus
**before applying `M`** the inner product of the fields is constant there, zero elsewhere.
No measurability or parameter-continuity of the original plane action is required.

`exists_squared_coefficient` packages the result for use with line-coefficient tests.
The explicit action, vectors, and window length are `Squared.action`, `Squared.U`,
`Squared.V`, and `Squared.overlap`. This construction does not remove a continuous part.
-/

namespace Erdos508.Radial

noncomputable section

universe u

namespace Squared

/-- Length of `[0,B+1) ∩ [z-A/2,z)`. -/
def overlap (A B z : ℝ) : ℝ := max (min (B + 1) z - max 0 (z - A / 2)) 0

theorem continuous_overlap (A B : ℝ) : Continuous (overlap A B) := by
  unfold overlap
  fun_prop

theorem overlap_of_nonpos (A B : ℝ) {z : ℝ} (hz : z ≤ 0) : overlap A B z = 0 := by
  apply max_eq_right
  exact sub_nonpos.mpr ((min_le_right _ z).trans (hz.trans (le_max_left _ _)))

theorem overlap_eq_half {A B z : ℝ} (hA : 0 < A) (haz : A ≤ z) (hzb : z ≤ B) :
    overlap A B z = A / 2 := by
  unfold overlap
  rw [min_eq_right (show z ≤ B + 1 by linarith),
    max_eq_right (show 0 ≤ z - A / 2 by linarith), max_eq_left (by linarith)]
  ring

private def realSite (x : ℝ) : ℂ := ⟨Real.sqrt x, 0⟩
private def imagSite (y : ℝ) : ℂ := ⟨0, Real.sqrt (-y)⟩

/-- Pythagoras at the two actual sites in `ℂ`. -/
private theorem norm_between {x z : ℝ} (hx : 0 ≤ x) (hy : x-z ≤ 0) :
    ‖-realSite x + imagSite (x-z)‖ = Real.sqrt z := by
  rw [Complex.norm_def]
  apply congrArg Real.sqrt
  change (-Real.sqrt x + 0) * (-Real.sqrt x + 0) +
    (-0 + Real.sqrt (-(x-z))) * (-0 + Real.sqrt (-(x-z))) = z
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt (neg_nonneg.mpr hy)]

private theorem overlap_iff (A B z x : ℝ) :
    (max 0 (z - A / 2) ≤ x ∧ x < min (B + 1) z) ↔
      (0 ≤ x ∧ x < B + 1) ∧ (-A / 2 ≤ x-z ∧ x-z < 0) := by
  rw [max_le_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨hx, hlo⟩, hxb, hxz⟩
    exact ⟨⟨hx, hxb⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hx, hxb⟩, hlo, hxz⟩
    exact ⟨⟨hx, by linarith⟩, hxb, by linarith⟩

variable (M : Length) {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : Action ℂ H) (h : H)

private def windowField (a b : ℝ) (site : ℝ → ℂ) : Field M H :=
  ⟨cut a b (fun x => T.op (site x) h),
    test_cut a b ⟨‖h‖, fun x => ((T.op (site x)).norm_map h).le⟩⟩

/-- Completed representative of the positive-window field on the real axis. -/
def U (B : ℝ) : Space M H := (windowField M T h 0 (B + 1) realSite : Space M H)

/-- Completed representative of the negative-window field on the imaginary axis. -/
def V (A : ℝ) : Space M H := (windowField M T h (-A / 2) 0 imagSite : Space M H)

private theorem integrand (g : ℝ → ℝ) (hg : ∀ x : ℂ, inner ℝ h (T.op x h) = g ‖x‖)
    (A B z : ℝ) :
    (fun x => inner ℝ (cut 0 (B + 1) (fun t => T.op (realSite t) h) x)
      (cut (-A / 2) 0 (fun t => T.op (imagSite t) h) (x-z))) =
      cut (max 0 (z - A / 2)) (min (B + 1) z) (fun _ => g (Real.sqrt z)) := by
  funext x
  by_cases hp : 0 ≤ x ∧ x < B + 1
  · by_cases hm : -A / 2 ≤ x-z ∧ x-z < 0
    · have ho := (overlap_iff A B z x).mpr ⟨hp, hm⟩
      simp only [cut, if_pos hp, if_pos hm, if_pos ho]
      rw [T.inner_op, hg, norm_between hp.1 hm.2.le]
    · have ho := fun ho => hm ((overlap_iff A B z x).mp ho).2
      simp only [cut, if_neg hm, if_neg ho, inner_zero_right]
  · have ho := fun ho => hp ((overlap_iff A B z x).mp ho).1
    simp only [cut, if_neg hp, if_neg ho, inner_zero_left]

private theorem mass_const_cut (a b c : ℝ) :
    M.mass (cut a b (fun _ => c)) = max (b-a) 0 * c := by
  have e : cut a b (fun _ => c) = fun x => c * cut a b (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : a ≤ x ∧ x < b <;> simp [cut, hx]
  rw [e, M.mass_mul c (test_cut a b (f := fun _ => (1 : ℝ)) ⟨1, by simp⟩), M.mass_interval,
    mul_comm]

/-- The line coefficient equals the window length times the squared-radius profile,
pointwise on the whole real line (also where both sides vanish). -/
theorem coefficient (g : ℝ → ℝ) (hg : ∀ x : ℂ, inner ℝ h (T.op x h) = g ‖x‖)
    (A B z : ℝ) :
    inner ℝ (U M T h B) ((action M H).op z (V M T h A)) = overlap A B z * g (Real.sqrt z) := by
  unfold U V
  rw [inner_action_coe]
  change M.mass (fun x => inner ℝ (cut 0 (B + 1) (fun t => T.op (realSite t) h) x)
    (cut (-A / 2) 0 (fun t => T.op (imagSite t) h) (x-z))) = _
  rw [integrand T h g hg, mass_const_cut]
  rfl

end Squared

/-- The squared-radius construction on a prescribed positive interval. The Hilbert space
`Squared.Space M H` is explicit, has `CompleteSpace` and real Hilbert instances, and
lives in `Type u` for `H : Type u`. -/
theorem exists_squared_coefficient (M : Length) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (T : Action ℂ H) (h : H) (g : ℝ → ℝ)
    (hg : ∀ x : ℂ, inner ℝ h (T.op x h) = g ‖x‖) {A B : ℝ} (hA : 0 < A) (_hAB : A ≤ B) :
    ∃ (S : Action ℝ (Squared.Space M H)) (U V : Squared.Space M H) (ℓ : ℝ → ℝ),
      Continuous ℓ ∧ (∀ z ≤ 0, ℓ z = 0) ∧ (∀ z ∈ Set.Icc A B, ℓ z = A / 2) ∧
      ∀ z : ℝ, inner ℝ U (S.op z V) = ℓ z * g (Real.sqrt z) :=
  ⟨Squared.action M H, Squared.U M T h B, Squared.V M T h A, Squared.overlap A B,
    Squared.continuous_overlap A B, fun _ hz => Squared.overlap_of_nonpos A B hz,
    fun _ hz => Squared.overlap_eq_half hA hz.1 hz.2, Squared.coefficient M T h g hg A B⟩

end
end Erdos508.Radial
