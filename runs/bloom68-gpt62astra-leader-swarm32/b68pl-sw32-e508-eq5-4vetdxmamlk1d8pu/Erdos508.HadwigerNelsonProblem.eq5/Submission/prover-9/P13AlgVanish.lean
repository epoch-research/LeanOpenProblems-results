import Submission.P13Weyl
import Submission.P13Retract

/-! Project complex translations onto the algebraic plane and then apply nested chords. -/
noncomputable section
open Filter Polynomial
open scoped Topology Polynomial RealInnerProductSpace
namespace HN.Grid
private abbrev B := ↥(algebraicClosure ℚ ℂ)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Supply `HN.Chord.hilbert_vanish` for `chord`. This API does not need the action to be
specified at transcendental positions. -/
theorem vanish_alg_of_chord
    (chord : ∀ (T : ℂ → E ≃ₗᵢ[ℝ] E), (∀ x y v, T (x+y) v = T x (T y v)) →
      (∀ v, T 0 v = v) → ∀ b : E,
      (∀ u:ℂ, ‖u‖=1 → (∃q:ℚ, u.re=(q:ℝ)) → ∀x:ℂ, inner ℝ b (T (u*x) b) = inner ℝ b (T x b)) →
      ∀ (r : ℝ) (M : ℕ → (ℚ → ℝ) →ₗ[ℝ] ℝ),
      (∀ n (f g : ℚ → ℝ), (∀ t, -1 ≤ t → t ≤ 1 → f t ≤ g t) → M n f ≤ M n g) →
      (∀ n (c : ℝ), M n (fun _ ↦ c) = c) →
      (∀ P : ℚ[X], 0 < P.natDegree → Tendsto
        (fun n ↦ M n (fun t ↦ inner ℝ b (T ((r * ((P.eval t : ℚ):ℝ) : ℝ):ℂ) b))) atTop (𝓝 0)) →
      inner ℝ b (T (r:ℂ) b) = 0)
    (T : B → E ≃ₗᵢ[ℝ] E) (hadd : ∀ i j x, T (i+j) x = T i (T j x))
    (hzero : ∀ x, T 0 x=x) (b : E)
    (hrot : ∀ u:B, ‖u‖=1 → ∀ x:B, ⟪b,T (u*x) b⟫ = ⟪b,T x b⟫)
    (z : B) (hb : ∀x:E, ContinuousAt (fun q:ℚ ↦ T ((q:B)*z) x) 0 → ⟪x,b⟫=0) :
    ⟪b,T z b⟫ = 0 := by
  let S (w:ℂ) := T ((algRet w)*z)
  let R (q:ℚ) := T ((q:B)*z)
  apply Eq.trans _ (chord S (by intro x y a; simpa only [S,map_add,add_mul] using hadd (algRet x*z) (algRet y*z) a)
    (by intro x; simp [S,hzero]) b _ 1 mean mean_mono mean_const _)
  · simp [S]
  · intro u hu hr x
    let v : B := ⟨u, unit_rat_re_mem hu hr⟩
    change ⟪b,T (algRet ((v:ℂ)*x)*z) b⟫ = ⟪b,T (algRet x*z) b⟫
    rw [algRet_mul,mul_assoc]; exact hrot v hu _
  · intro P hp
    have h := weyl R (by intro q s v; simp [R,add_mul,hadd]) (by simp [R,hzero]) b hb P hp
    convert h using 5
    simp [S,R]

end HN.Grid
#print axioms HN.Grid.vanish_alg_of_chord
