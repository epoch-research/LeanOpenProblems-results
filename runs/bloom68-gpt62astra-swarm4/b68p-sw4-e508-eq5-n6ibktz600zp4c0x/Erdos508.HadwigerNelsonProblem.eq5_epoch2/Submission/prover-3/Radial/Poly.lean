import Submission.Radial.PolyAlgebra
import Submission.Radial.PolyHilbert

/-!
# Polynomial killing for the additive group of infinitesimals

`Radial.polynomial_killing_eq_linear` identifies the common scalar explicitly as the mean
along the identity map. `Radial.polynomial_killing` is the existential formulation.

The induction kills one coboundary at a time. For a translation by `p.leadingCoeff * w`,
choose shifts `j • h` with `w = h * u`, where `h` and `u` are infinitesimal. The given
translation belongs to the leading-coefficient image of *every* off-diagonal finite
difference. Consequently the off-diagonal correlations vanish exactly by induction.
-/
noncomputable section
namespace Radial

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Poly

/-- Positive-degree intermediate theorem, with no surjectivity requirement. -/
theorem kill_coboundary (R : Rep I E) (m : IM I) (n : ℕ) :
    ∀ (p : Polynomial ℝ*) (hp : KeepsI p), p.natDegree = n+1 →
    ∀ z w : I, p.leadingCoeff * (w : ℝ*) = (z : ℝ*) → ∀ a b : E,
    functional R m (arg p hp) b (R.U z a - a) = 0 := by
  induction n with
  | zero =>
    intro p hp hd z w hw a b
    have hd1 : p.natDegree = 1 := hd
    have hh (x : I) : arg p hp (x+w) = arg p hp x + z := by
      apply Subtype.ext
      change p.eval ((x : ℝ*) + (w : ℝ*)) = p.eval (x : ℝ*) + (z : ℝ*)
      have he := eval_sub_affine hd1.le ((x : ℝ*) + (w : ℝ*)) (x : ℝ*)
      have hc : p.coeff 1 = p.leadingCoeff := by rw [← hd1, Polynomial.coeff_natDegree]
      rw [hc, add_sub_cancel_left, hw] at he
      exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    rw [map_sub, sub_eq_zero]
    simp only [functional_apply, ← R.add, ← hh]
    exact m.shift _ (bd_coef R (arg p hp) a b) w
  | succ n ih =>
    intro p hp hd z w hw a b
    by_cases hw0 : (w : ℝ*) = 0
    · have hz : z = 0 := Subtype.ext (by change (z : ℝ*) = 0; rw [← hw, hw0, mul_zero])
      simp only [hz, R.zero, sub_self, map_zero]
    · obtain ⟨H, hH⟩ := shifts_for_param hd w hw0
      let v := R.U z a - a
      apply PolyMean.zero_of_orthogonal_shifts m (fun t => R.U (arg p hp t) v) ‖v‖
        (fun t => (R.U _).norm_map _) H _ b
      intro i j hij
      obtain ⟨hdeg, w', hpre⟩ := hH i j hij
      let q := shiftDiff p (H i) (H j)
      have hq : KeepsI q := keeps_shiftDiff hp (H i) (H j)
      have hkill := ih q hq hdeg z w' (hpre.trans hw) a v
      calc
        (m.avg (fun t => ⟪R.U (arg p hp (t+H i)) v, R.U (arg p hp (t+H j)) v⟫_ℝ))
            = m.avg (fun t => ⟪R.U (arg q hq t) v,v⟫_ℝ) := by
              congr 1; funext t
              rw [show arg q hq t = _ from arg_shiftDiff hp (H i) (H j) t]
              exact inner_orbit_diff R _ _ _ _
        _ = 0 := hkill

end Poly

/-- The common value for all full-leading-image admissible polynomials is the linear
orbit mean. Only `hp.1` (that evaluation stays in `I`) is needed in the proof. -/
theorem polynomial_killing_eq_linear [CompleteSpace E] (R : Rep I E) (m : IM I) (a b : E)
    (p : Polynomial ℝ*) (hp : Admissible p) (hd : 0 < p.natDegree)
    (hlead : ∀ z : I, ∃ w : I, p.leadingCoeff * (w : ℝ*) = (z : ℝ*)) :
    m.avg (fun t : I => inner ℝ (R.U (⟨p.eval (t : ℝ*), hp.1 t⟩ : I) a) b) =
    m.avg (fun t : I => inner ℝ (R.U t a) b) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply DFunLike.congr_fun (f := Poly.functional R m (Poly.arg p hp.1) b)
    (g := Poly.functional R m id b) _ a
  apply Poly.functional_eq_id_of_kills
  intro z x
  obtain ⟨w, hw⟩ := hlead z
  exact Poly.kill_coboundary R m n p hp.1 hn z w hw x b

/-- Polynomial killing, in the scalar invariant-mean interface of §II. -/
theorem polynomial_killing [CompleteSpace E] (R : Rep I E) (m : IM I) (a b : E) :
    ∃ c : ℝ, ∀ (p : Polynomial ℝ*) (hp : Admissible p), 0 < p.natDegree →
      (∀ z : I, ∃ w : I, p.leadingCoeff * (w : ℝ*) = (z : ℝ*)) →
      m.avg (fun t : I => inner ℝ (R.U (⟨p.eval (t : ℝ*), hp.1 t⟩ : I) a) b) = c :=
  ⟨_, polynomial_killing_eq_linear R m a b⟩

end Radial
