import Submission.BilinPivot773
import Submission.BilinMajor773
import Submission.MajorScale773

/-! # Relaxed carrier minor arcs, via separability rather than residue cells

The rational change of variables in the lifted coefficient only modifies a one-variable
factor. Thus the two side weights, with *arbitrary* lifts (not necessarily major),
can be removed at once by weighted bilinear differencing on the original integer box.
-/
namespace Erdos773.Bilin
open Filter SplitMajor SplitPhase
open scoped ComplexConjugate

private theorem turn_add' (s t : ℝ) : turn (s+t) = turn s * turn t := by
  simp only [turn, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem turn_sub' (s t : ℝ) : turn (s-t) = turn s * conj (turn t) := by
  have ht : conj (turn t) = turn (-t) := Circle.starRingEnd_addChar t
  rw [sub_eq_add_neg, turn_add', ht]

private theorem atomPhase (l : Lift) (c : Coeff) (p : ℕ) (x y : ℤ) :
    l.evalAtom c p x y = turn (((l.numEval (l.uRep p x) ((p:ℤ)*y) : ℤ) : ℝ)/l.q +
      (c.D*x*y + l.liftResid c p x y)) := by
  rw [turn_add']; rfl

/-- Exact separation of the rational + residual nuisance on the full relaxed box.
It is not necessary to control its variation or the common modulus. -/
theorem lift_factors (l : Lift) (c : Coeff) (p : ℕ) (x y : ℤ) :
    l.evalAtom c p x y = l.evalAtom c p x 0 * l.evalAtom c p 0 y * turn (c.D*x*y) := by
  simp only [atomPhase, ← turn_add']
  congr 1
  have e : l.uRep p 0 = 0 := by simp [Lift.uRep]
  simp only [e, Lift.liftResid, Lift.resid, Lift.numEval, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_zero]
  ring

/-- Unrestricted true single side is also separable modulo its mixed carrier. -/
theorem true_factors (c : Coeff) (u w : ℤ) :
    c.atom u w = c.atom u 0 * c.atom 0 w * turn (c.D*u*w) := by
  change turn _ = turn _ * turn _ * turn _
  rw [← turn_add', ← turn_add']
  congr 1
  simp only [Coeff.eval, Int.cast_zero]
  ring

/-- The carrier in the two-side test is the *difference*. Both individual `D`'s
may be large. All six one-variable factors are untouched. -/
theorem pair_factors (l₁ l₂ : Lift) (c₁ c₂ : Coeff) (n m : ℕ) (x y : ℤ) :
    l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y) =
      (l₁.evalAtom c₁ n x 0 * conj (l₂.evalAtom c₂ m x 0)) *
      (l₁.evalAtom c₁ n 0 y * conj (l₂.evalAtom c₂ m 0 y)) * turn ((c₁.D-c₂.D)*x*y) := by
  conv_lhs => rw [lift_factors l₁ c₁ n x y, lift_factors l₂ c₂ m x y]
  rw [show (c₁.D-c₂.D)*x*y = c₁.D*x*y - c₂.D*x*y by ring, turn_sub']
  simp only [map_mul]
  ring

/-- One eventual cutoff works for all rectangular dimensions, all weight functions and
all carrier coefficients simultaneously. In particular it is uniform in prime choices. -/
theorem minor_test (b : ℝ) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop, ∀ R V : ℕ,
    N ≤ R^2 → N ≤ V^2 → N^2 ≤ R*V → ∀ (ω : ℝ) (u v : ℤ → ℂ),
      (∀ x ∈ box R, ‖u x‖ ≤ 1) → (∀ y ∈ box V, ‖v y‖ ≤ 1) → ¬Weyl.Major N 2 b ω →
      ‖test R V ω u v‖ < (N:ℝ)^(-gain b) := by
  filter_upwards [major_of_pivot_eventually b hb, eventually_ge_atTop (1:ℕ)] with N H hN
  intro R V hR hV hRV ω u v hu hv hminor
  apply lt_of_not_ge
  exact fun hbig => hminor (H R V hR hV hRV ω (pivot (Real.rpow_pos_of_pos (by positivity) _) hu hv hbig))

/-- Uniformly small all-integer Fourier model on an unmeshed rectangle for any minor
carrier. This is stronger than a statement conditional on `Ret`. -/
def RectMinor (N : ℕ) (b : ℝ) : Prop :=
  ∀ R V : ℕ, N ≤ R^2 → N ≤ V^2 → N^2 ≤ R*V →
    (∀ (l : Lift) (c : Coeff) (p : ℕ), ¬Weyl.Major N 2 b c.D →
      ‖boxMean R (fun x => boxMean V (l.evalAtom c p x))‖ < (N:ℝ)^(-gain b)) ∧
    (∀ (l₁ l₂ : Lift) (c₁ c₂ : Coeff) (n m : ℕ), ¬Weyl.Major N 2 b (c₁.D-c₂.D) →
      ‖boxMean R (fun x => boxMean V (fun y =>
        l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y)))‖ < (N:ℝ)^(-gain b)) ∧
    ∀ c : Coeff, ¬Weyl.Major N 2 b c.D →
      ‖boxMean R (fun u => boxMean V (c.atom u))‖ < (N:ℝ)^(-gain b)

theorem eventually_rectMinor (b : ℝ) (hb : 0 < b) : ∀ᶠ N : ℕ in atTop, RectMinor N b := by
  filter_upwards [minor_test b hb] with N H
  intro R V hR hV hRV
  have hyp := H R V hR hV hRV
  refine ⟨?_, ?_, ?_⟩
  · intro l c p hd
    have he : (fun x => boxMean V (l.evalAtom c p x)) = fun x => boxMean V (fun y =>
        l.evalAtom c p x 0 * l.evalAtom c p 0 y * turn (c.D*x*y)) := by
      funext x; exact boxMean_congr fun y _ => lift_factors l c p x y
    rw [he]
    exact hyp _ _ _ (fun _ _ => by simp) (fun _ _ => by simp) hd
  · intro l₁ l₂ c₁ c₂ n m hd
    have he : (fun x => boxMean V (fun y => l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y))) =
        fun x => boxMean V (fun y =>
          (l₁.evalAtom c₁ n x 0 * conj (l₂.evalAtom c₂ m x 0)) *
          (l₁.evalAtom c₁ n 0 y * conj (l₂.evalAtom c₂ m 0 y)) * turn ((c₁.D-c₂.D)*x*y)) := by
      funext x; exact boxMean_congr fun y _ => pair_factors l₁ l₂ c₁ c₂ n m x y
    rw [he]
    exact hyp _ _ _ (fun _ _ => by simp) (fun _ _ => by simp) hd
  · intro c hd
    have he : (fun x => boxMean V (c.atom x)) = fun x => boxMean V (fun y =>
        c.atom x 0 * c.atom 0 y * turn (c.D*x*y)) := by
      funext x; exact boxMean_congr fun y _ => true_factors c x y
    rw [he]
    exact hyp _ _ _ (fun _ _ => by simp) (fun _ _ => by simp) hd

/-- Dimensions of the unmeshed model on the prime law. It is OK to round `V` up. -/
theorem rect_geometry {M L N S V : ℕ} (hM : 1 ≤ M) (hML : M ≤ L)
    (hN : N = M*L) (hS : S = 2*M*N) (hV : L ≤ V) :
    N ≤ S^2 ∧ N ≤ V^2 ∧ N^2 ≤ S*V := by
  have hs : N ≤ S := hS ▸ (show N ≤ 2*M*N by
    simpa only [one_mul] using Nat.mul_le_mul_right N (by omega : 1 ≤ 2*M))
  refine ⟨hs.trans (Nat.le_self_pow (by decide) _), hN ▸ ?_, ?_⟩
  · simpa only [sq] using Nat.mul_le_mul (hML.trans hV) hV
  · rw [hS,hN]
    nlinarith only [Nat.mul_le_mul_left ((M*L)*M) hV]

/-- Dimensions of the true single-side `U,W` box. -/
theorem true_geometry {M N S V p : ℕ} (hM : 0 < M) (hp : M ≤ p) (hp' : p ≤ 2*M)
    (hS : S = 2*M*N) (hV : N ≤ M*V) :
    N ≤ (S/p)^2 ∧ N ≤ (p*V)^2 ∧ N^2 ≤ (S/p)*(p*V) := by
  have hu : N ≤ S/p := hS ▸ (MajorScale.u_bounds hM hp hp').1
  have hw : N ≤ p*V := hV.trans (Nat.mul_le_mul_right V hp)
  exact ⟨hu.trans (Nat.le_self_pow (by decide) _), hw.trans (Nat.le_self_pow (by decide) _),
    by simpa only [sq] using Nat.mul_le_mul hu hw⟩

set_option exponentiation.threshold 2048 in
/-- Direct model on `N=M^1000`, `V=M^999`: there is still just one cutoff on `M`
for all coefficients, lifts, and row variables. -/
theorem flat_eventually (b : ℝ) (hb : 0 < b) : ∀ᶠ M : ℕ in atTop,
    let N := M^1000; let V := M^999; let S := 2*M*N
    (∀ (l : Lift) (c : Coeff) (p : ℕ), ¬Weyl.Major N 2 b c.D →
      ‖boxMean S (fun x => boxMean V (l.evalAtom c p x))‖ < (N:ℝ)^(-gain b)) ∧
    (∀ (l₁ l₂ : Lift) (c₁ c₂ : Coeff) (n m : ℕ), ¬Weyl.Major N 2 b (c₁.D-c₂.D) →
      ‖boxMean S (fun x => boxMean V (fun y =>
        l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y)))‖ < (N:ℝ)^(-gain b)) ∧
    ∀ {p : ℕ}, M ≤ p → p ≤ 2*M → ∀ c : Coeff, ¬Weyl.Major N 2 b c.D →
      ‖boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ < (N:ℝ)^(-gain b) := by
  have hlim : Tendsto (fun M:ℕ => M^1000) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide) i) tendsto_id
  filter_upwards [hlim.eventually (eventually_rectMinor b hb), eventually_ge_atTop (1:ℕ)] with M h hM
  have hn : M^1000 = M*M^999 := pow_succ' M 999
  obtain ⟨hu,hv,hw⟩ := rect_geometry hM (Nat.le_self_pow (by decide) M : M ≤ M^999) hn rfl le_rfl
  have h' := h _ _ hu hv hw
  refine ⟨h'.1, h'.2.1, ?_⟩
  intro p hp hp'
  obtain ⟨h₁,h₂,h₃⟩ := true_geometry hM hp hp' (S := 2*M*(M^1000)) rfl (V := M^999) hn.le
  exact (h _ _ h₁ h₂ h₃).2.2

end Erdos773.Bilin
