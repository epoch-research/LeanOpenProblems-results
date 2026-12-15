import Submission.EdgeRootPower713

/-!
# Dominant piece under sound edge-root gluing

Copies are non-induced. These are conditional consequences of sound gluing,
not a solution of Erdős 713. In particular, Θ growth of the dominant piece
is not a sharp asymptotic equivalent.
-/

open SimpleGraph Filter Asymptotics EdgeRootGluing713 EdgeRootPower713

namespace EdgeRootDominant713

universe u v w

/-- If the first piece is negligible compared to the target's positive sharp
power law, then the contained second piece has the target's power order.
The soundness hypothesis covers both orientations of the root edge. -/
theorem dominant_piece_isTheta
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hBT : B ⊑ T) {a c : ℝ} (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hA : IsLittleO atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a)) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) := by
  have ht : IsTheta atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) :=
    (isTheta_const_mul_right (ne_of_gt hc)).mp heq.isTheta
  have hsmall : IsLittleO atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (extremalNumber n T : ℝ)) := hA.trans_isBigO ht.2
  let k : ℝ := ((2 ^ Fintype.card U : ℕ) : ℝ)
  have hdiff : IsBigO atTop
      (fun n : ℕ => (extremalNumber n T : ℝ) - (extremalNumber n A : ℝ))
      (fun n : ℕ => (extremalNumber n B : ℝ)) := by
    refine IsBigO.of_bound k ?_
    filter_upwards [hsmall.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
    have hs : (extremalNumber n A : ℝ) ≤ (1 / 2 : ℝ) * (extremalNumber n T : ℝ) := by
      simpa only [Real.norm_eq_abs, Nat.abs_cast] using hn
    have hd : 0 ≤ (extremalNumber n T : ℝ) - (extremalNumber n A : ℝ) := by
      have ht0 : 0 ≤ (extremalNumber n T : ℝ) := Nat.cast_nonneg _
      linarith
    have hbnd : (extremalNumber n T : ℝ) ≤
        (extremalNumber n A : ℝ) + k * (extremalNumber n B : ℝ) := by
      dsimp only [k]
      exact_mod_cast (extremalNumber_le_of_sound_gluing A a0 a1 ha B b0 b1 hb
        hnoisolates T hsound n)
    simp only [Real.norm_eq_abs, abs_of_nonneg hd, Nat.abs_cast]
    linarith
  exact ⟨(extremal_isBigO_of_contained hBT).trans ht.1,
    ht.2.trans (hsmall.right_isBigO_sub.trans hdiff)⟩

/-- A strictly smaller Θ exponent supplies the negligible-piece hypothesis. -/
theorem dominant_piece_isTheta_of_smaller_power
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hBT : B ⊑ T) {r a c : ℝ} (hra : r < a) (hc : 0 < c)
    (heq : IsEquivalent atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ a))
    (hA : IsTheta atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r)) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ a) := by
  exact dominant_piece_isTheta A a0 a1 ha B b0 b1 hb hnoisolates T hsound hBT hc heq
    (hA.1.trans_isLittleO (Erdos713C4Upper.natCast_rpow_isLittleO_of_lt hra))

end EdgeRootDominant713

#print axioms EdgeRootDominant713.dominant_piece_isTheta
#print axioms EdgeRootDominant713.dominant_piece_isTheta_of_smaller_power
