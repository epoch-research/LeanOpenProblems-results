import Submission.EdgeRootGluing713
import Submission.ThreeSideMain
import Submission.EightCoreClassification

/-!
# Powers under sound edge-root gluing

All copies here are non-induced.  The conclusions are conditional on the
explicit soundness hypothesis, both root edges, and the absence of isolates in
`B`.  They do not assert that an arbitrary gluing is sound, that arbitrary
bipartite graphs have rational exponents, or that a sharp leading coefficient
exists.  This is additional partial progress on Erdős 713, not a solution.
-/

open SimpleGraph Filter Asymptotics EdgeRootGluing713

namespace EdgeRootPower713

universe u v w

/-- Powers of a natural variable are eventually ordered by their exponents. -/
theorem power_isBigO_of_le {r s : ℝ} (hrs : r ≤ s) :
    IsBigO atTop (fun n : ℕ => (n : ℝ) ^ r) (fun n : ℕ => (n : ℝ) ^ s) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hn' hrs
  simpa only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hpow

/-- Ordinary graph containment gives monotonicity of the corresponding
extremal-number sequences. -/
theorem extremal_isBigO_of_contained {U : Type u} {W : Type v}
    {A : SimpleGraph U} {T : SimpleGraph W} (h : A ⊑ T) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (extremalNumber n T : ℝ)) := by
  apply isBigO_of_le atTop
  intro n
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact_mod_cast (h.extremalNumber_le (n := n))

/-- Two input upper bounds imply an upper bound at their maximum exponent.
The only gluing result used is the explicit rich/poor extremal inequality. -/
theorem extremal_isBigO_max_of_sound_gluing
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    {r s : ℝ}
    (hA : IsBigO atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r))
    (hB : IsBigO atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ s)) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ max r s) := by
  let k : ℝ := ((2 ^ (Fintype.card U) : ℕ) : ℝ)
  have hsum : IsBigO atTop
      (fun n : ℕ => (extremalNumber n A : ℝ) + k * (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ max r s) :=
    (hA.trans (power_isBigO_of_le (le_max_left r s))).add
      ((hB.trans (power_isBigO_of_le (le_max_right r s))).const_mul_left k)
  have hmono : IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (extremalNumber n A : ℝ) + k * (extremalNumber n B : ℝ)) := by
    apply isBigO_of_le atTop
    intro n
    have hbound : (extremalNumber n T : ℝ) ≤
        (extremalNumber n A : ℝ) + k * (extremalNumber n B : ℝ) := by
      dsimp only [k]
      exact_mod_cast (extremalNumber_le_of_sound_gluing A a0 a1 ha B b0 b1 hb
        hnoisolates T hsound n)
    have hnonneg : 0 ≤ (extremalNumber n A : ℝ) + k * (extremalNumber n B : ℝ) := by
      dsimp [k]
      positivity
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg hnonneg] using hbound
  exact hmono.trans hsum

/-- The full two-sided consequence: if both pieces embed in the target and
have power-order extremal numbers, the target has their maximum power order.
The exponents need not be rational. -/
theorem extremal_isTheta_max_of_sound_gluing
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hAT : A ⊑ T) (hBT : B ⊑ T) {r s : ℝ}
    (hA : IsTheta atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r))
    (hB : IsTheta atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ s)) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ max r s) := by
  refine ⟨extremal_isBigO_max_of_sound_gluing A a0 a1 ha B b0 b1 hb
    hnoisolates T hsound hA.1 hB.1, ?_⟩
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs]
    exact hB.2.trans (extremal_isBigO_of_contained hBT)
  · rw [max_eq_left hsr]
    exact hA.2.trans (extremal_isBigO_of_contained hAT)

/-- A sharp positive-coefficient power, if it exists, must have the maximum
of the two input exponents.  A Θ estimate alone is not a sharp asymptotic. -/
theorem sharp_exponent_eq_max_of_sound_gluing
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hAT : A ⊑ T) (hBT : B ⊑ T) {r s a c : ℝ}
    (hA : IsTheta atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ r))
    (hB : IsTheta atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ s))
    (hc : 0 < c) (heq : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n T : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a = max r s :=
  Erdos713EightCore.exponent_eq_of_theta T hc heq
    (extremal_isTheta_max_of_sound_gluing A a0 a1 ha B b0 b1 hb
      hnoisolates T hsound hAT hBT hA hB)

/-- Rational input Θ-exponents force every positive-coefficient sharp exponent
of the target to be rational. -/
theorem sharp_exponent_rational_of_sound_gluing
    {U : Type u} {W : Type v} {X : Type w} [Fintype U]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hAT : A ⊑ T) (hBT : B ⊑ T) (r s : ℚ) {a c : ℝ}
    (hA : IsTheta atTop (fun n : ℕ => (extremalNumber n A : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (r : ℝ)))
    (hB : IsTheta atTop (fun n : ℕ => (extremalNumber n B : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (s : ℝ)))
    (hc : 0 < c) (heq : IsEquivalent atTop
      (fun n : ℕ => (extremalNumber n T : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ a)) :
    a ∈ Set.range ((↑) : ℚ → ℝ) := by
  have ha := sharp_exponent_eq_max_of_sound_gluing A a0 a1 ha B b0 b1 hb
    hnoisolates T hsound hAT hBT hA hB hc heq
  exact ⟨max r s, by simpa only [Rat.cast_max] using ha.symm⟩

/-- An application of the previously established three-side and exceptional
bounds: two three-side pieces have a `5/3` upper bound; one piece containing
`K₃,₃` and contained in the target provides the matching lower bound.  The
other piece need not have a known Θ exponent or be contained in the target. -/
theorem three_side_gluing_contains_K33_isTheta
    {U : Type u} {W : Type v} {X : Type w} [Fintype U] [Fintype W]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    (hBT : B ⊑ T) {sA tA : Set U} {sB tB : Set W}
    (hbipA : A.IsBipartiteWith sA tA) (hsmallA : sA.ncard ≤ 3 ∨ tA.ncard ≤ 3)
    (hbipB : B.IsBipartiteWith sB tB) (hsmallB : sB.ncard ≤ 3 ∨ tB.ncard ≤ 3)
    (hK : completeBipartiteGraph (Fin 3) (Fin 3) ⊑ B) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (5 / 3 : ℝ)) := by
  apply Erdos713Exceptional.contains_K33_isTheta_of_upper T (hK.trans hBT)
  have hupper := extremal_isBigO_max_of_sound_gluing A a0 a1 ha B b0 b1 hb
    hnoisolates T hsound
    (Erdos713ThreeSideMain.three_side_isBigO_five_thirds A hbipA hsmallA)
    (Erdos713ThreeSideMain.three_side_isBigO_five_thirds B hbipB hsmallB)
  simpa only [max_self] using hupper

/-- Likewise, `K₃,₃`-free three-side pieces give a `3/2` upper bound, and a
four-cycle in the target supplies the matching lower bound. -/
theorem three_side_gluing_contains_C4_isTheta
    {U : Type u} {W : Type v} {X : Type w} [Fintype U] [Fintype W]
    (A : SimpleGraph U) (a0 a1 : U) (ha : A.Adj a0 a1)
    (B : SimpleGraph W) (b0 b1 : W) (hb : B.Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, B.Adj x y)
    (T : SimpleGraph X) (hsound : SoundFiniteRootedGluing A a0 a1 B b0 b1 T)
    {sA tA : Set U} {sB tB : Set W}
    (hbipA : A.IsBipartiteWith sA tA) (hsmallA : sA.ncard ≤ 3 ∨ tA.ncard ≤ 3)
    (hbipB : B.IsBipartiteWith sB tB) (hsmallB : sB.ncard ≤ 3 ∨ tB.ncard ≤ 3)
    (hfreeA : (completeBipartiteGraph (Fin 3) (Fin 3)).Free A)
    (hfreeB : (completeBipartiteGraph (Fin 3) (Fin 3)).Free B)
    (h4 : cycleGraph 4 ⊑ T) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  apply Erdos713Exceptional.contains_C4_isTheta_of_upper T h4
  have hupper := extremal_isBigO_max_of_sound_gluing A a0 a1 ha B b0 b1 hb
    hnoisolates T hsound
    (Erdos713ThreeSideMain.three_side_K33_free_isBigO_three_halves A hbipA hsmallA hfreeA)
    (Erdos713ThreeSideMain.three_side_K33_free_isBigO_three_halves B hbipB hsmallB hfreeB)
  simpa only [max_self] using hupper

/-- The previously proved sharp matching asymptotic supplies a rational Θ
input without any extra asymptotic assumption. -/
theorem path3_isTheta :
    IsTheta atTop (fun n : ℕ => (extremalNumber n (pathGraph 3) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  apply (isTheta_const_mul_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp
  exact Erdos713Research.path3_asymptotic.isTheta

/-- For any sound gluing of two rooted three-vertex paths that contains the
path, the target has linear extremal growth. -/
theorem path3_sound_gluing_isTheta
    {X : Type w} (a0 a1 b0 b1 : Fin 3)
    (ha : (pathGraph 3).Adj a0 a1) (hb : (pathGraph 3).Adj b0 b1)
    (hnoisolates : ∀ x, ∃ y, (pathGraph 3).Adj x y)
    (T : SimpleGraph X)
    (hsound : SoundFiniteRootedGluing (pathGraph 3) a0 a1 (pathGraph 3) b0 b1 T)
    (hsub : pathGraph 3 ⊑ T) :
    IsTheta atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  have h := extremal_isTheta_max_of_sound_gluing (pathGraph 3) a0 a1 ha
    (pathGraph 3) b0 b1 hb hnoisolates T hsound hsub hsub path3_isTheta path3_isTheta
  simpa only [max_self] using h

end EdgeRootPower713

#print axioms EdgeRootPower713.path3_isTheta
#print axioms EdgeRootPower713.path3_sound_gluing_isTheta
#print axioms EdgeRootPower713.three_side_gluing_contains_K33_isTheta
#print axioms EdgeRootPower713.three_side_gluing_contains_C4_isTheta
#print axioms EdgeRootPower713.extremal_isBigO_max_of_sound_gluing
#print axioms EdgeRootPower713.extremal_isTheta_max_of_sound_gluing
#print axioms EdgeRootPower713.sharp_exponent_eq_max_of_sound_gluing
#print axioms EdgeRootPower713.sharp_exponent_rational_of_sound_gluing
