import Submission.FrameRectCondition
import Submission.FlatOverlapAudit773

/-! # The good weighted rectangle under the original product law

This module separates disintegration and the single-frame divisibility law. The
latter is discharged for the actual signed primitive box in `FrameRectGood`. -/

noncomputable section
namespace Erdos773.FrameRectGood
open Finset FrameLag
open scoped BigOperators
variable {α : Type*}

/-- All six unconditioned pair tests, including when two draws have the same row. -/
abbrev good4 (F : α → ℕ) (B : ℕ) (u v w r : α) : Prop :=
  (F u).gcd (F v) ≤ B ∧ ((F u).gcd (F w) ≤ B ∧ (F v).gcd (F w) ≤ B) ∧
    ((F u).gcd (F r) ≤ B ∧ (F v).gcd (F r) ≤ B ∧ (F w).gcd (F r) ≤ B)

def lcm4 (a b c d : ℕ) := ((a.lcm b).lcm c).lcm d

/-- The actual real volume ratio, with no rounded division. -/
def ratio4 (a b c d : ℕ) : ℝ := (a:ℝ)*b*c*d / lcm4 a b c d

theorem cast_div_lcm4 {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ((a*b*c*d / lcm4 a b c d : ℕ):ℝ) = ratio4 a b c d := by
  have h₃ := (Nat.lcm_dvd_mul (a.lcm b) c).trans (Nat.mul_dvd_mul_right (Nat.lcm_dvd_mul a b) c)
  have h₄ : lcm4 a b c d ∣ a*b*c*d := (Nat.lcm_dvd_mul ((a.lcm b).lcm c) d).trans (Nat.mul_dvd_mul_right h₃ d)
  have hp : 0 < lcm4 a b c d := Nat.lcm_pos (Nat.lcm_pos (Nat.lcm_pos ha hb) hc) hd
  rw [Nat.cast_div h₄ (Nat.cast_ne_zero.mpr hp.ne')]; simp [ratio4]

/-- An arbitrary finite label set; independent draws include repetitions, with exactly
four factors of `m`. `h` is signed, `s` the table period, `F` the gcd-test key. -/
def fourMass (X : Finset α) (m : α → ℝ) (h : α → ℤ) (F s : α → ℕ) (B : ℕ) : ℝ :=
  ∑ x ∈ X, ∑ y ∈ X, ∑ z ∈ X, ∑ t ∈ X,
    if h x + h t = h y + h z ∧ good4 F B x y z t then
      m x * m y * m z * m t * ratio4 (s x) (s y) (s z) (s t) else 0

/-- These are definitionally the `joint` triple weights of the bad-rectangle API. -/
def joint (p : Row → ℝ) (q : Row → ℤ → ℝ) (x : Triple) := p (row x) * q (row x) x.2.2

/-- The physical product-law moment parameterized by the signed coefficient `e` of a row. -/
abbrev rectMass (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ) (q : Row → ℤ → ℝ)
    (e : Row → ℤ) (F s : Row → ℕ) (B : ℕ) := fourMass (triplesOf U A) (joint p q)
      (fun x ↦ e (row x) * x.2.2) (F ∘ row) (s ∘ row) B

theorem rectMass_disintegrate (U : Finset Row) (A : Row → Finset ℤ) (p : Row → ℝ)
    (q : Row → ℤ → ℝ) (e : Row → ℤ) (F s : Row → ℕ) (B : ℕ) :
    rectMass U A p q e F s B = ∑ u ∈ U, ∑ v ∈ U, ∑ w ∈ U, ∑ r ∈ U,
      if good4 F B u v w r then (p u*p v*p w*p r * ratio4 (s u) (s v) (s w) (s r)) *
        condRect (A u) (A v) (A w) (A r) (e u) (e v) (e w) (e r) (q u) (q v) (q w) (q r) else 0 := by
  unfold rectMass fourMass
  rw [sum_four_triplesOf]
  refine sum_congr rfl (fun u _ ↦ sum_congr rfl (fun v _ ↦ sum_congr rfl (fun w _ ↦ sum_congr rfl (fun r _ ↦ ?_))))
  change (∑ a ∈ A u, ∑ b ∈ A v, ∑ c ∈ A w, ∑ d ∈ A r,
    if e u*a+e r*d=e v*b+e w*c ∧ good4 F B u v w r then
      (p u*q u a)*(p v*q v b)*(p w*q w c)*(p r*q r d)*ratio4 (s u) (s v) (s w) (s r) else 0) = _
  by_cases h : good4 F B u v w r
  · simp only [if_pos h, and_iff_left h, condRect, mul_sum, mul_ite, mul_zero]
    refine sum_congr rfl (fun a _ ↦ sum_congr rfl (fun b _ ↦ sum_congr rfl (fun c _ ↦ sum_congr rfl (fun d _ ↦ ?_))))
    split <;> ring
  · simp [h]

/-- Generic analytic/arithmetic join. `law` is only a **one-row** test; the finite
Pythagorean endpoint below will prove it rather than assume it. -/
theorem rectMass_le_of_law {U : Finset Row} {A : Row → Finset ℤ} {p : Row → ℝ}
    {q : Row → ℤ → ℝ} {B M P : ℕ} {K D H₀ N C T : ℝ} (e : Row → ℤ) (F s : Row → ℕ)
    (L : Conditional U A q K H₀) (hK : 0 < K) (hH : 0 < H₀) (hD : 0 < D) (scale : D*H₀=N)
    (lengths : ∀ u ∈ U, D ≤ K*(e u).natAbs ∧ ((e u).natAbs:ℝ) ≤ K*H₀)
    (hB : 0 < B) (hM : B^4 ≤ M) (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hd : ∀ u ∈ U, 0 < (e u).natAbs ∧ (e u).natAbs ≤ P) (hs : ∀ u ∈ U, 0 < s u ∧ s u ≤ P)
    (idKey : ∀ u ∈ U, (e u).natAbs * s u = F u)
    (hp : ∀ u ∈ U, 0 ≤ p u) (hsub : ∑ u ∈ U, p u ≤ 1)
    (law : ∀ t : ℕ, 0 < t → t ≤ M → (t:ℝ)*(∑ u ∈ U with t ∣ F u, p u) ≤ C)
    (divcap : ∀ n : ℕ, n ≤ P^4 → (n.divisors.card:ℝ) ≤ T) :
    N * rectMass U A p q e F s B ≤ 27*K^8 * (T*C)^3 := by
  let d (u : Row) := (e u).natAbs
  have loc (t : ℕ) (ht : 0 < t) (hle : t ≤ M) :
      (t:ℝ)*(∑ u ∈ U with t ∣ d u*s u, p u) ≤ C := by
    have fil : (U.filter fun u ↦ t ∣ d u*s u) = (U.filter fun u ↦ t ∣ F u) := by
      apply filter_congr; intro u hu; rw [show d u*s u = F u from idKey u hu]
    rw [fil]; exact law t ht hle
  have havg := FlatOverlap.goodFourOverlap U d s p hB hM hC hT hd hs hp hsub loc divcap
  rw [rectMass_disintegrate]
  apply le_trans _ (mul_le_mul_of_nonneg_left havg (show 0 ≤ 27*K^8 by positivity))
  simp only [mul_sum]
  refine sum_le_sum (fun u hu ↦ sum_le_sum (fun v hv ↦ sum_le_sum (fun w hw ↦ sum_le_sum (fun r hr ↦ ?_))))
  have fr := FlatOverlap.factoredWeight d s B p u v w r (hs u hu).1 (hs v hv).1 (hs w hw).1 (hs r hr).1
  have fac : p u * (FlatOverlap.W₂ d s B p u v * (FlatOverlap.W₃ d s B p u v w *
      FlatOverlap.W₄ d s B p u v w r)) = if good4 F B u v w r then p u*p v*p w*p r *
      (LagCongruence.gcd4 (e u) (e v) (e w) (e r).natAbs:ℝ) * ratio4 (s u) (s v) (s w) (s r) else 0 := by
    simpa only [FlatOverlap.pairOK, d, idKey u hu, idKey v hv, idKey w hw, idKey r hr, good4,
      LagCongruence.gcd4, ← cast_div_lcm4 (hs u hu).1 (hs v hv).1 (hs w hw).1 (hs r hr).1, lcm4] using fr
  rw [fac]
  by_cases hg : good4 F B u v w r
  · simp only [if_pos hg]
    have hfix := L.fixed_four hK hH hD scale e hu hv hw hr (Int.natAbs_pos.mp (hd r hr).1)
      (lengths r hr).1 (lengths r hr).2
    have hg0 : 0 ≤ ratio4 (s u) (s v) (s w) (s r) := by unfold ratio4; positivity
    have ha := mul_le_mul_of_nonneg_left hfix
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hp u hu) (hp v hv)) (hp w hw)) (hp r hr)) hg0)
    linarith only [ha]
  · simp [hg]

end Erdos773.FrameRectGood
