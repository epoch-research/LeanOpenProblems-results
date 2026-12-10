import Submission.BlockEntropyStationary

/-!
# Reflected bridges and the actual stationary walk kernel

At the collapsed endpoint/midpoint level the reference reflection is proved to
be exactly the length-`2s` stationary walk, not a PSD replacement for a block.
The half law retains its two endpoint values. Full-path and literal-source
factorization is deliberately kept separate from this kernel calculation.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy
open Finset SimpleGraph StationaryTree

variable {V : Type*} [Fintype V] [Nonempty V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Chapman--Kolmogorov for the existing finite walk kernel. -/
theorem walk_add (k l : ℕ) (x y : V) :
    walkKernel G (k+l) x y = ∑ z, walkKernel G k x z * walkKernel G l z y := by
  induction l generalizing x y with
  | zero => simp [walkKernel]
  | succ l ih =>
    simp only [Nat.add_succ, walkKernel_succ, ih, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    ring

theorem walk_succ_left (k : ℕ) (x y : V) :
    walkKernel G (k+1) x y = ∑ z, transition G x z * walkKernel G k z y := by
  rw [Nat.add_comm, walk_add]
  simp only [walkKernel_one]

/-- Detailed balance extends to every length, without a regular-host assumption. -/
theorem walk_reversible (hG : ∀ v, 0 < G.degree v) (k : ℕ) (x y : V) :
    pi G x * walkKernel G k x y = pi G y * walkKernel G k y x := by
  induction k generalizing x y with
  | zero =>
    by_cases he : x = y
    · subst y; simp [walkKernel]
    · simp [walkKernel, he, Ne.symm he]
  | succ k ih =>
    rw [walkKernel_succ, walk_succ_left, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    calc
      _ = (pi G x * walkKernel G k x z) * transition G z y := by ring
      _ = (pi G z * walkKernel G k z x) * transition G z y := by rw [ih]
      _ = (pi G z * transition G z y) * walkKernel G k z x := by ring
      _ = (pi G y * transition G y z) * walkKernel G k z x := by rw [reversible G hG]
      _ = _ := by ring

/-- Unoriented stationary host marginal. -/
def vertexLaw (hG : ∀ v, 0 < G.degree v) : Law V where
  mass := pi G
  nonneg := pi_nonneg G
  total := sum_pi G hG

/-- The actual endpoint/midpoint joint law of an `s`-step stationary walk. -/
def halfWalk (hG : ∀ v, 0 < G.degree v) (s : ℕ) : Law (V × V) where
  mass z := pi G z.1 * walkKernel G s z.1 z.2
  nonneg z := mul_nonneg (pi_nonneg G _) (walkKernel_nonneg G _ _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_walkKernel G hG, mul_one]
    exact sum_pi G hG

@[simp] theorem halfWalk_left (hG : ∀ v, 0 < G.degree v) (s : ℕ) :
    (halfWalk G hG s).map Prod.fst = vertexLaw G hG := by
  ext x
  change (∑ z : V × V, if z.1 = x then pi G z.1 * walkKernel G s z.1 z.2 else 0) = pi G x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  rw [← Finset.mul_sum, sum_walkKernel G hG, mul_one]

@[simp] theorem halfWalk_mid (hG : ∀ v, 0 < G.degree v) (s : ℕ) :
    (halfWalk G hG s).map Prod.snd = vertexLaw G hG := by
  ext y
  change (∑ z : V × V, if z.2 = y then pi G z.1 * walkKernel G s z.1 z.2 else 0) = pi G y
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq', mem_univ, if_true]
  exact walkKernel_stationary G hG s y

/-- The reference reflected midpoint law is the true stationary walk triple.
It vanishes when the two stored midpoint coordinates disagree. -/
theorem reflection_walk_atom (hG : ∀ v, 0 < G.degree v) (s : ℕ) (z : (V × V) × (V × V)) :
    (halfWalk G hG s).reflection Prod.snd z =
      if z.1.2 = z.2.2 then
        pi G z.1.1 * walkKernel G s z.1.1 z.1.2 * walkKernel G s z.1.2 z.2.1 else 0 := by
  rw [Law.reflection, Law.glue_apply, halfWalk_mid]
  by_cases he : z.1.2 = z.2.2
  · rw [if_pos he, if_pos he]
    change ((pi G z.1.1 * walkKernel G s z.1.1 z.1.2) *
      (pi G z.2.1 * walkKernel G s z.2.1 z.2.2)) / pi G z.1.2 = _
    rw [← he, walk_reversible G hG s z.2.1 z.1.2]
    field_simp [ne_of_gt (pi_pos G hG z.1.2)]
  · simp [he]

/-- After integrating the midpoint, the bridge is exactly `P^(2s)`. -/
theorem reflection_walk_even (hG : ∀ v, 0 < G.degree v) (s : ℕ) (x y : V) :
    (∑ z, (halfWalk G hG s).reflection Prod.snd ((x,z),(y,z))) =
      pi G x * walkKernel G (2*s) x y := by
  simp only [reflection_walk_atom G hG, if_true]
  rw [show 2*s = s+s by omega, walk_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  ring

/-- Every endpoint tilt is supported on the stationary host law when all
host degrees are positive. -/
theorem ac_vertexLaw (hG : ∀ v, 0 < G.degree v) (μ : Law V) : Law.AC μ (vertexLaw G hG) := by
  intro x hx
  exact ((ne_of_gt (pi_pos G hG x)) hx).elim

/-- The reflection entropy identity specialized to the actual `s`-step kernel. -/
theorem kl_even_walk (hG : ∀ v, 0 < G.degree v) (s : ℕ) (μ : Law V) :
    Law.kl (((halfWalk G hG s).rebase Prod.fst μ
      (by simpa using ac_vertexLaw G hG μ)).reflection Prod.snd)
      ((halfWalk G hG s).reflection Prod.snd) =
      2 * Law.kl μ (vertexLaw G hG) -
        Law.kl (((halfWalk G hG s).rebase Prod.fst μ
          (by simpa using ac_vertexLaw G hG μ)).map Prod.snd) (vertexLaw G hG) := by
  have h := Law.kl_reflection (halfWalk G hG s) Prod.fst Prod.snd μ
    (by simpa using ac_vertexLaw G hG μ)
  simpa only [halfWalk_left, halfWalk_mid] using h

end Erdos571.BlockEntropy
