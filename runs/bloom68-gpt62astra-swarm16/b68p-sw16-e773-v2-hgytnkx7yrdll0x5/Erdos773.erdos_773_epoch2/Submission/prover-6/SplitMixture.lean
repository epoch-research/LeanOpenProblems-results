import Submission.SplitGram

/-! Termwise completion of two independently signed atomic mixtures. -/
namespace Erdos773.SplitPSD
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def mix (w : ι → ℂ) (F : ι → Side) : Side := fun u v ↦ ∑ i, w i * F i u v
def mixLift (w : ι → ℂ) (H : ι → LiftSide) : LiftSide := fun p ↦ mix w (fun i ↦ H i p)
def mass (w : ι → ℂ) : ℝ := ∑ i, ‖w i‖

theorem pair_expand (a : ι → ℂ) (b : κ → ℂ) (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, a i * f i) * conj (∑ j, b j * g j) =
      ∑ i, ∑ j, a i * conj (b j) * (f i * conj (g j)) := by
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem rect_mix (S V : ℕ) (w : ι → ℂ) (F : ι → Side) :
    rect S V (mix w F) = ∑ i, w i * rect S V (F i) := by
  simp [rect_eq_expect, mix, expect_sum_comm, ←mul_expect]

theorem poolPair_mix (P : Finset ℕ) (S V : ℕ) (a : ι → ℂ) (b : κ → ℂ)
    (F : ι → Side) (G : κ → Side) :
    poolPair P S V (mix a F) (mix b G) =
      ∑ i, ∑ j, a i * conj (b j) * poolPair P S V (F i) (G j) := by
  simp only [poolPair, rect_eq_expect, mix, pair_expand, expect_sum_comm, ←mul_expect]

theorem relPair_mix (P : Finset ℕ) (S V : ℕ) (a : ι → ℂ) (b : κ → ℂ)
    (F : ι → LiftSide) (G : κ → LiftSide) :
    relPair P S V (mixLift a F) (mixLift b G) =
      ∑ i, ∑ j, a i * conj (b j) * relPair P S V (F i) (G j) := by
  simp only [relPair,rect_eq_expect,mixLift,mix,pair_expand,expect_sum_comm,←mul_expect]

/-- Absolute error of an arbitrary signed/complex mixture, using its actual coefficient mass. -/
theorem mix_err (w : ι → ℂ) {z y : ι → ℂ} {E : ℝ} (h : ∀ i, ‖z i - y i‖ ≤ E) :
    ‖(∑ i, w i * z i) - ∑ i, w i * y i‖ ≤ mass w * E := by
  rw [←sum_sub_distrib]; simp_rw [←mul_sub]; unfold mass; rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

theorem pair_mix_err (P : Finset ℕ) (S V : ℕ) (a : ι → ℂ) (b : κ → ℂ)
    {F : ι → Side} {G : κ → Side} {H : ι → LiftSide} {J : κ → LiftSide} {E : ℝ}
    (h : ∀ i j, ‖poolPair P S V (F i) (G j) - relPair P S V (H i) (J j)‖ ≤ E) :
    ‖poolPair P S V (mix a F) (mix b G) - relPair P S V (mixLift a H) (mixLift b J)‖ ≤
      mass a * mass b * E := by
  rw [poolPair_mix,relPair_mix,mul_assoc]
  simp_rw [mul_assoc,←mul_sum]
  apply mix_err
  intro i
  have q := mix_err (fun j ↦ conj (b j)) (h i)
  simpa [mass] using q

theorem one_mix_err (S V p : ℕ) (w : ι → ℂ) {F : ι → Side} {H : ι → LiftSide} {E : ℝ}
    (h : ∀ i, ‖rect S V (H i p) - trueOne S V p (F i)‖ ≤ E) :
    ‖rect S V (mixLift w H p) - trueOne S V p (mix w F)‖ ≤ mass w * E := by
  simp only [mixLift,trueOne,rect_mix]
  exact mix_err w h

theorem poolPair_sub_relPair_of_rows (P : Finset ℕ) (hP : P.Nonempty) (S V : ℕ)
    (F G : Side) (H J : LiftSide) {E : ℝ}
    (h : ∀ m∈P, ∀ n∈P, ‖rect (S/(m*n)) V (fun t h ↦ F ((m:ℤ)*t) ((n:ℤ)*h) *
        conj (G ((n:ℤ)*t) ((m:ℤ)*h))) - rect S V (fun x y ↦ H n x y * conj (J m x y))‖ ≤ E) :
    ‖poolPair P S V F G - relPair P S V H J‖ ≤ E :=
  norm_expect_sub_le P hP (fun m hm ↦ norm_expect_sub_le P hP (h m hm))

/-- The complete finite positivity transfer after the termwise estimates: the one-side
mean may come from a real product of two different signed words, with no pointwise sign. -/
theorem mixture_lower (P : Finset ℕ) (hP : P.Nonempty) (S V : ℕ) (w : ι → ℂ)
    (F : ι → Side) (H : ι → LiftSide) {E₁ E₄ L : ℝ} (hL : 0 ≤ L)
    (hfour : ∀ i j, ‖poolPair P S V (F i) (F j) - relPair P S V (H i) (H j)‖ ≤ E₄)
    (hone : ∀ p∈P, ∀ i, ‖rect S V (H i p) - trueOne S V p (F i)‖ ≤ E₁)
    (hlower : ∀ p∈P, L + mass w * E₁ ≤ (trueOne S V p (mix w F)).re) :
    L^2 - (mass w)^2*E₄ ≤ (poolPair P S V (mix w F) (mix w F)).re := by
  let H' := mixLift w H
  have hlin (p : ℕ) (hp : p∈P) : L ≤ (rect S V (H' p)).re := by
    have hx := one_mix_err S V p w (hone p hp)
    have hr := (abs_le.mp (Complex.abs_re_le_norm (rect S V (H' p) - trueOne S V p (mix w F)))).1
    rw [Complex.sub_re] at hr
    change ‖rect S V (H' p) - trueOne S V p (mix w F)‖ ≤ _ at hx
    linarith [hlower p hp]
  have hav : L ≤ ‖𝔼 p∈P, rect S V (H' p)‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [expect_re]; exact le_expect hP hlin
  have hsq := (pow_le_pow_left₀ hL hav 2).trans (relPair_psd P S V H')
  have h4 := pair_mix_err P S V w w hfour
  have hf := (abs_le.mp (Complex.abs_re_le_norm (poolPair P S V (mix w F) (mix w F) - relPair P S V H' H'))).1
  change ‖poolPair P S V (mix w F) (mix w F) - relPair P S V H' H'‖ ≤ _ at h4
  rw [Complex.sub_re] at hf
  rw [sq (mass w)]
  linarith only [hsq,hf,h4]

end
end Erdos773.SplitPSD
