import Submission.E773.Laws
import Submission.E773.GramPositive

/-!
# From a common finite model to `E773.GramLaw`

The two tested statistics of `Model` are the rectangular mean and the **signed** real
part of its square-normalized off-diagonal Gram sum. We undo the lattice and pair
normalizations before reducing the diagonal and approximation errors to `1/K`.
The model supply in the final theorem is a hypothesis, not a construction.
-/

namespace E773.GramFinish
noncomputable section
open GramPositive

/-- Common two-dimensional lattice on which every row is evaluated. -/
def modelBox (N : ℕ) : Finset Ang := box (2*N) ×ˢ box (2*N)

/-- Conversion from the physical denominator `N²` to the lattice cardinality. -/
def boxMass (N : ℕ) : ℝ := (N : ℝ)^2 / (modelBox N).card

/-- Mass of the ordered distinct pairs when the denominator is `#I²`. -/
def pairMass {ι : Type*} (I : Finset ι) : ℝ := ((I.card : ℝ)-1) / I.card

theorem modelBox_card (N : ℕ) : (modelBox N).card = (4*N+1)^2 := by
  have h : (box (2*N)).card = 4*N+1 := by rw [box, Int.card_Icc]; omega
  rw [modelBox, Finset.card_product, h, sq]

theorem modelBox_nonempty (N : ℕ) : (modelBox N).Nonempty :=
  Finset.card_pos.mp (by rw [modelBox_card]; positivity)

theorem boxMass_bounds {N : ℕ} (hN : 1 ≤ N) : 1/25 ≤ boxMass N ∧ boxMass N ≤ 1 := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [boxMass, modelBox_card]
  push_cast
  have hd : 0 < (4*(N:ℝ)+1)^2 := by positivity
  constructor
  · apply (le_div_iff₀ hd).mpr
    have h := pow_le_pow_left₀ (show 0 ≤ 4*(N:ℝ)+1 by positivity)
      (show 4*(N:ℝ)+1 ≤ 5*N by linarith) 2
    linarith only [h]
  · apply (div_le_iff₀ hd).mpr
    simpa only [one_mul] using pow_le_pow_left₀ (Nat.cast_nonneg N)
      (show (N:ℝ) ≤ 4*N+1 by linarith) 2

theorem pairMass_bounds {ι : Type*} {I : Finset ι} (hn : 2 ≤ I.card) :
    1/2 ≤ pairMass I ∧ pairMass I ≤ 1 := by
  have h : 2 ≤ (I.card : ℝ) := by exact_mod_cast hn
  have hp : 0 < (I.card : ℝ) := by linarith
  exact ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩

/-- This reindexing uses the actual prime-band fibers; it does not require the
angle values (or their sum) to be nonnegative. -/
theorem offAvg_spin {l : ℕ} (B : PrimeBand l) (F : Ang → ℝ) :
    offAvg B.reps (fun p => F (spin p.1 p.2)) = pairMass B.reps * avg B.angles F := by
  unfold PrimeBand.angles
  rw [← offDiag_eq_filter]
  exact offAvg_eq_angle_mean B.reps absAngle (absAngle_fiber_two B.reps B.prime B.norm_inj) F

/-- Model-to-data interface. The error is on the aggregate, not on every index or
ordered pair, and `G` is not assumed real. -/
structure Model {l : ℕ} (B : PrimeBand l) (g h : RF) (K : ℕ) (ε : ℝ)
    (G : Ang → Ang → ℂ) : Prop where
  sup : ∀ i ∈ B.reps, ∀ z ∈ modelBox (bigN l), ‖G i z‖ ≤ (K : ℝ)^2
  mean_close : ‖jointMean B.reps (modelBox (bigN l)) G -
    ((boxMass (bigN l) * (mean (bigN l) g * mean (bigN l) h) : ℝ) : ℂ)‖ ≤ ε
  pair_close : |offGram B.reps (modelBox (bigN l)) G - boxMass (bigN l) * pairMass B.reps *
    avg B.angles (fun a => form (bigN l) a g g h h)| ≤ ε

theorem Model.mono {l K : ℕ} {B : PrimeBand l} {g h : RF} {G : Ang → Ang → ℂ} {ε δ : ℝ}
    (hm : Model B g h K ε G) (he : ε ≤ δ) : Model B g h K δ G :=
  ⟨hm.sup, hm.mean_close.trans he, hm.pair_close.trans he⟩

/-- Exact mass factors for arbitrary finite index and model sets and independent
mean/pair errors. The `1/t` rescales the *whole* signed comparison. -/
theorem finite_lower {ι ζ : Type*} {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {H c t μ S ε δ : ℝ} (hI : I.Nonempty) (hZ : Z.Nonempty) (hc : 0 < c) (ht : 0 < t)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ H) (hm : ‖jointMean I Z G - ((c*μ : ℝ) : ℂ)‖ ≤ ε)
    (hp : |offGram I Z G - c*t*S| ≤ δ) :
    c/t * μ^2 - (2*c*|μ| *ε + H^2/(I.card:ℝ) + δ)/(c*t) ≤ S := by
  have hd := (norm_le_insert (jointMean I Z G) ((c*μ : ℝ) : ℂ)).trans (add_le_add (le_refl _) hm)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc] at hd
  have lin (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b+ε) : a^2 - 2*a*ε ≤ b^2 := by
    nlinarith only [sq_nonneg (b-a), mul_nonneg ha (sub_nonneg.mpr hab)]
  have hs := lin _ _ (mul_nonneg hc.le (abs_nonneg μ)) hd
  rw [mul_pow, sq_abs] at hs
  calc
    _ = (c^2*μ^2 - (2*c*|μ| *ε + H^2/(I.card:ℝ) + δ))/(c*t) := by
      rw [sub_div]; congr 1; field_simp
    _ ≤ S := (div_le_iff₀ (mul_pos hc ht)).mpr (by
      linarith only [hs, offGram_ge_jointMean hI hZ hG, (abs_le.mp hp).2])

/-- Uniform reading of `finite_lower` in the lattice mass range. The mean error loses
only `4*|μ|`, since its linear term already contains the lattice mass. -/
theorem finite_lower_box {ι ζ : Type*} {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {H c t μ S ε δ : ℝ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hc : 1/25 ≤ c) (ht : 1/2 ≤ t) (ht₁ : t ≤ 1)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ H) (hm : ‖jointMean I Z G - ((c*μ : ℝ) : ℂ)‖ ≤ ε)
    (hp : |offGram I Z G - c*t*S| ≤ δ) :
    1/25 * μ^2 - (4*|μ| *ε + 50*(H^2/(I.card:ℝ) + δ)) ≤ S := by
  have hc₀ : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hε : 0 ≤ ε := (norm_nonneg _).trans hm
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hp
  have hs : 1/25 ≤ c/t := hc.trans ((le_div_iff₀ ht₀).mpr (mul_le_of_le_one_right hc₀.le ht₁))
  have ha : 2*c ≤ 4*(c*t) := by linarith only [mul_le_mul_of_nonneg_left ht hc₀.le]
  have hb : 1 ≤ 50*(c*t) := by
    linarith only [mul_le_mul hc ht (by norm_num : (0:ℝ) ≤ 1/2) hc₀.le]
  have herr : (2*c*|μ| *ε + H^2/(I.card:ℝ) + δ)/(c*t) ≤ 4*|μ| *ε + 50*(H^2/I.card + δ) := by
    apply (div_le_iff₀ (mul_pos hc₀ ht₀)).mpr
    linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (abs_nonneg μ) hε),
      mul_le_mul_of_nonneg_right hb (add_nonneg (div_nonneg (sq_nonneg H) (Nat.cast_nonneg I.card)) hδ)]
  exact (sub_le_sub (mul_le_mul_of_nonneg_right hs (sq_nonneg μ)) herr).trans
    (finite_lower hI hZ hc₀ ht₀ hG hm hp)

/-- On `pos N`, the support hypothesis turns the physical denominator `N` into
the number of summands, so Jensen has constant one (also when `N=0`). -/
theorem mean_sq_le_l2sq {N : ℕ} {f : RF} (hf : supp (pos N) f) :
    (mean N f)^2 ≤ l2sq N f := by
  have hc : (pos N).card = N := by rw [pos, Int.card_Icc]; simp
  have hsub : pos N ⊆ box N := by
    intro n hn; simp only [pos, box, Finset.mem_Icc] at hn ⊢; omega
  have h₁ := Finset.sum_subset (f := f) hsub (fun n _ hn => hf n hn)
  have h₂ := Finset.sum_subset (f := fun n => f n ^ 2) hsub (fun n _ hn => by simp [hf n hn])
  simpa only [l2sq, mean, ← h₁, ← h₂, hc] using
    (sum_div_card_sq_le_sum_sq_div_card (s := pos N) (f := f))

theorem abs_mean_le_two {N : ℕ} {f : RF} (hf : supp (pos N) f) (h₂ : l2sq N f ≤ 4) :
    |mean N f| ≤ 2 := abs_le_of_sq_le_sq (by norm_num; exact (mean_sq_le_l2sq hf).trans h₂) (by norm_num)

/-- Only the density `l² ≤ K J` is needed for the size and inverse-cardinality bounds. -/
theorem enough_card {l K : ℕ} {B : PrimeBand l} (hen : B.enough K) (hK : 2 ≤ K) (hl : K ≤ l) :
    2 ≤ B.reps.card := by
  have hh : l*l ≤ K*B.reps.card := by simpa only [PrimeBand.enough, short, sq] using hen
  exact hK.trans (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul hl hl).trans hh) (by omega))

theorem enough_one_div_card {l K : ℕ} {B : PrimeBand l} (hen : B.enough K) (hl : 0 < l) :
    1/(B.reps.card:ℝ) ≤ (K:ℝ)/(l:ℝ)^2 := by
  have hh : l^2 ≤ K*B.reps.card := hen
  have hn : 0 < B.reps.card := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.mul_zero] at hh
    exact (not_le_of_gt (pow_pos hl 2)) hh
  have hhr : (l:ℝ)^2 ≤ (K:ℝ)*B.reps.card := by exact_mod_cast hh
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr hn) (pow_pos (Nat.cast_pos.mpr hl) 2)).mpr
    (by simpa only [one_mul] using hhr)

/-- Consequence of an individual model, with no scale separation yet. -/
theorem Model.lower {l K : ℕ} {B : PrimeBand l} {g h : RF} {G : Ang → Ang → ℂ} {ε : ℝ}
    (hm : Model B g h K ε G) (hN : 1 ≤ bigN l) (hI : 2 ≤ B.reps.card)
    (hg : supp (pos (bigN l)) g) (hh : supp (pos (bigN l)) h)
    (hg₂ : l2sq (bigN l) g ≤ 4) (hh₂ : l2sq (bigN l) h ≤ 4) :
    1/25 * (mean (bigN l) g * mean (bigN l) h)^2 -
      (66*ε + 50*((K:ℝ)^4/B.reps.card)) ≤ avg B.angles (fun a => form (bigN l) a g g h h) := by
  have ht := pairMass_bounds hI
  have hfin := finite_lower_box (Finset.card_pos.mp (by omega : 0 < B.reps.card))
    (modelBox_nonempty _) (boxMass_bounds hN).1 ht.1 ht.2 hm.sup hm.mean_close hm.pair_close
  have hμ : |mean (bigN l) g * mean (bigN l) h| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_mean_le_two hg hg₂) (abs_mean_le_two hh hh₂) (abs_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  rw [← pow_mul] at hfin
  linarith only [hfin, mul_le_mul_of_nonneg_right hμ ((norm_nonneg _).trans hm.mean_close)]

/-- `l ≥ K^(A+8)` pays for both the error `K^A/l` and the omitted diagonal.
The latter is bounded using `1/J ≤ K/l²`, not by dropping off-diagonal signs. -/
theorem model_budget {A l K J : ℕ} {ε : ℝ} (hK : 2 ≤ K) (hroom : K^(A+8) ≤ l)
    (hε : ε ≤ (K:ℝ)^A/l) (hJ : 1/(J:ℝ) ≤ (K:ℝ)/(l:ℝ)^2) :
    66*ε + 50*((K:ℝ)^4/J) ≤ (K:ℝ)⁻¹ := by
  have hk : 0 < K := by omega
  have hk₁ : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr ((pow_pos hk _).trans_le hroom)
  have h₅ : (K:ℝ)^5 ≤ l := by
    exact_mod_cast (Nat.pow_le_pow_right hk (show 5 ≤ A+8 by omega)).trans hroom
  have hdiag : (K:ℝ)^4/(J:ℝ) ≤ 1/(l:ℝ) := calc
    _ = (K:ℝ)^4 * (1/(J:ℝ)) := by ring
    _ ≤ (K:ℝ)^4 * ((K:ℝ)/(l:ℝ)^2) := mul_le_mul_of_nonneg_left hJ (by positivity)
    _ = (K:ℝ)^5/(l:ℝ)^2 := by ring
    _ ≤ 1/l := (div_le_div_iff₀ (pow_pos hl 2) hl).mpr (by
      linarith only [mul_le_mul_of_nonneg_right h₅ hl.le])
  have h₇ : 116 ≤ K^7 := (show 116 ≤ 2^7 by decide).trans (Nat.pow_le_pow_left hK 7)
  have hh : 116*K^(A+1) ≤ l := calc
    _ ≤ K^7*K^(A+1) := Nat.mul_le_mul_right _ h₇
    _ = K^(A+8) := by rw [← pow_add]; congr 1; omega
    _ ≤ l := hroom
  have hfin : 116*((K:ℝ)^A/l) ≤ (K:ℝ)⁻¹ := by
    rw [← mul_div_assoc, inv_eq_one_div]
    apply (div_le_div_iff₀ hl (Nat.cast_pos.mpr hk)).mpr
    rw [one_mul, mul_assoc, ← pow_succ]
    exact_mod_cast hh
  have h₁ : 1/(l:ℝ) ≤ (K:ℝ)^A/l := div_le_div_of_nonneg_right (one_le_pow₀ hk₁) hl.le
  linarith only [hε, hdiag.trans h₁, hfin]

/-- Pointwise GramLaw bound at an explicit level, allowing an arbitrary error
majorized by the stated polynomial-scale budget. No `Cheap` expansions are used. -/
theorem gram_bound_of_model {l K A : ℕ} {B : PrimeBand l} {g h : RF} {ε : ℝ} {G : Ang → Ang → ℂ}
    (hm : Model B g h K ε G) (hK : 2 ≤ K) (hen : B.enough K) (hl : K^(A+8) ≤ l)
    (hg : supp (pos (bigN l)) g) (hh : supp (pos (bigN l)) h)
    (hg₂ : l2sq (bigN l) g ≤ 4) (hh₂ : l2sq (bigN l) h ≤ 4) (hε : ε ≤ (K:ℝ)^A/l) :
    1/25 * (mean (bigN l) g * mean (bigN l) h)^2 - (K:ℝ)⁻¹ ≤
      avg B.angles (fun a => form (bigN l) a g g h h) := by
  have hk : 0 < K := by omega
  have hKl : K ≤ l := calc
    K = K^1 := (pow_one _).symm
    _ ≤ K^(A+8) := Nat.pow_le_pow_right hk (by omega)
    _ ≤ l := hl
  have hl₀ := hk.trans_le hKl
  have hlo := hm.lower (show 0 < bigN l from pow_pos hl₀ _) (enough_card hen hK hKl) hg hh hg₂ hh₂
  exact (sub_le_sub le_rfl (model_budget hK hl hε (enough_one_div_card hen hl₀))).trans hlo

/-- The analytic input. `S` is the level threshold exponent; `A` is the error
exponent. For an error bound `ε ≤ K^A/l` use `Model.mono`. -/
def ModelSupply (S A : ℕ) : Prop := ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^S ≤ l →
  ∀ g h : RF, supp (pos (bigN l)) g → supp (pos (bigN l)) h →
  l2sq (bigN l) g ≤ 4 → l2sq (bigN l) h ≤ 4 → Cheap (bigN l) g K → Cheap (bigN l) h K →
  ∃ G : Ang → Ang → ℂ, Model B g h K ((K:ℝ)^A/l) G

/-- Existence of normalized models with any fixed polynomial losses suffices for
the literal `E773.GramLaw`, with exponent `max S (A+8)` and constant `1/25`. -/
theorem gramLaw_of_models {S A : ℕ} (models : ModelSupply S A) : GramLaw := by
  refine ⟨max S (A+8), 1/25, by norm_num, ?_⟩
  intro l K B hbudget hen hl g h hg hh hg₂ hh₂ cg ch
  have hk : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hbudget.1
  obtain ⟨G, hm⟩ := models l K B hbudget hen ((Nat.pow_le_pow_right hk (le_max_left _ _)).trans hl)
    g h hg hh hg₂ hh₂ cg ch
  exact gram_bound_of_model hm hbudget.1 hen ((Nat.pow_le_pow_right hk (le_max_right _ _)).trans hl)
    hg hh hg₂ hh₂ le_rfl

end
end E773.GramFinish
