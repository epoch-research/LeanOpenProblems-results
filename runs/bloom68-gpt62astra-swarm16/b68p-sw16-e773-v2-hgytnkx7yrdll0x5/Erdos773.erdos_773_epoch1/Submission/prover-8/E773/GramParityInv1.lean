import Submission.E773.ParitySlice1
import Submission.E773.PairMajor1
import Submission.E773.WeylInv
import Submission.E773.ChirpLinear3

/-! # Major coefficients of a visible equal-parity atom pair

The inverse is at the root scale itself, with no prime distribution or
separation condition. The two interval inverse tests are applied before
clearing the denominators of the independent coefficients. A parity twist
may double the denominator of a linear coefficient only.
-/
noncomputable section
namespace E773.Gram
open Finset Erdos773

private lemma chirp_dir (α β : ℝ) (n : ℤ) :
    chirp α β n = Dirichlet.e (α * (n:ℝ)^2 + β * n) := by
  simp only [chirp, E773.e, Dirichlet.e_eq_exp_I_mul, mul_comm Complex.I]

private lemma enlarge {d c : ℝ} (k n : ℕ) (hd : 2 ≤ d) (hc : c ≤ 2^k) :
    c*d^n ≤ d^(k+n) := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by norm_num) hd _))
    (pow_nonneg (by linarith) _)

/-- Remove the possible half-twist, converting to the weighted-error convention for the Gram. -/
private lemma maj_of_shift {Y K j : ℕ} {H x s : ℝ} (hY : 0 < Y) (hs : s=0 ∨ s=1/2)
    (h : ChirpLinear3.Major j (rootN Y) H (x+s)) (hK : 2*H ≤ (K:ℝ)) : Maj Y K j x := by
  obtain ⟨q,hq,hq',k,hk⟩ := h
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hN : (0:ℝ) < rootN Y := by unfold rootN; positivity
  have hbound := (le_div_iff₀ (pow_pos hN j)).mp hk
  rcases hs with rfl|rfl
  · refine ⟨q,by omega,?_,k,?_⟩
    · exact_mod_cast (show (q:ℝ) ≤ K by linarith)
    · rw [add_zero] at hbound; linarith only [hbound,hK,hq',hq0]
  · refine ⟨2*q,by positivity,?_,2*k-(q:ℤ),?_⟩
    · exact_mod_cast (show 2*(q:ℝ) ≤ K by linarith)
    · have eq : x-((2*k-(q:ℤ):ℤ):ℝ)/(2*q:ℕ) = x+1/2-(k:ℝ)/q := by
        push_cast
        field_simp [hq0.ne']; ring
      rw [eq]; linarith only [hbound,hK,hq',hq0]

/-- An extracted one-variable peak at `N/(8D)` forces both coefficients major,
with a fixed power of `D` and the original, unshifted linear phase. -/
theorem atomMaj_of_intervalPeak {Y D : ℕ} {a : Atom} (hY : 0 < Y) (hD : 2 ≤ D)
    (h : IntervalPeak Y D a) : Maj Y (D^100) 2 a.1 ∧ Maj Y (D^100) 1 a.2 := by
  obtain ⟨s,z,hs,hbox,hbig⟩ := h
  have hN : (0:ℝ) < rootN Y := by unfold rootN; positivity
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hE : (2:ℝ) ≤ 8*(D:ℝ) := by linarith
  obtain ⟨q,hq,hqC,hqα⟩ := WeylInv.inverse_quadratic_exp
    (C:=1) (E:=8*(D:ℝ)) (α:=a.1) (β:=a.2+s) (a:=z) le_rfl hE hN (by simp) hbig
  have hQ : 40*(1*(8*(D:ℝ)))^2 ≤ (D:ℝ)^65 := by
    calc
      _ = 2560*(D:ℝ)^2 := by ring
      _ ≤ _ := enlarge 63 2 hd (by norm_num)
  have hA : 5120000*1^8*(8*(D:ℝ))^10 ≤ (D:ℝ)^65 := by
    calc
      _ = (5120000*8^10)*(D:ℝ)^10 := by ring
      _ ≤ _ := enlarge 55 10 hd (by norm_num)
  have hα : ChirpLinear3.Major 2 (rootN Y) ((D:ℝ)^65) a.1 :=
    ChirpLinear3.Major.of_distToInt hq (hqC.trans hQ)
      (hqα.trans (div_le_div_of_nonneg_right hA (sq_nonneg _)))
  have hβ := ChirpLinear3.major_linear_Ico (a:=z) (b:=z+(rootN Y:ℤ)) (C:=1) le_rfl
    (show 1 ≤ 8*(D:ℝ) by linarith only [hE]) hN hα (fun i hi => (hbox i hi).trans_eq (one_mul _).symm)
    (show _ ≤ ‖∑ i ∈ Ico z (z+(rootN Y:ℤ)), Dirichlet.e (a.1*(i:ℝ)^2+(a.2+s)*i)‖ by
      simpa only [chirp_dir] using hbig)
  constructor
  · apply maj_of_shift (s:=0) hY (Or.inl rfl) (by simpa only [add_zero] using hα)
    push_cast
    exact enlarge 35 65 hd (by norm_num)
  · apply maj_of_shift hY hs hβ
    push_cast
    calc
      _ = 131072*(D:ℝ)^67 := by ring
      _ ≤ _ := enlarge 33 67 hd (by norm_num)

set_option exponentiation.threshold 500 in
/-- A large independent equal-parity pair mean forces retention of the pair,
and major `tau` at the quadratic scale, even with the *same* denominator. -/
theorem parityTarget_large_common {Y D : ℕ} {b : Pair} (hY : 0 < Y) (hD : 2 ≤ D)
    (h : 1/(D:ℝ) ≤ ‖parityTarget Y b‖) : ∃ (r : Rat3), fits Y (D^400) b r ∧
      ∃ t : ℤ, |tau b-(t:ℝ)/(r.q:ℝ)| *(rootN Y:ℝ)^2 ≤ ((D^400 : ℕ):ℝ) := by
  obtain ⟨h₁,h₂⟩ := parityTarget_intervals hY hD h
  obtain ⟨q₁,l₁⟩ := atomMaj_of_intervalPeak hY hD h₁
  obtain ⟨q₂,l₂⟩ := atomMaj_of_intervalPeak hY hD h₂
  have hH : 2 ≤ D^100 := hD.trans (Nat.le_pow (by decide))
  rw [show D^400=(D^100)^4 from pow_mul D 100 4]
  exact pair_fits_common_of_atomMaj hH q₁ l₁ q₂ l₂

/-- Gram input for the independent pair mean, with an absolute height exponent. -/
theorem parityTarget_large_major {Y D : ℕ} {b : Pair} (hY : 0 < Y) (hD : 2 ≤ D)
    (h : 1/(D:ℝ) ≤ ‖parityTarget Y b‖) :
    (∃ r, fits Y (D^400) b r) ∧ Maj Y (D^400) 2 (tau b) := by
  obtain ⟨r,hr,t,ht⟩ := parityTarget_large_common hY hD h
  exact ⟨⟨r,hr⟩,r.q,r.q_pos,hr.1,t,ht⟩

end E773.Gram
