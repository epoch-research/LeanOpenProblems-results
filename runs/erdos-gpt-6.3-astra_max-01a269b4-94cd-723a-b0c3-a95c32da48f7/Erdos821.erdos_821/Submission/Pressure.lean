import Submission.Transfer
import Submission.Stripe
import Submission.Rescale
import Submission.Etest
import Submission.Perron
/-! The estimate for rescaled flows in a dyadic band. -/
noncomputable section
namespace E821.Band
open Finset Real
open scoped Classical
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

structure Pressure (ι : Type) [Fintype ι] [DecidableEq ι]
    (l m B h Z L : ℕ) (T a : ℝ) : Prop where
  hlo : 10 ≤ Z
  ht : 0 ≤ T
  ha : 0 ≤ a
  dmax : ∀ s : b.Labels ι, ∀ A : Finset ι, 2 * b.prod A s ≤ 2^L
  press : ∃ D : ℕ, D ≤ Z ∧
    (∀ (s : b.Labels ι) (T I : Finset ι) (w : ℕ), w ∈ b.shifts B I s → b.move h T I s w < D) ∧
    ∀ W : ℕ, Z ≤ W → ∀ (τ : ℝ) (f g : b.Labels ι → ℤ → ℂ) (F : ℝ),
      (W:ℝ) ≤ F → b.sq (4*W) f ≤ F → b.sq (4*W) g ≤ F → b.boxed (4*W) g →
      (∀ s t, ‖g s t‖ ≤ T) → ‖b.test (b.arc l m B h τ) D (4*W) f g‖ ≤ a*F

variable {l m B h Z L : ℕ} {T a : ℝ}

set_option maxHeartbeats 800000 in
theorem pressure (ok : b.Pressure ι l m B h Z L T a) (x y : ℕ) (hx : Z ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 2*Z) (F G : ℕ → ℂ) (hf : b.invariant F) (hg : b.invariant G) (ht : ∀ n, ‖G n‖ ≤ T)
    (M : ℝ) (hm : 1 ≤ M)
    (hF : ∀ N ≤ 4*(2^L*Z), (∑ n ∈ Icc 1 N, ‖F n‖^2) ≤ N*M)
    (hG : ∀ N ≤ 4*(2^L*Z), (∑ n ∈ Icc 1 N, ‖G n‖^2) ≤ N*M) :
    ‖∑ u ∈ Ico x y, b.flow l m B h F G (b.pigment (ι:=ι) l h) u‖ ≤
      10000 * (1+Real.log ((2^L*Z:ℕ):ℝ)) * y * ((L:ℝ) * (4*a*M)) := by
  obtain ⟨D,hDZ,hD,hop⟩ := ok.press
  have hz := ok.hlo
  have ha := ok.ha
  have hz' : 0 < Z := by omega
  have hl : 2 ≤ (2:ℕ)^L := by
    have hb : b.P.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty] at hn
      have := b.mass
      norm_num [hn] at this
    obtain ⟨p,hp⟩ := hb
    simpa [prod] using ok.dmax (fun _ => ⟨p,hp⟩) ∅
  have hhb := Nat.mul_le_mul_right Z hl
  have hh : 1 ≤ b.L ^ Fintype.card ι := one_le_pow₀ b.mass
  have hp := b.Lpos
  let R := 2^L * Z
  have hw (τ : ℝ) (W : ℕ) (hW : Z ≤ W) (hW' : W ≤ R) :
      ‖∑ t ∈ dy W, b.stripe ι l m B h τ F G t‖ ≤ b.L ^ Fintype.card ι * (4*a*M) := by
    have hwp := hz'.trans_le hW
    have h1 : (W:ℝ) ≤ 4*W*b.L^Fintype.card ι*M := by
      exact (show (W:ℝ) ≤ 4*W by linarith [(Nat.cast_nonneg (α:=ℝ) W)]).trans
        ((le_mul_of_one_le_right (by positivity) hh).trans (le_mul_of_one_le_right (by positivity) hm))
    have hres := hop W hW (-τ) _ _ _ h1
      (b.row_sq W τ F hf M (by linarith) fun N hn => hF N (hn.trans (Nat.mul_le_mul_left _ hW')))
      (b.col_sq W G hg M (by linarith) fun N hn => hG N (hn.trans (Nat.mul_le_mul_left _ hW')))
      (b.col_boxed _ _) (b.col_sup _ _ T ok.ht ht)
    rw [b.stripe_test l m B h D W hwp (hDZ.trans hW) hD, norm_mul, Complex.norm_natCast] at hres
    exact le_of_mul_le_mul_left (hres.trans_eq (by ring)) (show (0:ℝ)< W by positivity)
  have hst (τ : ℝ) (j : ℕ) (hj : j ≤ L) :
      ‖∑ t ∈ Ico Z (2^j*Z), b.stripe ι l m B h τ F G t‖ ≤
        j * (b.L^Fintype.card ι * (4*a*M)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz0 : Z ≤ 2^j*Z := Nat.le_mul_of_pos_left _ (by positivity)
      have hzw : 2^j*Z ≤ 2^(j+1)*Z := by gcongr; norm_num; omega
      rw [← sum_Ico_consecutive _ hz0 hzw, pow_succ',mul_assoc]
      refine (norm_add_le ..).trans ((add_le_add (ih (by omega))
        (hw τ (2^j*Z) hz0 (hzw.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj))))).trans_eq ?_)
      push_cast; ring
  have hbound (τ : ℝ) := hst τ L le_rfl
  simp only [b.rescale Z _ _ _ _ _ hz' _ _ _ hf hg, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg b.Lpos.le, mul_left_comm (L:ℝ) (b.L^Fintype.card ι)] at hbound
  have hm0 : 0 < M := by linarith
  refine le_trans (le_of_eq ?_) (perron R x y (by unfold R; omega) (by omega) hxy
    (hy.trans hhb) (b.flow l m B h F G (b.restrictInk (ι:=ι) Z R l h)) _ (by positivity)
    (fun τ => le_of_mul_le_mul_left (hbound τ) (pow_pos hp _)))
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun u hu => ?_
  have hc (s : b.Labels ι) (T : Finset ι) : b.prod Tᶜ s * u ∈ Ico Z R := by
    have hu' := mem_Ico.mp hu
    refine mem_Ico.mpr ⟨hx.trans (hu'.1.trans (Nat.le_mul_of_pos_left _ (b.prod_pos _ _))), ?_⟩
    calc
      _ < b.prod Tᶜ s * (2*Z) := Nat.mul_lt_mul_of_pos_left (hu'.2.trans_le hy) (b.prod_pos _ _)
      _ = 2 * b.prod Tᶜ s * Z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ok.dmax _ _)
  simp only [flow,strand,restrictInk,hc,if_true]
end E821.Band
