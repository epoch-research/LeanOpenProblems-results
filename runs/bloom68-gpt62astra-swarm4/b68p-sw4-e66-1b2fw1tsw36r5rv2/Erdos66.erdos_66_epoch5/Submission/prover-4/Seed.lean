import Submission.BranchSplitter
import Submission.BlockColor
import Submission.RawPrimes
import Submission.RawRadius
import Submission.RawSplit
import Submission.RawFlat

/-! # Prime-field masks with flat tag averages and a small branch palette -/

namespace Erdos66.RawMask
open Finset Filter

private theorem eval_radius_ne {K a eta : ℕ} {eps : Fin K → ℤ}
    (A : RadiusData K a eta eps) {p : ℕ} [Fact p.Prime] (φ : A.carrier →+* ZMod p)
    (hp : 2 * (a + K + eta + A.D) < p) (i : Fin K × Fin K) : φ (A.beta i) ≠ 0 := by
  obtain ⟨hp', he, hd⟩ := A.bounds_of_large hp
  have h := A.sq_of_eval φ i.1 i.2
  have hn : (A.D : ZMod p)^2 * ↑(a + i.2.val) * (eta : ZMod p)^(A.e i.1+A.e i.2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hd) (tagSlope_ne_zero A.a_pos hp' i.2)) (pow_ne_zero _ he)
  intro hz
  apply hn
  simpa [hz] using h.symm

/-- Every sufficiently large logarithmic prime window contains a realizable raw mask.
The small palette is used on the *first* abscissa of a represented target; symmetry
then supplies the corresponding bound on the other endpoint. -/
theorem exists_seed (K h : ℕ) (hh : 4 ≤ h) :
    ∀ᶠ x : ℝ in atTop, ∃ (p L : ℕ) (hp : Fact p.Prime),
      x < (p:ℝ) ∧ (p:ℝ) < x^8 ∧ 0 < L ∧ L^(h^2) ≤ p^10 ∧
      Nonempty (@Seed p K L (6 * h) hp (56 * (K:ℝ)^(3/4:ℝ))) := by
  classical
  obtain ⟨eps, he, hflat⟩ := exists_antiSigns_rpow K
  obtain ⟨a, eta, q, b, A, _, hq, hb, _, hc, hap⟩ := exists_radiusData_on_progression K eps he
  obtain ⟨C, T, N, hC, hT, hsplit⟩ := Branch.splitter_of_scalar A.carrier A.beta
  let d := h^2
  have hd : 8 < d := by dsimp [d]; nlinarith
  let B := max (max N 2) (2 * (a + K + eta + A.D))
  filter_upwards [eventually_exists_splitter_primes hq hb hc hd hC hT B] with x hx
  obtain ⟨p,r,hp,hr,hpx,hxp,hBp,hBr,hpb,hrb,hrp,hcrit,hpal⟩ := hx
  letI := Fact.mk hp
  letI := Fact.mk hr
  have hpbig := lt_of_le_of_lt (le_max_right ..) hBp
  have hrbig := lt_of_le_of_lt (le_max_right ..) hBr
  have hNr := lt_of_le_of_lt (le_trans (le_max_left N 2) (le_max_left ..)) hBr
  have hr2 := lt_of_le_of_lt (le_trans (le_max_right N 2) (le_max_left ..)) hBr
  obtain ⟨_, hps, ⟨φ⟩⟩ := hap p hpb
  obtain ⟨_, _, ⟨ψ⟩⟩ := hap r hrb
  obtain ⟨g, hg⟩ := exists_blockColor (r := r) (Nat.ne_of_gt hr2) (by omega : 0<h) (le_refl d)
  have hcolor (X W : Fin d → ZMod r) (hw : W ≠ 0) :
      (univ.filter fun s : ZMod r => g (X+s • W) = g (X-s • W)).card ≤ 2*h := by
    simpa only [sub_eq_add_neg, neg_smul] using ((hg X W hw).2.trans (Nat.sub_le _ _))
  obtain ⟨f, hf⟩ := hsplit hNr hrp hcrit φ ψ ⟨g,hcolor⟩
  obtain ⟨hpL, hηp, hDp⟩ := A.bounds_of_large hpbig
  obtain ⟨hrL, hηr, hDr⟩ := A.bounds_of_large hrbig
  refine ⟨p, T^d*r, inferInstance, hpx, hxp, mul_pos (pow_pos hT _) hr.pos, hpal, ⟨{
    off := a, off_pos := A.a_pos, large := hpL, col := fun i x => f (x/(a+i.val)),
    few := roots_card_le A.a_pos hpL,
    flat := fun H X Y => (flat_from_signs A.a_pos hpL eps hps H X Y).trans (hflat H),
    split := split_from_branch A.a_pos hpL hrL hηp hηr hDp hDr A.e A.e_le_one
      (fun i => φ (A.beta i)) (fun i => ψ (A.beta i)) (A.sq_of_eval φ) (A.sq_of_eval ψ) f
      (fun X W hw J => hf X W hw J (fun i _ => ⟨eval_radius_ne A φ hpbig i, eval_radius_ne A ψ hrbig i⟩))
  }⟩⟩

end Erdos66.RawMask
