import Submission.Proof.RetuneFinite

/-! The returned INTERMEDIATE multipliers really minimize the computed old
load objective. This is not asserted for the closed-pruned final packing. -/
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
namespace Gibbs713.FiniteDual
open Finset
open scoped Classical
noncomputable section
variable {Q E : Type*} [Fintype Q] [Fintype E] [DecidableEq E]

/-- The elementary exponential supporting line proves global sufficiency of
actual feasibility and complementarity. No minimizer oracle is assumed. -/
theorem minimizes_of_kkt (I : Q → Finset E) {b : ℝ} (hb : 0 ≤ b)
    (C lam : E → ℝ)
    (hload : ∀ e, load I (expWeight I b lam) e ≤ C e)
    (hcomp : ∀ e, lam e*(C e-load I (expWeight I b lam) e) = 0)
    (mu : E → ℝ) (hmu : ∀ e, 0 ≤ mu e) : dual I b C lam ≤ dual I b C mu := by
  have hpoint (q : Q) :
      expWeight I b lam q - expWeight I b lam q*(price I mu q-price I lam q) ≤ expWeight I b mu q := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (price I lam q-price I mu q))
      (mul_nonneg hb (Real.exp_pos _).le : 0 ≤ expWeight I b lam q)
    have he : expWeight I b lam q*Real.exp (price I lam q-price I mu q) = expWeight I b mu q := by
      unfold expWeight
      rw [mul_assoc,← Real.exp_add]
      congr 2
      ring
    change expWeight I b lam q*(price I lam q-price I mu q+1) ≤
      expWeight I b lam q*Real.exp (price I lam q-price I mu q) at h
    rw [he] at h
    nlinarith only [h]
  have hcount : (∑ q, expWeight I b lam q*(price I mu q-price I lam q)) =
      ∑ e, load I (expWeight I b lam) e*(mu e-lam e) := by
    calc
      _ = ∑ q, ∑ e ∈ I q, expWeight I b lam q*(mu e-lam e) := by
        simp only [price,← sum_sub_distrib,mul_sum]
      _ = ∑ q, ∑ e, if e ∈ I q then expWeight I b lam q*(mu e-lam e) else 0 := by
        apply sum_congr rfl
        intro q _
        exact (Gibbs713.sum_mask_subset univ (I q) (subset_univ _) _).symm
      _ = ∑ e, ∑ q, if e ∈ I q then expWeight I b lam q*(mu e-lam e) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro e _
        rw [load,sum_mul]
        apply sum_congr rfl
        intro q _
        split_ifs <;> simp
  have hc (e : E) : load I (expWeight I b lam) e*(mu e-lam e) ≤ C e*mu e-C e*lam e := by
    have h := mul_nonneg (sub_nonneg.mpr (hload e)) (hmu e)
    nlinarith only [h,hcomp e]
  have hs := sum_le_sum (s := (univ : Finset Q)) (fun q _ => hpoint q)
  have ht := sum_le_sum (s := (univ : Finset E)) (fun e _ => hc e)
  rw [sum_sub_distrib,hcount] at hs
  rw [sum_sub_distrib] at ht
  unfold dual
  linarith

end
end Gibbs713.FiniteDual

namespace Retune713
open Finset SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

def gibbsObjective (G : SimpleGraph V) (B : Finset (Sym2 V)) (b : ℝ)
    (w0 : Gibbs713.SquareWeight G) (lam : Sym2 V → ℝ) : ℝ :=
  Gibbs713.FiniteDual.dual (fun q : Gibbs713.allowedSquares G B => Gibbs713.squareEdges G q)
    b w0.edgeLoad lam

theorem gibbsObjective_physical (G : SimpleGraph V) (B : Finset (Sym2 V)) (b : ℝ)
    (w0 : Gibbs713.SquareWeight G) (lam : Sym2 V → ℝ) :
    gibbsObjective G B b w0 lam =
      (∑ e ∈ G.edgeFinset, w0.edgeLoad e*lam e) +
      b*∑ q ∈ Gibbs713.allowedSquares G B, Real.exp (-(∑ e ∈ Gibbs713.squareEdges G q, lam e)) := by
  have he : (∑ e, w0.edgeLoad e*lam e) = ∑ e ∈ G.edgeFinset, w0.edgeLoad e*lam e := by
    apply (sum_subset (subset_univ _) ?_).symm
    intro e _ he
    have hz : w0.edgeLoad e = 0 := (toBalance w0).edgeLoad_zero_off he
    rw [hz,zero_mul]
  unfold gibbsObjective Gibbs713.FiniteDual.dual Gibbs713.FiniteDual.expWeight Gibbs713.FiniteDual.price
  rw [he,← mul_sum]
  have hq : (∑ q : Gibbs713.allowedSquares G B, Real.exp (-(∑ e ∈ Gibbs713.squareEdges G q, lam e))) =
      ∑ q ∈ Gibbs713.allowedSquares G B, Real.exp (-(∑ e ∈ Gibbs713.squareEdges G q, lam e)) :=
    (sum_subtype (Gibbs713.allowedSquares G B) (fun _ => Iff.rfl)
      (fun q => Real.exp (-(∑ e ∈ Gibbs713.squareEdges G q, lam e)))).symm
  dsimp only at *
  rw [hq]
  ring

theorem actualProduct_minimizes {G : SimpleGraph V} {B : Finset (Sym2 V)} {b : ℝ}
    {w0 : Gibbs713.SquareWeight G}
    (p : Gibbs713.ActualProduct G (Gibbs713.allowedSquares G B) b w0) (hb : 0 ≤ b)
    (mu : Sym2 V → ℝ) (hmu : ∀ e, 0 ≤ mu e) :
    gibbsObjective G B b w0 p.multiplier ≤ gibbsObjective G B b w0 mu := by
  let A := Gibbs713.allowedSquares G B
  let I : A → Finset (Sym2 V) := fun q => Gibbs713.squareEdges G q
  have hw (q : A) : Gibbs713.FiniteDual.expWeight I b p.multiplier q = p.pack.weight q := by
    rw [Gibbs713.FiniteDual.expWeight_eq_prod]
    simp_rw [← p.factor_eq_exp]
    exact (p.product q q.property).symm
  have hl (e : Sym2 V) : Gibbs713.FiniteDual.load I (Gibbs713.FiniteDual.expWeight I b p.multiplier) e =
      p.pack.edgeLoad e := by
    rw [p.pack.edgeLoad_eq_family A (Gibbs713.allowedSquares_subset G B)
      (fun q _ hn => p.off_family q hn)]
    simp only [Gibbs713.FiniteDual.load,hw]
    rfl
  exact Gibbs713.FiniteDual.minimizes_of_kkt I hb w0.edgeLoad p.multiplier
    (fun e => by rw [hl]; exact p.budget e) (fun e => by rw [hl]; exact p.complementary e) mu hmu

namespace Normalization
variable {J : SimpleGraph V} {v : Balance713.SquareWeight J} {D σ₀ k u₀ : ℝ}
    (O : Normalization J v D σ₀ k u₀)

/-- Exactly the OLD budgets left after the one physical star cut. -/
theorem intermediate_minimizer (hk : 0 < k) (mu : Sym2 V → ℝ) (hmu : ∀ e, 0 ≤ mu e) :
    gibbsObjective (J0 v u₀ O.cut) (frozen J u₀).edgeFinset (k/Real.sqrt (Fintype.card V))
      (oldPack v u₀ O.cut) O.product.multiplier ≤
    gibbsObjective (J0 v u₀ O.cut) (frozen J u₀).edgeFinset (k/Real.sqrt (Fintype.card V))
      (oldPack v u₀ O.cut) mu :=
  actualProduct_minimizes O.product (div_nonneg hk.le (Real.sqrt_nonneg _)) mu hmu

end Normalization
end
end Retune713
