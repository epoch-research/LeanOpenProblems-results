import Submission.StableInput
import Submission.ScoreCatalog

/-! Direct fixed-split-score ranks with no supplied Jacobians or moving coefficients. -/
namespace Erdos104.StablePocket.Ready
open CircleJacobian CoalescentFrame ScoreCatalog PinnedShot MvPolynomial SplitJacobian
open scoped ComplexConjugate
noncomputable section
variable {N m d c N₀ : ℕ} {A : Collapse.Pattern N m} {hpop : Collapse.Populated A}
  (P : Ready A hpop d c N₀) (i₀ i₁ : P.run.sel.U) (e₁ : P.run.sel.O)

def sites (t : ℕ) (i : P.run.sel.U) := P.family.snap i₀ i₁ e₁ t (.inl i)


def scalars (t : ℕ) := splits (P.sites i₀ i₁ e₁ t)

def normed (hsp : P.inc i₁ e₁) (t : ℕ) : Snapshot P.run.sel.O P.run.sel.U where
  x := reals (P.sites i₀ i₁ e₁ t)
  o e := pinXY P.family i₀ i₁ e₁ t (.inr e)
  idx := P.tri
  sites_inj := pin_inj_sites P.family i₀ i₁ e₁ hsp t
  centers_inj := pin_inj_centers P.family i₀ i₁ e₁ hsp t
  idx_inj := P.tri_injective
  hit := fun e k => pin_hit P.family i₀ i₁ e₁ hsp t (P.tri_inc e k)
  notOpp := fun e a b hab => not_opposite P.family i₀ i₁ e₁ hsp t _ _ _ (P.antiOpp t e a b hab)

variable (hsp : P.inc i₁ e₁)
include hsp

theorem scalars_zw (t : ℕ) : P.scalars i₀ i₁ e₁ t = zw ((P.normed i₀ i₁ e₁ hsp t).x) :=
  (zw_reals _ (fun i => P.family.snap_real i₀ i₁ e₁ hsp t (.inl i))).symm

/-- Neither ordinary centers nor ordinary site coordinates occur as coefficients of `raw`.
Only actual integer slots vary with the choice of pocket, and are fixed throughout time. -/
theorem raw_zero (t : ℕ) : ∀ e, eval (P.scalars i₀ i₁ e₁ t) (raw P.tri e) = 0 := by
  intro e; rw [P.scalars_zw i₀ i₁ e₁ hsp,raw,Function.comp_apply,eval_split]; change (_ : ℂ) = _
  let S := P.normed i₀ i₁ e₁ hsp t
  have h := equation_zero (RingHom.id ℝ) (P.tri e) 0 S.x (S.o e) (S.hit e)
  change eval₂ (RingHom.id ℝ) S.x (cart P.tri e)=0 at h
  exact_mod_cast h

theorem cart_rank (t : ℕ) : Fintype.card (↥P.run.sel.U×Bool) ≤
    (jac (RingHom.id ℝ) ((P.normed i₀ i₁ e₁ hsp t).x) (cart P.tri)).rank + 384 * (12*d) := by
  let S := P.normed i₀ i₁ e₁ hsp t
  have h (e) : (cart P.tri e) = equation (S.idx e) (S.o e) := by
    dsimp [cart]; rw [template_eq,template_eq]; rfl
  have he : jac (RingHom.id ℝ) S.x (cart P.tri) = S.Jac := by
    ext e j; change eval S.x (pderiv j (cart P.tri e)) = _; rw [h]; rfl
  exact he ▸ P.rank_sameSlots S rfl

/-- Uniform deficiency in the split variables of the SELECTED original sites. -/
theorem raw_rank (t : ℕ) : Fintype.card (↥P.run.sel.U × Bool) ≤
    (jac (RingHom.id ℂ) (P.scalars i₀ i₁ e₁ t) (raw P.tri)).rank + 384 * (12*d) := by
  rw [P.scalars_zw i₀ i₁ e₁ hsp]
  exact (P.cart_rank _ _ _ hsp t).trans (Nat.add_le_add_right (rank_split _ _ _) _)

end
end Erdos104.StablePocket.Ready
