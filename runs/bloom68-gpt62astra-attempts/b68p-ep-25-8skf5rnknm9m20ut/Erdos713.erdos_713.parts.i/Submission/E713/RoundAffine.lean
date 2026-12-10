import Submission.E713.RoundLabels

/-!
# Quantitative affine table stability for partial Steiner operations

Main theorem: `Steiner.round_medial`. On a type of cardinality `n`, if `100*t < n`
and at most `n*t³` ordered quadruples fail the six-gate partial medial test, we get
an actual finite abelian group of order between `n-t` and `n+12*t`. The common
labels omit at most `t` inputs; at most `18*t*n` ordered table entries are missing,
outside those labels, or inconsistent with `c-x-y`. No exponent hypothesis or
conclusion is imposed.
-/

namespace E713.Round.Steiner
noncomputable section
open Finset
universe u
variable {V : Type u} [Fintype V] {A : Type*} [AddCommGroup A] (D : Steiner V)

/-- The shear on ordered inputs induced by the involutive completed Steiner rows. -/
def shear : V × V ≃ V × V where
  toFun p := (p.1,D.row p.1 p.2)
  invFun p := (p.1,D.row p.1 p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Success includes all three vertex labels and a genuinely defined input. -/
def AffineAt (U : Set V) (f : V → A) (c : A) (i j : V) : Prop :=
  i ∈ U ∧ j ∈ U ∧ ∃ k, D.op i j = some k ∧ k ∈ U ∧ f k = c - f i - f j

/-- Remove an arbitrary output twist. No bijectivity of `g` or even `f` is needed for
this lemma. Applying the twisted law to `(i,j)` and `(i,i*j)` shows `f+g` takes
the same value at two approximately independent arguments. -/
theorem untwist [Nonempty V] (U : Set V) (f g : V → A) {e : ℕ}
    (h : loss (fun ij : V × V => ij.1 ∈ U ∧ ij.2 ∈ U ∧ ∃ k,
      D.op ij.1 ij.2 = some k ∧ k ∈ U ∧ f ij.1 + f ij.2 = g k) ≤ e*Fintype.card V) :
    ∃ c, loss (fun ij : V × V => D.AffineAt U f c ij.1 ij.2) ≤ 3*e*Fintype.card V := by
  let L (ij : V × V) := ij.1 ∈ U ∧ ij.2 ∈ U ∧ ∃ k,
    D.op ij.1 ij.2 = some k ∧ k ∈ U ∧ f ij.1 + f ij.2 = g k
  let F (k : V) := f k + g k
  have hL : loss L ≤ e*Fintype.card V := h
  have h₂ := (loss_and_le L (fun p => L (D.shear p))).trans
    (Nat.add_le_add hL ((loss_comp_equiv D.shear L).le.trans hL))
  have hF : loss (fun p : V × V => F p.1 = F p.2) ≤ 2*e*Fintype.card V := by
    rw [← loss_comp_equiv ((Equiv.prodComm V V).trans D.shear)]
    apply (loss_mono (P := fun p => L p ∧ L (D.shear p)) ?_).trans (h₂.trans_eq (by ring))
    rintro ⟨i,j⟩ ⟨⟨_,_,k,hk,_,hfk⟩,hr⟩
    change L (i,D.row i j) at hr; rw [D.row_of_eq hk] at hr
    obtain ⟨_,_,v,hv,_,hfv⟩ := hr
    have hev : j = v := Option.some.inj ((D.rev hk).symm.trans hv); subst v
    change F j = F (D.row j i)
    rw [D.row_swap_of_eq hk]; dsimp only [F]; rw [← hfk, ← hfv]; abel
  rw [loss_prod] at hF
  obtain ⟨j0,hj⟩ := exists_le_average (fun i => loss (fun j => F i = F j))
    (hF.trans_eq (Nat.mul_comm _ _))
  refine ⟨F j0, ?_⟩
  have hconst : loss (fun p : V × V => F j0 = F (D.row p.1 p.2)) ≤ 2*e*Fintype.card V := by
    have hrow (i : V) := loss_comp_equiv (D.row i) (fun j => F j0 = F j)
    rw [loss_prod]; simp only [hrow, sum_const, card_univ, nsmul_eq_mul]
    exact (Nat.mul_le_mul_left _ hj).trans_eq (Nat.mul_comm _ _)
  have hh := (loss_and_le _ _).trans (Nat.add_le_add hL hconst)
  apply (loss_mono (P := fun p : V × V => L p ∧ F j0 = F (D.row p.1 p.2)) ?_).trans
    (hh.trans_eq (by ring))
  rintro ⟨i,j⟩ ⟨⟨hi,hj,k,hk,hu,he⟩,hfk⟩
  refine ⟨hi,hj,k,hk,hu,?_⟩
  change F j0 = F (D.row i j) at hfk
  rw [D.row_of_eq hk] at hfk
  rw [hfk]; dsimp only [F]; rw [← he]; abel

/-- Output usable without unfolding the permutation construction. `f` is extended
arbitrarily outside `U`, and no good table entry uses that extension. -/
structure AffineModel (t : ℕ) where
  K : Type u
  [finite : Fintype K]
  [group : AddCommGroup K]
  U : Set V
  f : V → K
  c : K
  injective : Set.InjOn f U
  omitted : loss U ≤ t
  order_lower : Fintype.card V ≤ Fintype.card K + t
  order_upper : Fintype.card K ≤ Fintype.card V + 12*t
  table : loss (fun ij : V × V => D.AffineAt U f c ij.1 ij.2) ≤ 18*t*Fintype.card V

attribute [instance] AffineModel.finite AffineModel.group

/-- Finite §3 stability theorem from the partial table itself (no pre-rounded data). -/
theorem round_medial {t : ℕ} (hn : 100*t < Fintype.card V)
    (hm : D.medialLoss ≤ Fintype.card V*t^3) : Nonempty (D.AffineModel t) := by
  obtain ⟨C⟩ := D.exists_cut hn hm
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let _ := C.addGroup
  obtain ⟨c,hc⟩ := D.untwist (D.Keep C.b t) C.label (fun k => C.label (D.row C.b k))
    (e := 6*t) C.twisted_loss
  refine ⟨{ K := Additive C.system.K, U := D.Keep C.b t, f := C.label, c := c,
            injective := C.injOn_label, omitted := C.few, order_lower := ?_,
            order_upper := ?_, table := ?_ }⟩
  · rw [Fintype.card_additive]
    have := C.card_account; have := C.system.card_lower; have := C.few; omega
  · rw [Fintype.card_additive]
    have h := C.system.card_upper; change _ ≤ Fintype.card C.I + 4*(3*t) at h
    have := C.card_account; omega
  · exact hc.trans_eq (by ring)

end
end E713.Round.Steiner
