import Submission.E713.RoundMetric

/-!
# Extracting almost-closed row translations from a partial medial table

`Steiner` asks only for partial symmetry and reversal; diagonal and distinctness
conventions are immaterial. `MedialAt` tests the six *defined* entries on an ordinary
input quadruple. The averaging selects an anchor, not four evaluations at any prescribed
or repeated input. A failure budget `n*t³` yields at most `t` discarded rows.
-/

namespace E713.Round
open Finset
noncomputable section
variable {V : Type*}

structure Steiner (V : Type*) where
  op : V → V → Option V
  symm : ∀ x y, op x y = op y x
  rev : ∀ {x y z}, op x y = some z → op x z = some y

namespace Steiner
variable (D : Steiner V)

/-- Permutation completion: swap defined partners, fix the holes. -/
def row (x : V) : Equiv.Perm V where
  toFun y := (D.op x y).getD y
  invFun y := (D.op x y).getD y
  left_inv y := by cases h : D.op x y with
                   | none => simp [h]
                   | some z => simp [h, D.rev h]
  right_inv y := by cases h : D.op x y with
                    | none => simp [h]
                    | some z => simp [h, D.rev h]

lemma row_of_eq {x y z : V} (h : D.op x y = some z) : D.row x y = z := by simp [row,h]
lemma row_swap_of_eq {x y z : V} (h : D.op x y = some z) : D.row y x = z :=
  D.row_of_eq ((D.symm _ _).trans h)
@[simp] lemma row_twice (x y : V) : D.row x (D.row x y) = y := (D.row x).left_inv y
@[simp] lemma row_mul_self (x : V) : D.row x * D.row x = 1 := by ext y; simp

/-- Both expressions in the medial identity are defined and have the same value. -/
def MedialAt (a b j z : V) : Prop := ∃ p q i s w : V,
  D.op a b = some p ∧ D.op j z = some q ∧ D.op a j = some i ∧ D.op b z = some s ∧
    D.op p q = some w ∧ D.op i s = some w

variable [Fintype V]

/-- Number of ordered quadruples on which the partial medial test does not succeed. -/
def medialLoss : ℕ := ∑ b : V, ∑ j : V, ∑ a : V, loss (D.MedialAt a b j)

def tr (b i : V) : Equiv.Perm V := D.row i * D.row b

/-- Product with its prescribed target, symmetric in the target inputs on the defined part. -/
def ProductAt (b : V) (t : ℕ) (i j : V) : Prop := ∃ k,
  D.op i j = some k ∧ (hamm V).d (D.tr b i * D.tr b j) (D.tr b (D.row b k)) ≤ t

lemma product_estimate {a b i j p : V} (hai : D.op a j = some i) (hab : D.op a b = some p) :
    (hamm V).d (D.tr b i * D.tr b j) (D.tr b p) ≤ loss (D.MedialAt a b j) := by
  have hh : (hamm V).d (D.row i * D.row b) (D.row p * D.row j) ≤ loss (D.MedialAt a b j) := by
    apply loss_mono
    intro z ⟨p',q,i',s,w,hp,hq,hi,hs,hw,hw'⟩
    have ep := Option.some.inj (hab.symm.trans hp); subst p'
    have ei := Option.some.inj (hai.symm.trans hi); subst i'
    simp only [Equiv.Perm.mul_apply, D.row_of_eq hs, D.row_of_eq hq, D.row_of_eq hw, D.row_of_eq hw']
  have eq : D.row p * D.row j * (D.row j * D.row b) = D.tr b p := by
    rw [mul_assoc, ← mul_assoc (D.row j), D.row_mul_self, one_mul]; rfl
  rw [← eq, tr, tr, (hamm V).right]; exact hh

lemma product_of_slice {b i j : V} {t : ℕ} (ht : t < Fintype.card V)
    (h : loss (D.MedialAt (D.row j i) b j) ≤ t) : D.ProductAt b t i j := by
  obtain ⟨z,p,q,i',s,w,hp,_,hi,_⟩ := exists_of_loss_lt (h.trans_lt ht)
  have hid : i = i' := (D.row_twice j i).symm.trans (D.row_swap_of_eq hi)
  subst i'
  have hk := D.rev ((D.symm j (D.row j i)).trans hi)
  refine ⟨D.row j i, (D.symm _ _).trans hk, ?_⟩
  rw [D.row_swap_of_eq hp]; exact (D.product_estimate hi hp).trans h

/-- Symmetrize the good pair test *before* discarding rows. -/
def PairOK (b : V) (t : ℕ) (i j : V) : Prop := D.ProductAt b t i j ∧ D.ProductAt b t j i

def Keep (b : V) (t : ℕ) (i : V) : Prop := loss (D.PairOK b t i) ≤ 2*t

instance (b : V) (t : ℕ) : DecidablePred (D.Keep b t) := Classical.decPred _

/-- A finite certificate with uniform row budgets, obtained from one average. -/
structure Cut (t : ℕ) where
  b : V
  few : loss (D.Keep b t) ≤ t
  small : 100*t < Fintype.card V

theorem exists_cut {t : ℕ} (hn : 100*t < Fintype.card V)
    (hh : D.medialLoss ≤ Fintype.card V * t^3) : Nonempty (D.Cut t) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨b,hb⟩ := exists_le_average _ hh
  let cost (ij : V × V) := loss (D.MedialAt (D.row ij.2 ij.1) b ij.2)
  have hc : ∑ ij, cost ij ≤ t * t^2 := by
    rw [Fintype.sum_prod_type, sum_comm, show t*t^2 = t^3 by ring]
    apply le_trans _ hb; apply le_of_eq; apply sum_congr rfl
    intro j _; exact Fintype.sum_equiv (D.row j) _ _ fun _ => rfl
  have hprod : loss (fun ij : V × V => D.ProductAt b t ij.1 ij.2) ≤ t^2 :=
    (loss_mono (fun ij (h : cost ij ≤ t) => D.product_of_slice (by omega) h)).trans
      (loss_cut_le cost hc)
  have hswap := loss_comp_equiv (Equiv.prodComm V V) (fun ij => D.ProductAt b t ij.1 ij.2)
  have hok : loss (fun ij : V × V => D.PairOK b t ij.1 ij.2) ≤ t^2+t^2 :=
    (loss_and_le _ _).trans (Nat.add_le_add hprod (hswap.le.trans hprod))
  rw [loss_prod] at hok
  exact ⟨b, loss_cut_le _ (hok.trans_eq (by ring : t^2+t^2 = 2*t*t)), hn⟩

end Steiner
end
end E713.Round
