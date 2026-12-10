import Submission.E713.RoundSteiner
import Submission.E713.RoundGroup

/-!
# Rounding the retained translations of a partial table

Symmetric good pairs have the same target in either order. Injectivity of the target
map bounds the additional cost of requiring the target to survive. Thus the abstract
rounded group is abelian. We obtain an exact product table with a row twist on the output.
-/

namespace E713.Round.Steiner.Cut
open Finset
noncomputable section
variable {V : Type*} [Fintype V] {D : Steiner V} {t : ℕ} (C : D.Cut t)

abbrev I := {i // D.Keep C.b t i}

lemma card_account : Fintype.card C.I + loss (D.Keep C.b t) = Fintype.card V := by
  rw [← hits_eq_card]; exact hits_add_loss _

/-- The prescribed product target as a permutation in its right argument. -/
def target (i : V) : Equiv.Perm V := (D.row i).trans (D.row C.b)

def Usable (i j : C.I) : Prop := D.PairOK C.b t i j ∧ D.Keep C.b t (C.target i j)

lemma usable_loss (i : C.I) : loss (C.Usable i) ≤ 3*t := by
  have h₁ := (loss_comp_inj Subtype.val (Subtype.val_injective (p := D.Keep C.b t))
    (D.PairOK C.b t i)).trans i.property
  have h₂ := (loss_comp_inj (fun j : C.I => C.target i j)
    ((C.target i).injective.comp Subtype.val_injective) (D.Keep C.b t)).trans C.few
  exact (loss_and_le _ _).trans ((Nat.add_le_add h₁ h₂).trans_eq (by omega))

lemma product_close {i j : V} (h : D.ProductAt C.b t i j) :
    (hamm V).d (D.tr C.b i * D.tr C.b j) (D.tr C.b (C.target i j)) ≤ t := by
  obtain ⟨k,hk,h⟩ := h
  simpa only [target, Equiv.trans_apply, D.row_of_eq hk] using h

private lemma sep (i j : C.I) (ne : i ≠ j) :
    44*t < (hamm V).d (D.tr C.b i) (D.tr C.b j) := by
  rw [tr, tr, (hamm V).right]
  have hh : hits (fun k => D.row i k = D.row j k) ≤ 4*t := by
    have h := loss_mono (P := fun k => D.PairOK C.b t i k ∧ D.PairOK C.b t j k)
      (Q := fun k => D.row i k ≠ D.row j k) (by
        intro k ⟨h₁,h₂⟩ heq
        obtain ⟨a,ha,_⟩ := h₁.1; obtain ⟨b,hb,_⟩ := h₂.1
        apply ne; apply Subtype.ext; apply (D.row k).injective
        rwa [D.row_swap_of_eq ha, D.row_swap_of_eq hb, ← D.row_of_eq ha, ← D.row_of_eq hb])
    have hu := h.trans ((loss_and_le _ _).trans (Nat.add_le_add i.property j.property))
    simp only [loss, not_not] at hu; omega
  have := hits_add_loss (fun k => D.row i k = D.row j k)
  change 44*t < loss _; have := C.small; omega

/-- Application of abstract rounded-group construction to the retained indices. -/
def system : Rows C.I (Equiv.Perm V) where
  dist := hamm V
  t i := D.tr C.b i
  r := t
  m := 3*t
  sep := C.sep
  small := by have := C.card_account; have := C.few; have := C.small; omega
  covers i := by
    let P := C.Usable i
    let f (j : {j // P j}) : C.I := ⟨C.target i j.val,j.property.2⟩
    have hf : Function.Injective f := by
      intro x y h; apply Subtype.ext; apply Subtype.ext; apply (C.target i).injective
      exact congrArg Subtype.val h
    obtain ⟨σ,hσ⟩ := completePartial P f hf
    refine ⟨σ,(loss_mono (P := P) ?_).trans (C.usable_loss i)⟩
    intro j hj
    have he := congrArg Subtype.val (hσ ⟨j,hj⟩)
    change (σ j).val = C.target i j at he
    rw [he]; exact C.product_close hj.1.1

lemma commutative : ∀ x y : C.system.K, x*y = y*x := by
  apply C.system.abelian
  · change 6*(3*t) < Fintype.card C.I
    have := C.card_account; have := C.small; have := C.few; omega
  intro i
  refine (loss_mono (P := C.Usable i) ?_).trans (C.usable_loss i)
  intro j hj
  let w : C.I := ⟨C.target i j,hj.2⟩
  have h₁ : C.system.label i * C.system.label j = C.system.label w :=
    C.system.label_mul (C.product_close hj.1.1)
  apply h₁.trans; symm; apply C.system.label_mul
  obtain ⟨k,hk,_⟩ := hj.1.1
  have he : C.target j i = C.target i j := by
    simp only [target, Equiv.trans_apply, D.row_of_eq hk, D.row_swap_of_eq hk]
  change (hamm V).d (D.tr C.b j * D.tr C.b i) (D.tr C.b (C.target i j)) ≤ t
  rw [← he]; exact C.product_close hj.1.2

/-- Additive presentation of the rounded group. -/
@[instance_reducible] def addGroup : AddCommGroup (Additive C.system.K) :=
  { (inferInstance : AddGroup (Additive C.system.K)) with add_comm := C.commutative }

/-- A total function to facilitate counting, used injectively *only* on `Keep`.
The arbitrary value at a discarded vertex carries no information. -/
def label (i : V) : Additive C.system.K :=
  if h : D.Keep C.b t i then Additive.ofMul (C.system.label ⟨i,h⟩) else 0

lemma injOn_label : Set.InjOn C.label (D.Keep C.b t) := by
  intro i hi j hj he
  change D.Keep C.b t i at hi; change D.Keep C.b t j at hj
  simp only [label, dif_pos hi, dif_pos hj, EmbeddingLike.apply_eq_iff_eq] at he
  exact congrArg Subtype.val (C.system.label_injective he)

/-- An exact decoded entry with the anchor-row twist. -/
def TwistedAt (i j : V) : Prop := D.Keep C.b t i ∧ D.Keep C.b t j ∧ ∃ k,
  D.op i j = some k ∧ D.Keep C.b t k ∧ C.label i + C.label j = C.label (D.row C.b k)

lemma twisted_of_ok {i j : V} (hi : D.Keep C.b t i) (hj : D.Keep C.b t j)
    (hp : D.PairOK C.b t i j) (hk : D.Keep C.b t (D.row i j))
    (hw : D.Keep C.b t (C.target i j)) : C.TwistedAt i j := by
  obtain ⟨k,he,_⟩ := hp.1
  rw [D.row_of_eq he] at hk
  refine ⟨hi,hj,k,he,hk,?_⟩
  have hw' : D.Keep C.b t (D.row C.b k) := by simpa [target, D.row_of_eq he] using hw
  simp only [label, dif_pos hi, dif_pos hj, dif_pos hw']
  apply congrArg Additive.ofMul (C.system.label_mul (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)
    (k := ⟨D.row C.b k,hw'⟩) _)
  change (hamm V).d (D.tr C.b i * D.tr C.b j) (D.tr C.b (D.row C.b k)) ≤ t
  simpa only [target, Equiv.trans_apply, D.row_of_eq he] using C.product_close hp.1

/-- At most `6*t*n` ordered entries fail, including inputs and outputs outside the labels. -/
theorem twisted_loss : loss (fun ij : V × V => C.TwistedAt ij.1 ij.2) ≤ 6*t*Fintype.card V := by
  classical
  have hrow (i : V) (hi : D.Keep C.b t i) : loss (C.TwistedAt i) ≤ 5*t := by
    let U := D.Keep C.b t
    have h₁ := loss_and_le U (D.PairOK C.b t i)
    have h₂ := loss_and_le (fun j => U (D.row i j)) (fun j => U (C.target i j))
    rw [loss_comp_equiv (D.row i), loss_comp_equiv (C.target i)] at h₂
    have hu := (loss_and_le _ _).trans (Nat.add_le_add h₁ h₂)
    apply (loss_mono (fun j (h : (U j ∧ D.PairOK C.b t i j) ∧
      U (D.row i j) ∧ U (C.target i j)) => C.twisted_of_ok hi h.1.1 h.1.2 h.2.1 h.2.2)).trans
    have hf : loss U ≤ t := C.few; change loss (D.PairOK C.b t i) ≤ 2*t at hi; omega
  rw [loss_prod]
  calc
    _ ≤ ∑ i : V, (5*t + (if ¬ D.Keep C.b t i then 1 else 0) * Fintype.card V) := by
      apply sum_le_sum; intro i _; by_cases hi : D.Keep C.b t i
      · simpa [hi] using hrow i hi
      · simpa [hi] using (loss_all_le (C.TwistedAt i)).trans (Nat.le_add_left _ (5*t))
    _ = Fintype.card V * (5*t) + loss (D.Keep C.b t)*Fintype.card V := by
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, loss, hits]
      congr 2; apply sum_congr rfl; intro i _; by_cases hi : D.Keep C.b t i <;> simp [hi]
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right (Fintype.card V) C.few]

end
end E713.Round.Steiner.Cut
