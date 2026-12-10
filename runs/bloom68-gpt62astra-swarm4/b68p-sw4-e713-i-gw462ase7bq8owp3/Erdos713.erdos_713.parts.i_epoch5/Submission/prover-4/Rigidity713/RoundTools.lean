import Submission.Rigidity713.Defs

/-! # Counting exceptions and propagating Hamming errors

`Often d P` means that at most `d` indices fail `P`. Both this error budget and the
Hamming budget `Near d f g` are absolute counts (in particular, they also work for `d = 0`).
-/

open Finset Fintype
open scoped Classical

namespace Rigidity713.Rounding

variable {V : Type*} [Fintype V]

noncomputable def countP (P : V → Prop) : ℕ := (univ.filter P).card

theorem countP_partition (P : V → Prop) :
    countP P + countP (fun a => ¬P a) = card V := by
  rw [← card_univ]
  exact @card_filter_add_card_filter_not V univ P (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)

theorem countP_mono {P Q : V → Prop} (h : ∀ a, P a → Q a) : countP P ≤ countP Q := by
  apply card_le_card
  simp only [subset_iff, mem_filter, mem_univ, true_and]
  exact h

theorem countP_or (P Q : V → Prop) :
    countP (fun a => P a ∨ Q a) ≤ countP P + countP Q := by
  calc
    _ = ((univ.filter P) ∪ (univ.filter Q)).card := by
      apply congrArg Finset.card
      ext a
      simp
    _ ≤ _ := card_union_le _ _

theorem countP_perm (P : V → Prop) (f : Equiv.Perm V) :
    countP (fun a => P (f a)) = countP P := by
  apply Finset.card_equiv f
  simp

def Often (d : ℕ) (P : V → Prop) : Prop := countP (fun a => ¬P a) ≤ d

namespace Often

variable {d d' : ℕ} {P Q : V → Prop}

theorem mono (hp : Often d P) (h : ∀ a, P a → Q a) : Often d Q :=
  (countP_mono (fun a => mt (h a))).trans hp

theorem and (hp : Often d P) (hq : Often d' Q) : Often (d + d') (fun a => P a ∧ Q a) :=
  (countP_mono (fun _ => not_and_or.mp)).trans <|
    (countP_or _ _).trans (Nat.add_le_add hp hq)

theorem comp (hp : Often d P) (f : Equiv.Perm V) : Often d (fun a => P (f a)) :=
  (countP_perm (fun b => ¬P b) f).le.trans hp

theorem card_le (hp : Often d P) : card V ≤ countP P + d := by
  rw [← countP_partition P]
  exact Nat.add_le_add_left hp _

theorem exists_of_lt (hp : Often d P) (hs : d < card V) : ∃ a, P a := by
  by_contra! hn
  have hz : countP P = 0 := by simp [countP, filter_eq_empty_iff.mpr (fun a _ => hn a)]
  have := hp.card_le
  omega

end Often

@[simp] theorem ham_self (f : Equiv.Perm V) : ham f f = 0 := by simp [ham]

theorem ham_symm (f g : Equiv.Perm V) : ham f g = ham g f :=
  hammingDist_comm (β := fun _ : V => V) f g

theorem ham_tri (f g l : Equiv.Perm V) : ham f l ≤ ham f g + ham g l :=
  hammingDist_triangle (β := fun _ : V => V) f g l

@[simp] theorem ham_left (u f g : Equiv.Perm V) : ham (u * f) (u * g) = ham f g := by
  simp [ham, Equiv.Perm.mul_apply]

@[simp] theorem ham_right (f g u : Equiv.Perm V) : ham (f * u) (g * u) = ham f g := by
  unfold ham
  apply Finset.card_equiv u
  intro a
  simp only [mem_filter, mem_univ, true_and]
  rfl

/-- Closed unnormalized Hamming ball relation with specified integer budget. -/
def Near (d : ℕ) (f g : Equiv.Perm V) : Prop := ham f g ≤ d

namespace Near

variable {d d' : ℕ} {f g l : Equiv.Perm V}

protected theorem refl (u : Equiv.Perm V) (d : ℕ) : Near d u u := by simp [Near]

theorem symm (h : Near d f g) : Near d g f := by simpa only [Near, ham_symm g f] using h

theorem trans (h : Near d f g) (j : Near d' g l) : Near (d+d') f l :=
  (ham_tri f g l).trans (Nat.add_le_add h j)

theorem weaken (h : Near d f g) (h' : d ≤ d') : Near d' f g := le_trans h h'

theorem left (u : Equiv.Perm V) (h : Near d f g) : Near d (u * f) (u * g) := by
  simpa only [Near, ham_left] using h

theorem right (h : Near d f g) (u : Equiv.Perm V) : Near d (f * u) (g * u) := by
  simpa only [Near, ham_right] using h

theorem cancel_right {u : Equiv.Perm V} (h : Near d (f * u) (g * u)) : Near d f g := by
  simpa only [Near, ham_right] using h

theorem mul {a b : Equiv.Perm V} (h : Near d f g) (j : Near d' a b) :
    Near (d+d') (f*a) (g*b) := (h.right a).trans (j.left g)

end Near

/-- Incidence bound: for each label `i` there are at least `|V| - d` usable sources;
for a fixed source and target the label is unique. -/
theorem incidence_bound {I : Type*} [Fintype I] (t : I → V → V) (P : I → V → Prop) (d : ℕ)
    (h : ∀ i, Often d (P i))
    (sep : ∀ i j a, P i a → P j a → t i a = t j a → i = j) :
    card I * (card V - d) ≤ card V * card V := by
  let F : (Σ i, {a // P i a}) → V × V := fun ⟨i,a⟩ => (a.val, t i a.val)
  have inj : Function.Injective F := by
    rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ heq
    have hab : a = b := congrArg Prod.fst heq
    subst b
    have hij := sep i j a ha hb (congrArg Prod.snd heq)
    subst j
    rfl
  calc
    card I * (card V - d) = ∑ _i : I, (card V - d) := by simp
    _ ≤ ∑ i : I, card {a // P i a} := by
      apply sum_le_sum
      intro i _
      rw [Fintype.card_subtype]
      exact Nat.sub_le_of_le_add ((h i).card_le)
    _ = card (Σ i, {a // P i a}) := card_sigma.symm
    _ ≤ card (V × V) := card_le_of_injective F inj
    _ = card V * card V := card_prod _ _

end Rigidity713.Rounding
