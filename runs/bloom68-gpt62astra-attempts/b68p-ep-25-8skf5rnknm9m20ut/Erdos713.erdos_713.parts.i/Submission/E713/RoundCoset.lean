import Submission.E713.RoundCount
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Rounding a nearly reflection-closed set to a coset

Inside a finite additive abelian group, suppose at most `t²` pairs of `S²` have
`c-s-x` outside `S`, and `6*t < |S|`. Then `S` misses a coset in at most `5*t`
places and has at most `t` points outside it. The coset origin `g` satisfies
`c-3g ∈ H`. We use the difference dictionary of good reflectors directly:
a translation missing at most `4*t` points is a difference of two good reflectors,
and hence misses at most `2*t`. This avoids an external small-doubling theorem.
-/

namespace E713.Round
noncomputable section
open Finset
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma hits_map {P : X → Prop} {Q : Y → Prop} (f : {x // P x} → {y // Q y})
    (hf : Function.Injective f) : hits P ≤ hits Q := by
  classical
  rw [hits_eq_card, hits_eq_card]; exact Fintype.card_le_of_injective _ hf

variable {K : Type*} [AddCommGroup K] (S : Finset K)

def escapes (f : K → K) : ℕ := loss fun x : S => f x.val ∈ S

omit [AddCommGroup K] in
/-- Pullback through a map which may just miss the finite sampling set. -/
lemma loss_sample (f : K → K) (hf : Function.Injective f) (P : K → Prop) :
    loss (fun x : S => P (f x.val)) ≤ escapes S f + loss (fun x : S => P x.val) := by
  classical
  let Q (x : S) := f x.val ∈ S ∧ ¬ P (f x.val)
  have hq : hits Q ≤ loss (fun x : S => P x.val) := by
    apply hits_map (fun x => ⟨⟨f x.val.val,x.property.1⟩,x.property.2⟩)
    intro x y h; apply Subtype.ext; apply Subtype.ext; apply hf
    exact congrArg (fun z => z.val.val) h
  apply (hits_mono (Q := fun x : S => f x.val ∉ S ∨ Q x) ?_).trans
    ((hits_or_le _ _).trans (Nat.add_le_add_left hq _))
  intro x hx; by_cases h : f x.val ∈ S
  · exact Or.inr ⟨h,hx⟩
  · exact Or.inl h

/-- The number of failed pairs in the reflection closure test. -/
def reflectionLoss (c : K) : ℕ := ∑ s : S, escapes S (fun x => c-s.val-x)

open Classical in
structure CosetFit [Fintype K] (c : K) (t : ℕ) where
  H : AddSubgroup K
  g : K
  origin_mem : g ∈ S
  outside : loss (fun x : S => x.val-g ∈ H) ≤ t
  missing : loss (fun h : H => g+h.val ∈ S) ≤ 5*t
  size_lower : S.card ≤ Nat.card H + t
  size_upper : Nat.card H ≤ S.card + 4*t
  constant : c - 3 • g ∈ H

/-- Packing bound by counting pairs `(x,x+z)` inside `S`. -/
lemma coset_packing [Fintype K] (H : AddSubgroup K) {k : ℕ}
    (h : ∀ z : H, escapes S (·+z.val) ≤ k) : Nat.card H * (S.card-k) ≤ S.card^2 := by
  classical
  let P (q : H × S) := q.2.val + q.1.val ∈ S
  have hp : hits P ≤ S.card^2 := by
    rw [hits_eq_card]
    let f (q : {q // P q}) : S × S := (q.val.2,⟨q.val.2.val + q.val.1.val,q.property⟩)
    have hf : Function.Injective f := by
      rintro ⟨⟨z,x⟩,hz⟩ ⟨⟨w,y⟩,hw⟩ he
      have h₁ := congrArg Prod.fst he; change x = y at h₁; subst y
      have h₂ := congrArg (fun p : S × S => p.2.val) he
      change x.val+z.val = x.val+w.val at h₂
      have : z = w := Subtype.ext (add_left_cancel h₂); subst w; rfl
    simpa only [Fintype.card_prod, Fintype.card_coe, sq] using Fintype.card_le_of_injective f hf
  rw [hits_prod] at hp
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (s := S)]
  calc
    _ = ∑ _z : H, (Fintype.card S-k) := by simp
    _ ≤ _ := (sum_le_sum (fun (z : H) _ => show Fintype.card S-k ≤ hits (fun x : S => P (z,x)) by
      have := hits_add_loss (fun x : S => P (z,x))
      have he : loss (fun x : S => P (z,x)) ≤ k := h z; omega)).trans (by simpa using hp)

/-- Quantitative coset rounding, with both one-sided edit counts. -/
theorem round_coset [Fintype K] (c : K) {t : ℕ} (ht : 6*t < S.card)
    (hh : reflectionLoss S c ≤ t^2) : Nonempty (CosetFit S c t) := by
  classical
  let R (s x : K) := c-s-x
  let Good (s : K) := s ∈ S ∧ escapes S (R s) ≤ t
  have hgood : loss (fun s : S => Good s.val) ≤ t := by
    apply (loss_mono (fun (s : S) (h : escapes S (R s.val) ≤ t) => And.intro s.property h)).trans
    exact loss_cut_le (fun s : S => escapes S (R s.val)) (hh.trans_eq (sq t))
  have injR (a : K) : Function.Injective (R a) := by intro x y h; exact sub_right_inj.mp h
  have shift (a b : K) (ha : Good a) (hb : Good b) : escapes S (·+(a-b)) ≤ 2*t := by
    have h := loss_sample S (R a) (injR a) (fun y => R b y ∈ S)
    have he (x : K) : R b (R a x) = x+(a-b) := by dsimp [R]; abel
    simp only [he] at h
    exact h.trans ((Nat.add_le_add ha.2 hb.2).trans_eq (by omega))
  have findGood (f : K → K) (hf : Function.Injective f) (he : escapes S f ≤ 4*t) :
      ∃ x : S, Good x.val ∧ Good (f x.val) := by
    have h₁ := (loss_sample S f hf Good).trans (Nat.add_le_add he hgood)
    have h₂ := (loss_and_le _ _).trans (Nat.add_le_add hgood h₁)
    exact exists_of_loss_lt (h₂.trans_lt (by rw [Fintype.card_coe]; omega))
  have repr (z : K) (hz : escapes S (·+z) ≤ 4*t) : ∃ a b, Good a ∧ Good b ∧ z = a-b := by
    obtain ⟨x,hx,hy⟩ := findGood (·+z) (add_left_injective z) hz
    exact ⟨x.val+z,x.val,hy,hx,by abel⟩
  let H : AddSubgroup K := {
    carrier := { z | escapes S (·+z) ≤ 2*t }
    zero_mem' := by simp [escapes, loss, hits]
    add_mem' := by
      intro z w hz hw
      change escapes S (·+z) ≤ 2*t at hz; change escapes S (·+w) ≤ 2*t at hw
      have h := loss_sample S (·+z) (add_left_injective z) (fun x => x+w ∈ S)
      simp only [add_assoc] at h
      obtain ⟨a,b,ha,hb,he⟩ := repr (z+w) (h.trans ((Nat.add_le_add hz hw).trans_eq (by omega)))
      exact he ▸ shift a b ha hb
    neg_mem' := by
      intro z hz; change escapes S (·+z) ≤ 2*t at hz
      obtain ⟨a,b,ha,hb,rfl⟩ := repr z (hz.trans (by omega))
      change escapes S (·+ -(a-b)) ≤ _; rw [neg_sub]; exact shift b a hb ha }
  obtain ⟨g,hg⟩ := exists_of_loss_lt (hgood.trans_lt (by simp; omega : t < Fintype.card S))
  have hout := (loss_mono (fun x (hx : Good (x : S).val) => show x.val-g.val ∈ H from
    shift _ _ hx hg)).trans hgood
  have hp := coset_packing S H (fun z => show escapes S (·+z.val) ≤ 2*t from z.property)
  have hsize : Nat.card H ≤ S.card+4*t := by
    apply Nat.le_of_mul_le_mul_right (c := S.card-2*t) _ (by omega)
    apply hp.trans
    have he : S.card-2*t+2*t = S.card := by omega
    nlinarith [Nat.mul_le_mul_left (2*t) (show 4*t ≤ S.card by omega),
      congrArg (· * S.card) he, congrArg (· * (4*t)) he]
  have hsurv : hits (fun x : S => x.val-g.val ∈ H) ≤ hits (fun h : H => g.val+h.val ∈ S) := by
    apply hits_map (fun x => ⟨⟨x.val.val-g.val,x.property⟩,by simp⟩)
    intro x y h; apply Subtype.ext; apply Subtype.ext; apply sub_left_inj.mp
    exact congrArg (fun z => z.val.val) h
  have h₁ := hits_add_loss (fun x : S => x.val-g.val ∈ H)
  have h₂ := hits_add_loss (fun h : H => g.val+h.val ∈ S)
  rw [Fintype.card_coe] at h₁; rw [← Nat.card_eq_fintype_card] at h₂
  refine ⟨H,g.val,g.property,hout,by omega,by omega,hsize,?_⟩
  obtain ⟨x,hx,hy⟩ := findGood (R g.val) (injR _) (hg.2.trans (by omega))
  have hxH : x.val-g.val ∈ H := shift _ _ hx hg
  have hyH : R g.val x.val-g.val ∈ H := shift _ _ hy hg
  convert H.add_mem hyH hxH using 1; dsimp [R]; abel

end
end E713.Round
