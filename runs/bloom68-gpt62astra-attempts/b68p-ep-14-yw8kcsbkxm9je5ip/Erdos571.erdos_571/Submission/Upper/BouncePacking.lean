import Submission.Upper.LocalDefs

/-! # Bounded avoidance and disjoint packings of ordered simple paths -/

namespace Erdos571.Local.Bounce
open Finset SimpleGraph Batch

variable {V : Type*} {G : SimpleGraph V} {j S : ℕ}

/-- Only interiors are tested: the forbidden set need not exclude the ends. -/
def Avoid (p : Segment G j) (T : Finset V) : Prop :=
  ∀ a, 0 < a → a < j → p.get a ∉ T

open Classical in
noncomputable def inside (p : Segment G j) : Finset V := ((range j).erase 0).image p.get

lemma inside_card_le (p : Segment G j) : (inside p).card ≤ j :=
  by classical exact card_image_le.trans ((card_le_card (erase_subset ..)).trans_eq (card_range _))

lemma mem_inside (p : Segment G j) {a : ℕ} (ha : 0 < a) (hb : a < j) : p.get a ∈ inside p := by
  classical exact mem_image_of_mem _ (mem_erase.mpr ⟨ha.ne',mem_range.mpr hb⟩)

/-- As in `RichEnds`, but with an arbitrary constraint on each retained witness. -/
def Packed (ok : Segment G j → Prop) (S : ℕ) : Prop :=
  ∃ f : Fin S → Segment G j, (∀ i, ok (f i)) ∧
    ∀ i l, i ≠ l → ∀ a, 0 < a → a < j → ∀ b, 0 < b → b < j → (f i).get a ≠ (f l).get b

/-- Greedily grow a packing, forbidding only the union of earlier interiors. -/
theorem packed_of_avoid {ok : Segment G j → Prop}
    (draw : ∀ T : Finset V, T.card ≤ j*S → ∃ p, ok p ∧ Avoid p T) : Packed ok S := by
  classical
  induction S with
  | zero => exact ⟨Fin.elim0,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ S ih =>
    obtain ⟨f,hf,sep⟩ := ih (fun T h ↦ draw T (h.trans (Nat.mul_le_mul_left _ (by omega))))
    let T := univ.biUnion (fun i ↦ inside (f i))
    have hT : T.card ≤ j*S := by
      simpa only [card_univ,Fintype.card_fin,mul_comm] using
        card_biUnion_le_card_mul univ _ j (fun i _ ↦ inside_card_le (f i))
    obtain ⟨p,hok,hav⟩ := draw T (hT.trans (Nat.mul_le_mul_left _ (by omega)))
    have fresh (i : Fin S) (a : ℕ) (ha : 0<a) (ha' : a<j) (b : ℕ) (hb : 0<b) (hb' : b<j) :
        p.get a ≠ (f i).get b := fun e ↦ hav a ha ha' (e ▸ mem_biUnion.mpr ⟨i,mem_univ _,mem_inside _ hb hb'⟩)
    refine ⟨Fin.cons p f,Fin.cases hok hf,?_⟩
    intro i l
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun l' ↦ ?_) l
    · intro h; exact (h rfl).elim
    · intro _; exact fresh l'
    · intro _ a ha ha' b hb hb'; exact (fresh i' b hb hb' a ha ha').symm
    · intro h; exact sep i' l' (fun e ↦ h (congrArg Fin.succ e))

/-- A forbidden name spoils at most one path of an internally disjoint packing. -/
theorem avoid_of_packed {ok : Segment G j → Prop} (pack : Packed ok S)
    (T : Finset V) (small : T.card < S) : ∃ p, ok p ∧ Avoid p T := by
  classical
  obtain ⟨f,hf,sep⟩ := pack
  by_contra! hn
  have hit (i : Fin S) : ∃ a, 0<a ∧ a<j ∧ (f i).get a ∈ T := by
    simpa only [Avoid,not_forall,exists_prop,not_not] using hn (f i) (hf i)
  choose a hpos hlt hmem using hit
  let v (i : Fin S) : T := ⟨(f i).get (a i), hmem i⟩
  have hinj : Function.Injective v := by
    intro i l e
    by_contra h
    exact sep i l h (a i) (hpos i) (hlt i) (a l) (hpos l) (hlt l) (congrArg Subtype.val e)
  have := Fintype.card_le_of_injective v hinj
  simp only [Fintype.card_coe,Fintype.card_fin] at this
  omega

end Erdos571.Local.Bounce
