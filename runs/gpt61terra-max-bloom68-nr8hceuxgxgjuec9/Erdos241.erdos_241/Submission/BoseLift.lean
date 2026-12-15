import Submission.BoseCyclic

/-!
# Lifting cyclic B_r sets to positive integer representatives

The chosen representatives are `val(x) + 1`, hence lie in `[1,M]` even for
the zero residue. Translation by 1 does not affect equal sums of multisets of
the same size.
-/

open Finset

namespace BoseLift

/-- All equal `r`-term sums modulo `M` are trivial, including repetitions. -/
def IsCyclicBr (A : Finset ℕ) (M r : ℕ) : Prop :=
  ∀ m n : Multiset ℕ, m.card = r → n.card = r →
    (∀ x ∈ m, x ∈ A) → (∀ x ∈ n, x ∈ A) →
    m.sum % M = n.sum % M → m = n

/-- A modular injection with unique `r`-term sums yields a same-size cyclic
B_r set in the positive interval `[1,M]`. -/
theorem lift_embedding {F : Type*} [Finite F] [Nonempty F] {M r : ℕ}
    (hM : M ≠ 0) (e : F ↪ ZMod M)
    (he : ∀ s t : Multiset F, s.card = r → t.card = r →
      (s.map e).sum = (t.map e).sum → s = t) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 M ∧ A.card = Nat.card F ∧ IsCyclicBr A M r := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  letI : NeZero M := ⟨hM⟩
  let label : F → ℕ := fun a => (e a).val + 1
  have hlabel : Function.Injective label := by
    intro a b h
    apply e.injective
    apply ZMod.val_injective M
    exact Nat.add_right_cancel h
  let A : Finset ℕ := univ.image label
  have hsub : A ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    have hlt := ZMod.val_lt (e a)
    simp only [mem_Icc, label]
    omega
  have hcard : A.card = Nat.card F := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hlabel, card_univ, Fintype.card_eq_nat_card]
  have hlift (m : Multiset ℕ) (hm : ∀ x ∈ m, x ∈ A) :
      ∃ s : Multiset F, s.map label = m := by
    let inv : ℕ → F := Function.invFun label
    refine ⟨m.map inv, ?_⟩
    rw [Multiset.map_map]
    calc
      m.map (label ∘ inv) = m.map id := by
        apply Multiset.map_congr rfl
        intro x hx
        obtain ⟨a, _, ha⟩ := mem_image.mp (hm x hx)
        change label (Function.invFun label x) = x
        rw [← ha]
        exact Function.apply_invFun_apply
      _ = m := Multiset.map_id m
  have hsum (m : Multiset F) :
      ((m.map label).sum : ZMod M) = (m.map e).sum + (m.card : ZMod M) := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
          Nat.cast_add, Nat.cast_one, Nat.cast_succ, label, ZMod.natCast_zmod_val, ih]
        abel
  refine ⟨A, hsub, hcard, ?_⟩
  intro m n hm hn hmem hnem hmod
  obtain ⟨s, hs⟩ := hlift m hmem
  obtain ⟨t, ht⟩ := hlift n hnem
  have hsc : s.card = r := by
    simpa only [← Multiset.card_map label s, hs] using hm
  have htc : t.card = r := by
    simpa only [← Multiset.card_map label t, ht] using hn
  have hmod' : (s.map label).sum % M = (t.map label).sum % M := by
    simpa only [hs, ht] using hmod
  have hcast : ((s.map label).sum : ZMod M) = ((t.map label).sum : ZMod M) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
  rw [hsum s, hsum t, hsc, htc] at hcast
  have hst : s = t := he s t hsc htc (add_right_cancel hcast)
  calc
    m = s.map label := hs.symm
    _ = t.map label := congrArg (Multiset.map label) hst
    _ = n := ht

#print axioms lift_embedding

end BoseLift
