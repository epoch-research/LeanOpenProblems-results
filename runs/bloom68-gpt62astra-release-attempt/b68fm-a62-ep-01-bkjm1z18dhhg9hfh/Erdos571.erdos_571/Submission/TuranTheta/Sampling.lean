import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A finite union bound for two specified coordinates in an iid uniform sample.
It is applied separately in each endpoint fiber before summing with weight `w²`. -/
namespace TuranTheta
open Finset

lemma card_of_cover {X I : Type*} [Fintype X] [Fintype I] (P : I → X → Prop)
    [∀ i, DecidablePred (P i)] (h : ∀ x, ∃ i, P i x) :
    Fintype.card X ≤ ∑ i, Fintype.card {x // P i x} := by
  classical
  calc _ = (univ.biUnion fun i ↦ univ.filter (P i)).card := by
          rw [show (univ.biUnion fun i ↦ univ.filter (P i)) = univ by ext; simpa using h _ , card_univ]
       _ ≤ _ := by simpa only [Fintype.card_subtype] using
                       (card_biUnion_le (s := univ) (t := fun i ↦ univ.filter (P i)))

/-- If every sample has a bad pair of distinct coordinates, the bad ordered pairs
occupy at least `1/t²` of the square, including when the fiber is empty. -/
lemma sample_bound {X : Type*} [Fintype X] (t : ℕ) (ht : 2 ≤ t) (Bad : X × X → Prop)
    [DecidablePred Bad] (hbad : ∀ f : Fin t → X, ∃ i j, i ≠ j ∧ Bad (f i,f j)) :
    Fintype.card X ^ 2 ≤ t^2 * Fintype.card {p // Bad p} := by
  classical
  let P (ij : Fin t × Fin t) (f : Fin t → X) := ij.1 ≠ ij.2 ∧ Bad (f ij.1,f ij.2)
  have hb (ij : Fin t × Fin t) : Fintype.card {f // P ij f} ≤
      Fintype.card {p // Bad p} * Fintype.card X ^ (t-2) := by
    obtain ⟨i,j⟩ := ij
    by_cases he : i = j
    · subst j; simp [P]
    let Rem := {l : Fin t // l ∉ ({i,j} : Finset (Fin t))}
    have hc : Fintype.card Rem = t-2 := by
      change Fintype.card {l : Fin t // ¬l ∈ ({i,j} : Finset _)} = _
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Finset.card_pair he]
    let enc (f : {f // P (i,j) f}) : {p // Bad p} × (Rem → X) :=
      (⟨(f.val i, f.val j), f.prop.2⟩, fun l ↦ f.val l)
    have hi : Function.Injective enc := by
      intro f g e; apply Subtype.ext; funext l
      have h₁ := congrArg (fun a : {p // Bad p} × (Rem → X) ↦ a.1.val) e
      by_cases hl : l = i
      · subst l; exact congrArg Prod.fst h₁
      by_cases hj : l = j
      · subst l; exact congrArg Prod.snd h₁
      exact congrArg (fun a : {p // Bad p} × (Rem → X) ↦ a.2 ⟨l,by simp [hl,hj]⟩) e
    simpa only [Fintype.card_prod, Fintype.card_fun, hc] using Fintype.card_le_of_injective enc hi
  have h := (card_of_cover P (fun f ↦ by obtain ⟨i,j,h⟩ := hbad f; exact ⟨(i,j),h⟩)).trans
    (sum_le_sum fun ij _ ↦ hb ij)
  simp only [Fintype.card_fun, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul, ← sq, ← mul_assoc] at h
  by_cases hz : Fintype.card X = 0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card X ^ (t-2)) _ (pow_pos (Nat.pos_of_ne_zero hz) _)
  rwa [← pow_add, show 2+(t-2)=t by omega]

end TuranTheta
