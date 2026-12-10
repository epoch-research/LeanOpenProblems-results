import Submission.LiftExtract

/-! # Lifting one vertex-disjoint class

A long extracted cycle is charged to its distinct segment IDs. If a longest
closed trail at its base is short, the entire trail is paid and that base
is retired. When there are no tours left, the forest bound pays the rest. -/
namespace EG184.Lifting
open Finset

variable {P : Segs} {labels : Family} {lab ok : ℕ → Block} {t : ℕ}

/-- `B` contains the bases of all remaining nonempty closed trails. It need
not contain all remaining labels: a retired base may still meet the forest. -/
private theorem peel (D : ClassData P labels lab ok t) (Q : Segs) (hQ : Q ⊆ P) (B : Family)
    (bases : ∀ a, CycleAt lab Q a → a ∈ B) : Bill Q ok (2*labels.card + B.card + Q.card/t) := by
  classical
  by_cases hex : ∃ a, CycleAt lab Q a
  · obtain ⟨a,ha⟩ := hex
    obtain ⟨T,hT,hmax⟩ := longest (pred := fun U : Trail lab Q => U.node 0 = a ∧ U.node U.n = a) ha
    obtain ⟨S,hS,hspos,hmin,bS⟩ := extract D hQ T (hT.2.trans hT.1.symm)
    have hsQ := hS.trans T.used_sub
    let R := Q \ S
    have hrQ : R ⊆ Q := sdiff_subset
    have hcount : R.card + S.card = Q.card := card_sdiff_add_card_eq_card hsQ
    have hdec : R.card < Q.card := by omega
    obtain ⟨B',bases',hb⟩ : ∃ B' : Family, (∀ b, CycleAt lab R b → b ∈ B') ∧
        1+(2*labels.card + B'.card + R.card/t) ≤ 2*labels.card + B.card + Q.card/t := by
      by_cases hlong : t ≤ T.n
      · refine ⟨B,fun b hh => bases b (hh.mono hrQ),?_⟩
        rw [min_eq_left hlong] at hmin
        have hsdiv : 1 ≤ S.card/t := (Nat.le_div_iff_mul_le D.pos).mpr (by simpa using hmin)
        have hdiv := Nat.div_add_div_le_add_div (x := R.card) (y := S.card) (z := t)
        rw [hcount] at hdiv; omega
      · have heq : S = T.used := eq_of_subset_of_card_le hS (by
          rw [T.card_used]; simpa [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hlong))] using hmin)
        have hret : ¬ CycleAt lab R a := by
          change ¬ CycleAt lab (Q \ S) a; rw [heq]
          rintro ⟨V,h₀,h₁⟩
          obtain ⟨U,hlen,hU₀,hU₁⟩ := T.concat V (hT.2.trans h₀.symm)
          have := hmax U ⟨hU₀.trans hT.1,hU₁.trans h₁⟩; have := V.pos; omega
        refine ⟨B.erase a,fun b hh => mem_erase.mpr ⟨fun he => hret (he ▸ hh),bases b (hh.mono hrQ)⟩,?_⟩
        rw [card_erase_of_mem (bases a ha)]; have := Nat.div_le_div_right (c := t) (card_le_card hrQ)
        have := card_pos.mpr (show B.Nonempty from ⟨a,bases a ha⟩); omega
    have bR := peel D R (hrQ.trans hQ) B' bases'
    have hpay := D.join (hsQ.trans hQ) (hrQ.trans hQ) disjoint_sdiff bS bR
    rw [show S ∪ R = Q from union_sdiff_of_subset hsQ] at hpay
    exact hpay.mono hb
  · have hs := forest_size Q labels lab (fun p hp x hx => (D.ports _ (in_ends (hQ hp) hx)).1) (fun a h => hex ⟨a,h⟩)
    exact (D.singles hQ).mono ((Nat.mul_le_mul_left 2 hs).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
termination_by Q.card

end EG184.Lifting

namespace EG184
open Lifting

/-- The exact class-lifting contract, with a single globally tail-injective
spoke set and the prescribed integer budget. -/
theorem liftClass : LiftClass := by
  intro P labels lab ok t ht hs hdis hports hsupply
  let D : ClassData P labels lab ok t := ⟨ht,hs,hdis,hports,hsupply⟩
  have h := peel D P (fun _ hh => hh) labels (by
    rintro a ⟨T,h₀,_⟩
    rw [← h₀,← (T.step 0 T.pos).1]; exact (hports _ (in_ends (T.mem 0 T.pos) (T.arc 0).src_mem)).1)
  exact h.mono (by omega)

end EG184
