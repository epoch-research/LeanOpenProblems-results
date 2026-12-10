import Submission.TrailSwitch

namespace TrailSwitch

open Equiv Equiv.Perm

variable {E : Type*} [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
theorem count_le_card (p : Perm E) : count p ≤ Fintype.card E := by
  classical
  let f : E → Orbit p := Quotient.mk _
  have h : Function.Surjective f := by rintro ⟨x⟩; exact ⟨x,rfl⟩
  simpa [count,Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f h

/-- Split successively at forbidden self-intersections. Each split costs at most one
unit of winding, but every final orbit must carry at least two units on average. -/
theorem simplify (Adm : Perm E → Prop) (Bad : Perm E → E → E → Prop) (W : Perm E → ℕ)
    (hW : ∀ q, Adm q → 2 * count q ≤ W q)
    (hs : ∀ q x y, Adm q → x ≠ y → q.SameCycle x y → Bad q x y →
      Adm (q * Equiv.swap x y) ∧ W (q * Equiv.swap x y) ≤ W q + 1)
    (p : Perm E) (hp : Adm p) :
    ∃ q, Adm q ∧ (∀ x y, x ≠ y → q.SameCycle x y → ¬Bad q x y) ∧
      count q ≤ W p - count p ∧ (∀ u v, q.SameCycle u v → p.SameCycle u v) := by
  classical
  induction hd : Fintype.card E - count p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hi : ∀ x y, x ≠ y → p.SameCycle x y → ¬Bad p x y
    · refine ⟨p,hp,hi,?_,fun _ _ h => h⟩
      have := hW p hp
      omega
    push Not at hi
    obtain ⟨x,y,hne,hcy,hb⟩ := hi
    let r := p * Equiv.swap x y
    have hc : count r = count p + 1 := count_swap p hne hcy
    obtain ⟨hr,hw⟩ := hs p x y hp hne hcy hb
    change Adm r at hr
    change W r ≤ W p + 1 at hw
    have hc' := count_le_card r
    obtain ⟨q,hq,hqb,hqw,hqr⟩ := ih (Fintype.card E - count r) (by omega) r hr rfl
    refine ⟨q,hq,hqb,by omega, fun u v huv => ?_⟩
    exact refine_swap p hcy (hqr u v huv)

end TrailSwitch
