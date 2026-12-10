import Submission.PathCapSide
import Submission.TwoPathLocal

/-! # Discharging a descent that stops at length two

Map actual paths to ordered triples without multiplicity. This is only a
bridge to the two-path theorem; no two-path is subjected to the longer-path
parity extension.
-/
namespace E571.PathCap
open Finset SimpleGraph
variable {n M d L : ℕ} {H : Host n}

lemma abundant_of_heavy_two (F : Finset (Path H 2)) (s : Bool) (orient : ∀ p ∈ F, H.side (p.pt 0) = s)
    (heavy : Heavy F M) (dense : n*d^2 ≤ L*#F) : TwoPath.Abundant H s M d L := by
  classical
  have ext₂ (p q : Path H 2) (e₀ : p.pt 0 = q.pt 0) (e₁ : p.pt 1 = q.pt 1) (e₂ : p.pt 2 = q.pt 2) : p = q := by
    apply Path.ext_pt; intro i hi; interval_cases i <;> assumption
  let triple (p : ↥F) := (p.val.pt 0,p.val.pt 1,p.val.pt 2)
  apply TwoPath.abundant_of_observations H s M triple (fun p q he => Subtype.ext
    (ext₂ _ _ (congrArg Prod.fst he) (congrArg (fun v => v.2.1) he) (congrArg (fun v => v.2.2) he))) _ (by simpa using dense)
  intro p; apply (TwoPath.mem_triples H s M).mpr
  have bound := card_le_card_of_injOn (fun r : Path H 2 => r.pt 1) (s := fiber F Path.ends p.val.ends)
    (t := TwoPath.middles H (p.val.pt 0) (p.val.pt 2)) (by
      intro q hq; have e := (mem_fiber.mp hq).2
      have l : q.pt 0 = p.val.pt 0 := congrArg Prod.fst e
      have r : q.pt 2 = p.val.pt 2 := congrArg Prod.snd e
      change q.pt 1 ∈ TwoPath.middles H (p.val.pt 0) (p.val.pt 2)
      rw [TwoPath.mem_middles,← l,← r]; exact ⟨q.next 0 (by decide),(q.next 1 (by decide)).symm⟩) (by
      intro q hq r hr e
      have he := (mem_fiber.mp hq).2.trans (mem_fiber.mp hr).2.symm
      exact ext₂ _ _ (congrArg Prod.fst he) e (congrArg Prod.snd he))
  refine ⟨p.val.next 0 (by decide),p.val.next 1 (by decide),?_,orient _ p.property,?_,(heavy _ p.property).le.trans bound⟩
  · intro e; have := p.val.pt_inj (by decide : 0 ≤ 2) le_rfl e; omega
  · rw [p.val.side_pt (i := 2) le_rfl,orient _ p.property]; simp [Chain.turn]

lemma some_abundant_of_heavy_two (F : Finset (Path H 2)) (heavy : Heavy F M) (dense : n*d^2 ≤ L*#F) :
    ∃ s, TwoPath.Abundant H s M d (2*L) := by
  obtain ⟨s,many⟩ := orient_half F
  exact ⟨s,abundant_of_heavy_two (onSide F s) s (fun _ hp => (mem_filter.mp hp).2) (heavy.onSide s)
    (dense.trans (by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left L many))⟩

end E571.PathCap
