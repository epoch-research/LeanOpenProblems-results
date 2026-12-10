import Submission.BandGoals

/-! Greedy colouring of whole rows. An occurrence rules out at most `k - 1`
other rows at its middle, and a row has at most `k` occurrences. -/
namespace EG.Bands.Routing
open Finset
variable {V : Type*} [DecidableEq V]

private def others (T : Finset (V × V)) (e : V × V) : Finset V :=
  (((T.filter (fun a => a.2 = e.2)).erase e).image Prod.fst)

private def conflicts (T : Finset (V × V)) (v : V) : Finset V :=
  (T.filter (fun e => e.1 = v)).biUnion (others T)

private theorem conflicts_card (T : Finset (V × V)) (v : V) (k : ℕ)
    (hrow : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ k)
    (hmid : ∀ x, (T.filter (fun e => e.2 = x)).card ≤ k) :
    (conflicts T v).card ≤ k * (k-1) := by
  refine (card_biUnion_le_card_mul _ _ (k-1) ?_).trans (Nat.mul_le_mul_right _ (hrow v))
  intro e he
  have hm : e ∈ T.filter (fun a => a.2 = e.2) := mem_filter.mpr ⟨(mem_filter.mp he).1,rfl⟩
  apply card_image_le.trans
  rw [card_erase_of_mem hm]
  exact Nat.sub_le_sub_right (hmid e.2) 1

private theorem mem_conflicts {T : Finset (V × V)} {e a : V × V} (he : e ∈ T) (ha : a ∈ T)
    (hne : e ≠ a) (hm : e.2 = a.2) : a.1 ∈ conflicts T e.1 :=
  mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,mem_image_of_mem Prod.fst
    (mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨ha,hm.symm⟩⟩)⟩

/-- On a single colour class the middle identifies the occurrence. In particular
we never split one row among different projected incidence graphs. -/
theorem colour_rows (R : Finset V) (T : Finset (V × V)) (k : ℕ)
    (hrow : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ k)
    (hmid : ∀ x, (T.filter (fun e => e.2 = x)).card ≤ k) :
    ∃ c : V → Fin (k*(k-1)+1), ∀ e ∈ T, e.1 ∈ R → ∀ a ∈ T, a.1 ∈ R →
      e.2 = a.2 → c e.1 = c a.1 → e = a := by
  induction R using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert v R hv ih =>
    obtain ⟨c,hc⟩ := ih
    have hb := card_image_le (s := conflicts T v) (f := c) |>.trans (conflicts_card T v k hrow hmid)
    obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
      (show ((conflicts T v).image c).card < (univ : Finset (Fin (k*(k-1)+1))).card by
        simpa using Nat.lt_succ_of_le hb)
    refine ⟨fun w => if w = v then d else c w,?_⟩
    intro e he her a ha har hm hcol
    by_cases h : e.1 = a.1
    · exact Prod.ext h hm
    have hne : e ≠ a := fun eq => h (congrArg Prod.fst eq)
    by_cases h₁ : e.1 = v
    · have h₂ : a.1 ≠ v := fun eq => h (h₁.trans eq.symm)
      have hf := mem_image_of_mem c (h₁ ▸ mem_conflicts he ha hne hm : a.1 ∈ conflicts T v)
      exact (hd ((by simpa [h₁,h₂] using hcol : d = c a.1) ▸ hf)).elim
    by_cases h₂ : a.1 = v
    · have hf := mem_image_of_mem c (h₂ ▸ mem_conflicts ha he hne.symm hm.symm : e.1 ∈ conflicts T v)
      exact (hd ((by simpa [h₁,h₂] using hcol : c e.1 = d) ▸ hf)).elim
    exact hc e he ((mem_insert.mp her).resolve_left h₁) a ha
      ((mem_insert.mp har).resolve_left h₂) hm (by simpa [h₁,h₂] using hcol)

end EG.Bands.Routing
