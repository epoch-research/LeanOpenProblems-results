import Mathlib

/-! The finite two-colour focusing argument of `ShadowMarkedRamsey`, with
asymmetric targets and an arbitrary finite ground set. -/
namespace Shadow713.Trace.Repeat
open Finset Function
open scoped Classical
universe u

private def Mono {X : Type*} (r : ℕ) (c : Finset X → Bool) (p : Bool) (s : Finset X) :=
  ∀ u ⊆ s, u.card = r → c u = p

private def Ram (r a b N : ℕ) := ∀ (X : Type u) (S : Finset X), N ≤ S.card → ∀ c : Finset X → Bool,
  (∃ s ⊆ S, a ≤ s.card ∧ Mono r c true s) ∨ (∃ s ⊆ S, b ≤ s.card ∧ Mono r c false s)

private theorem mono_join {X : Type*} {r : ℕ} {v : X} {s : Finset X} {c : Finset X → Bool} {p : Bool}
    (h : Mono (r+1) c p s) (h' : Mono r (fun u ↦ c (insert v u)) p s) : Mono (r+1) c p (insert v s) := by
  intro u hu hcard
  by_cases hv : v ∈ u
  · rw [← insert_erase hv]; apply h'
    · intro x hx; exact (mem_insert.mp (hu (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
    · rw [card_erase_of_mem hv,hcard]; omega
  · exact h u (fun x hx ↦ (mem_insert.mp (hu hx)).resolve_left fun e ↦ hv (e ▸ hx)) hcard

private theorem ram_exists (r a b : ℕ) : ∃ N, Ram.{u} r a b N := by
  induction r generalizing a b with
  | zero =>
    refine ⟨max a b,fun X S hs c ↦ ?_⟩
    cases he : c ∅ with
    | false => exact Or.inr ⟨S,Subset.rfl,(le_max_right ..).trans hs,fun u _ hu ↦ (card_eq_zero.mp hu) ▸ he⟩
    | true => exact Or.inl ⟨S,Subset.rfl,(le_max_left ..).trans hs,fun u _ hu ↦ (card_eq_zero.mp hu) ▸ he⟩
  | succ r ih =>
    induction a generalizing b with
    | zero => exact ⟨0,fun _ _ _ _ ↦ Or.inl ⟨∅,empty_subset _,by simp,by simp [Mono]⟩⟩
    | succ a ia =>
      induction b with
      | zero => exact ⟨0,fun _ _ _ _ ↦ Or.inr ⟨∅,empty_subset _,by simp,by simp [Mono]⟩⟩
      | succ b ib =>
        obtain ⟨A,hA⟩ := ia (b+1)
        obtain ⟨B,hB⟩ := ib
        obtain ⟨N,hN⟩ := ih A B
        refine ⟨N+1,fun X S hs c ↦ ?_⟩
        obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < S.card)
        have hs' : N ≤ (S.erase v).card := by rw [card_erase_of_mem hv]; omega
        rcases hN X _ hs' (fun u ↦ c (insert v u)) with ⟨s,hs,hn,hp⟩|⟨s,hs,hn,hp⟩
        · have hsub := hs.trans (erase_subset v S)
          rcases hA X s hn c with ⟨t,ht,hc,hm⟩|⟨t,ht,hc,hm⟩
          · have hvt : v ∉ t := fun h ↦ notMem_erase v S (hs (ht h))
            exact Or.inl ⟨insert v t,insert_subset hv (ht.trans hsub),by simpa [card_insert_of_notMem hvt] using Nat.succ_le_succ hc,
              mono_join hm (fun u hu ↦ hp u (hu.trans ht))⟩
          · exact Or.inr ⟨t,ht.trans hsub,hc,hm⟩
        · have hsub := hs.trans (erase_subset v S)
          rcases hB X s hn c with ⟨t,ht,hc,hm⟩|⟨t,ht,hc,hm⟩
          · exact Or.inl ⟨t,ht.trans hsub,hc,hm⟩
          · have hvt : v ∉ t := fun h ↦ notMem_erase v S (hs (ht h))
            exact Or.inr ⟨insert v t,insert_subset hv (ht.trans hsub),by simpa [card_insert_of_notMem hvt] using Nat.succ_le_succ hc,
              mono_join hm (fun u hu ↦ hp u (hu.trans ht))⟩

/-- A red ten-set or a blue seven-set in a two-colouring of triples. -/
theorem seed_ramsey : ∃ R : ℕ, ∀ (X : Type u) (S : Finset X), R ≤ S.card →
    ∀ c : Finset X → Bool,
    (∃ L ⊆ S, L.card = 10 ∧ ∀ t ⊆ L, t.card = 3 → c t = true) ∨
    (∃ L ⊆ S, L.card = 7 ∧ ∀ t ⊆ L, t.card = 3 → c t = false) := by
  obtain ⟨R,hR⟩ := ram_exists.{u} 3 10 7
  refine ⟨R, fun X S hS c ↦ ?_⟩
  rcases hR X S hS c with ⟨s,hs,hn,h⟩|⟨s,hs,hn,h⟩ <;>
    obtain ⟨t,ht,htn⟩ := exists_subset_card_eq hn
  · exact Or.inl ⟨t,ht.trans hs,htn,fun q hq ↦ h q (hq.trans ht)⟩
  · exact Or.inr ⟨t,ht.trans hs,htn,fun q hq ↦ h q (hq.trans ht)⟩

end Shadow713.Trace.Repeat
