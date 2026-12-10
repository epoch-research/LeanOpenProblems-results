import Submission.CriticalBinom

/-!
# Vertex deletion and the two matching endpoints

If deleting `v` leaves no `k`-matching, we may use the bound for forbidden
matching size `k` on that deletion. Allowing every edge through `v` costs at
most one full link. `Critical.lift_one` accounts for this cost at both endpoints.
-/

namespace Erdos1020.Critical
open Finset Shift

/-- The two candidate extremal sizes, with `k` the forbidden matching size. -/
abbrev bound (n r k : ℕ) := max ((r*k-1).choose r) (Trace.starCount n (k-1) r)

/-- A `k`-matching survives the deletion of each individual vertex. -/
def Resilient {n : ℕ} (A : Family n) (k : ℕ) : Prop :=
  ∀ v : Fin n, ¬ NoMatching (A.nonMemberSubfamily v) k

/-- The family-level bound restricted to shifted, vertex-deletion-resilient systems. -/
def ResilientBound (n r k b : ℕ) : Prop := ∀ A : Family n, IsShifted A → Uniform A r →
    NoMatching A k → Resilient A (k-1) → A.card ≤ b

private theorem card_critical {n r k b : ℕ} {A : Family (n+1)} (hu : Uniform A r)
    (v : Fin (n+1)) (hm : NoMatching (A.nonMemberSubfamily v) k) (hyp : UpperBound n r k b) :
    A.card ≤ b + n.choose (r-1) := by
  classical
  let f := v.succAboveEmb
  let D : Family n := univ.filter fun e => e.map f ∈ A
  have hD (e : Finset (Fin n)) : e ∈ D ↔ e.map f ∈ A := by simp [D]
  have avoid (e : Finset (Fin n)) : v ∉ e.map f := by
    rintro h
    obtain ⟨x, _, hx⟩ := mem_map.mp h
    exact Fin.succAbove_ne v x hx
  have eqD : D.card = (A.nonMemberSubfamily v).card := by
    apply card_nbij (map f) (fun e he => mem_nonMemberSubfamily.mpr ⟨(hD _).mp he, avoid e⟩)
      (map_injective f).injOn
    intro a ha
    obtain ⟨ha, hv⟩ := mem_nonMemberSubfamily.mp ha
    let e := a.preimage f f.injective.injOn
    have hmap : e.map f = a := by
      ext x
      by_cases h : x = v
      · subst x; exact iff_of_false (avoid e) hv
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq h
      change f y = x at hy
      rw [← hy, mem_map' f, mem_preimage]
    exact ⟨e, (hD _).mpr (hmap ▸ ha), hmap⟩
  have hdu : Uniform D r := fun e he => (card_map f).symm.trans (hu _ ((hD e).mp he))
  have hdm : NoMatching D k := by
    rintro ⟨M, hM, hc, hd⟩
    refine hm ⟨M.image (map f), ?_, (card_image_of_injective _ (map_injective f)).trans hc, ?_⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact mem_nonMemberSubfamily.mpr ⟨(hD _).mp (hM ha), avoid a⟩
    · intro e he a ha hne
      obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
      exact (disjoint_map f).mpr (hd hx hy fun h => hne (congrArg (map f) h))
  have hsub : A.memberSubfamily v ⊆ (univ.erase v).powersetCard (r-1) := by
    intro e he
    obtain ⟨h, hv⟩ := mem_memberSubfamily.mp he
    have hr := hu _ h
    rw [card_insert_of_notMem hv] at hr
    exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr ⟨fun h => hv (h ▸ hx), mem_univ _⟩, by omega⟩
  have hL := card_le_card hsub
  simp only [card_powersetCard, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin,
    Nat.add_one_sub_one] at hL
  have h := hyp D hdu hdm
  have heq := card_memberSubfamily_add_card_nonMemberSubfamily v A
  omega

/-- Assuming the bound for one fewer matched edge, only deletion-resilient shifted
families can exceed the maximum of the two candidate sizes. -/
theorem upper_of_resilient {n r k : ℕ} (hr : 3 ≤ r) (hk : 2 ≤ k) (hn : r*(k+1)-1 ≤ n+1)
    (prev : UpperBound n r k (bound n r k))
    (hyp : ResilientBound (n+1) r (k+1) (bound (n+1) r (k+1))) :
    UpperBound (n+1) r (k+1) (bound (n+1) r (k+1)) := by
  classical
  apply upperBound_iff_shifted.mpr
  intro A hs hu hm
  by_cases h : Resilient A k
  · exact hyp A hs hu hm h
  unfold Resilient at h
  push Not at h
  obtain ⟨v, hv⟩ := h
  exact (card_critical hu v hv prev).trans (lift_one hr hk hn)

end Erdos1020.Critical
