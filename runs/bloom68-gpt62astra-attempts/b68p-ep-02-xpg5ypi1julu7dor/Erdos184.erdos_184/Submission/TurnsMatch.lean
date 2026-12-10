import Submission.Core

/-! Perfect matchings for finite regular incidence relations (the two directions of a paired trail). -/
namespace EG.Turns
open Finset
open scoped Classical

/-- A finite, positive, biregular relation of equal degrees has a perfect matching. -/
private theorem regular_match {X Y : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop) [DecidableRel R]
    {d : ℕ} (hd : 0 < d) (ha : ∀ x, (univ.filter (R x)).card = d)
    (hb : ∀ y, (univ.filter (R · y)).card = d) : ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  classical
  let N (x : X) := univ.filter (R x)
  have hc := card_mul_eq_card_mul R (s := univ) (t := univ) (fun x _ => ha x) (fun y _ => hb y)
  simp only [card_univ] at hc
  have cc := Nat.eq_of_mul_eq_mul_right hd hc
  obtain ⟨f, hf, hr⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro S
    refine Nat.le_of_mul_le_mul_right ?_ hd
    apply card_mul_le_card_mul R
    · intro x hx
      have eq : (S.biUnion N).bipartiteAbove R x = N x := by
        ext y; simp only [mem_bipartiteAbove, N, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact fun h => mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      rw [eq]; exact (ha x).ge
    · intro y _
      rw [← hb y]
      apply card_le_card
      exact fun x h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, cc⟩),
    fun x => (mem_filter.mp (hr x)).2⟩

/-- Decompose a two-incidence relation into complementary bijections. Orienting every
edge from the slot given by one matching to the slot given by the other gives the
orientation obtained by following and orienting the original paired circuits. -/
theorem two_matchings {X Y : Type*} [Fintype X] [Fintype Y] (R : X → Y → Prop) [DecidableRel R]
    (ha : ∀ x, (univ.filter (R x)).card = 2) (hb : ∀ y, (univ.filter (R · y)).card = 2) :
    ∃ f g : X ≃ Y, (∀ x, R x (f x)) ∧ (∀ x, R x (g x)) ∧ ∀ x, f x ≠ g x := by
  classical
  obtain ⟨f,hf⟩ := regular_match R (by decide : 0 < 2) ha hb
  let R' (x : X) (y : Y) := R x y ∧ f x ≠ y
  have la (x : X) : (univ.filter (R' x)).card = 1 := by
    have eq : univ.filter (R' x) = (univ.filter (R x)).erase (f x) := by
      ext; simp [R', eq_comm, and_comm]
    rw [eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf x⟩), ha x]
  have lb (y : Y) : (univ.filter (R' · y)).card = 1 := by
    have eq : univ.filter (R' · y) = (univ.filter (R · y)).erase (f.symm y) := by
      ext; simp [R', ← f.eq_symm_apply, and_comm]
    rw [eq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩), hb y]
  obtain ⟨g,hg⟩ := regular_match R' (by decide : 0 < 1) la lb
  exact ⟨f,g,hf,fun x => (hg x).1,fun x => (hg x).2⟩

end EG.Turns
