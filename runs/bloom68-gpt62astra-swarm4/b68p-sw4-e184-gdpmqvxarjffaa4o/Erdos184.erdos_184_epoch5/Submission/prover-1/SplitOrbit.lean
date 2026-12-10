import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.EquivFin

/-! Swapping two transitions of a tour, and counting the resulting orbits. -/

namespace Erdos184.Ordered

variable {E V : Type*}

/-- Count transitions whose outgoing destination is less than the incoming source. -/
def score [Fintype E] [LinearOrder V] (tail head : E → V) (p : Equiv.Perm E) : ℕ :=
  (Finset.univ.filter (fun a ↦ head (p a) < tail a)).card

namespace Tour

/-- All the orbits, including singleton orbits. -/
abbrev Orb (p : Equiv.Perm E) := Quotient (Equiv.Perm.SameCycle.setoid p)

/-- Orbit of an edge. -/
abbrev cl (p : Equiv.Perm E) (a : E) : Orb p := Quotient.mk _ a

@[simp] theorem cl_apply (p : Equiv.Perm E) (a : E) : cl p (p a) = cl p a :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl p a).apply_left)

theorem cl_eq_iff (p : Equiv.Perm E) {a b : E} : cl p a = cl p b ↔ p.SameCycle a b :=
  Quotient.eq

section Swap

variable [Fintype E] [DecidableEq E] (p : Equiv.Perm E) {a b : E}

private theorem propagate {P : E → Prop} (h : ∀ x, P x → P (p x)) {x y : E}
    (hxy : p.SameCycle x y) (hx : P x) : P y := by
  have iter (n : ℕ) : P ((p ^ n) x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih => simpa [pow_succ', Equiv.Perm.mul_apply] using h _ ih
  obtain ⟨n, _, _, rfl⟩ := hxy.exists_pow_eq p
  exact iter n

/-- In the original cyclic order the arc `(a,b]` is invariant after the swap:
`b` now returns to `p a`. In particular the modified permutation separates `a` and `b`. -/
private theorem split_separates (hab : a ≠ b) (hc : p.SameCycle a b) :
    ¬ (p * Equiv.swap a b).SameCycle b a := by
  have ha : a ∈ p.support := Equiv.Perm.mem_support.mpr (fun h ↦ hab (hc.eq_of_left h))
  obtain ⟨n, hlen, hlast⟩ := hc.exists_pow_eq_of_mem_support ha
  have hn : 0 < n := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    exact hab (by simpa using hlast)
  let S (x : E) := ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ (p ^ i) a = x
  have hb : S b := ⟨n, hn, le_rfl, hlast⟩
  have hna : ¬S a := by
    rintro ⟨i, hi, hi', he⟩
    have hm : a ∈ (p.cycleOf a).support := Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨.rfl, ha⟩
    exact Nat.not_dvd_of_pos_of_lt hi (hi'.trans_lt hlen)
      (((p.isCycleOn_support_cycleOf a).pow_apply_eq hm).mp he)
  have hclosed (x : E) (hx : S x) : S ((p * Equiv.swap a b) x) := by
    by_cases hxb : x = b
    · subst x
      exact ⟨1, by decide, hn, by simp [Equiv.Perm.mul_apply]⟩
    have hxa : x ≠ a := fun he ↦ hna (he ▸ hx)
    obtain ⟨i, _, hin, rfl⟩ := hx
    have hne : i ≠ n := fun he ↦ hxb (he ▸ hlast)
    exact ⟨i+1, by omega, by omega, by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hxa hxb]⟩
  exact fun h ↦ hna (propagate _ hclosed h hb)

open scoped Classical in
/-- A swap within an orbit strictly increases the number of orbits. We only need
strict growth, not a formula for the new cycle type. -/
theorem card_orb_lt_swap (hab : a ≠ b) (hc : p.SameCycle a b) :
    Fintype.card (Orb p) < Fintype.card (Orb (p * Equiv.swap a b)) := by
  let q := p * Equiv.swap a b
  have hstep (x : E) : p.SameCycle x (q x) := by
    change p.SameCycle x (p (Equiv.swap a b x))
    apply Equiv.Perm.SameCycle.apply_right
    by_cases hxa : x = a
    · simpa [hxa] using hc
    by_cases hxb : x = b
    · simpa [hxb] using hc.symm
    rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have href {x y : E} (h : q.SameCycle x y) : p.SameCycle x y :=
    propagate q (P := fun z ↦ p.SameCycle x z) (fun z hz ↦ hz.trans (hstep z)) h .rfl
  let f : Orb q → Orb p := Quotient.lift (cl p) (fun _ _ h ↦ Quotient.sound (href h))
  refine Fintype.card_lt_of_surjective_not_injective f ?_ ?_
  · intro t
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective t
    exact ⟨cl q x, rfl⟩
  · intro hi
    exact split_separates p hab hc ((cl_eq_iff q).mp
      (hi (a₁ := cl q b) (a₂ := cl q a) (Quotient.sound hc.symm : cl p b = cl p a)))

omit [Fintype E] in
/-- At a common head, exchanging the outgoing edges still gives composable tours. -/
theorem composable_swap (tail head : E → V) (h : ∀ x, tail (p x) = head x)
    (he : head a = head b) (x : E) : tail ((p * Equiv.swap a b) x) = head x := by
  rw [Equiv.Perm.mul_apply, h]
  by_cases hxa : x = a
  · simpa [hxa] using he.symm
  by_cases hxb : x = b
  · simpa [hxb] using he
  rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Of the two changed transitions, the one receiving the larger destination cannot
become a new descent. Thus at most one new descent is introduced. -/
theorem score_swap_le [LinearOrder V] (tail head : E → V) (a b : E) :
    score tail head (p * Equiv.swap a b) ≤ score tail head p + 1 := by
  let D := Finset.univ.filter (fun x ↦ head (p x) < tail x)
  let D' := Finset.univ.filter (fun x ↦ head ((p * Equiv.swap a b) x) < tail x)
  change D'.card ≤ D.card + 1
  rcases le_total (head (p a)) (head (p b)) with h | h
  · refine (Finset.card_le_card (show D' ⊆ insert b D from ?_)).trans (Finset.card_insert_le _ _)
    intro x hx
    by_cases hxb : x = b
    · simp [hxb]
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have hd := (Finset.mem_filter.mp hx).2
    by_cases hxa : x = a
    · subst x
      exact h.trans_lt (by simpa [Equiv.Perm.mul_apply] using hd)
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb] using hd
  · refine (Finset.card_le_card (show D' ⊆ insert a D from ?_)).trans (Finset.card_insert_le _ _)
    intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    have hd := (Finset.mem_filter.mp hx).2
    by_cases hxb : x = b
    · subst x
      exact h.trans_lt (by simpa [Equiv.Perm.mul_apply] using hd)
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb] using hd

end Swap
end Tour
end Erdos184.Ordered
