import Mathlib

namespace TrailSwitch

open Equiv Equiv.Perm

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- Permutation orbits, including singletons. -/
abbrev Orbit (p : Perm E) := Quotient (SameCycle.setoid p)

noncomputable def count (p : Perm E) : ℕ := Nat.card (Orbit p)

/-- Swapping successors along a cycle only refines the orbit partition. -/
theorem refine_swap (p : Perm E) {x y : E} (hxy : p.SameCycle x y)
    {u v : E} (h : (p * Equiv.swap x y).SameCycle u v) : p.SameCycle u v := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, mul_apply, sameCycle_apply_right]
    generalize hz : ((p * Equiv.swap x y) ^ n) u = z at *
    by_cases hx : z = x
    · simpa [hx] using ih.trans (hx.symm ▸ hxy)
    by_cases hy : z = y
    · simpa [hy] using ih.trans (hy.symm ▸ hxy.symm)
    simpa [swap_apply_of_ne_of_ne hx hy] using ih

/-- The two cut points belong to distinct orbits after switching. -/
theorem not_sameCycle_swap (p : Perm E) {x y : E} (hne : x ≠ y) (hxy : p.SameCycle x y) :
    ¬(p * Equiv.swap x y).SameCycle x y := by
  let q := p * Equiv.swap x y
  let h := hxy.exists_nat_pow_eq
  let k := Nat.find h
  have hk : (p ^ k) x = y := Nat.find_spec h
  have hkpos : 0 < k := (Nat.find_pos h).2 (by simpa using hne)
  let S : Set E := {z | ∃ i : ℕ, 0 < i ∧ i ≤ k ∧ (p ^ i) x = z}
  have hyS : y ∈ S := ⟨k, hkpos, le_rfl, hk⟩
  have hxS : x ∉ S := by
    rintro ⟨i, hi, hik, he⟩
    have hc : (p ^ (k - i)) x = y := by
      conv_rhs => rw [← hk, ← Nat.sub_add_cancel hik, pow_add, mul_apply, he]
    have := Nat.find_min' h hc
    change k ≤ k - i at this
    omega
  have hS : ∀ z ∈ S, q z ∈ S := by
    intro z hz
    by_cases hzy : z = y
    · subst z
      refine ⟨1, by decide, hkpos, ?_⟩
      simp [q, mul_apply]
    have hzx : z ≠ x := by rintro rfl; contradiction
    obtain ⟨i, hi, hik, rfl⟩ := hz
    have hik' : i < k := lt_of_le_of_ne hik (by rintro rfl; contradiction)
    refine ⟨i+1, by omega, by omega, ?_⟩
    simp [q, pow_succ', mul_apply, swap_apply_of_ne_of_ne hzx hzy]
  intro hxqy
  obtain ⟨n, hn : (q ^ n) y = x⟩ := hxqy.symm.exists_nat_pow_eq
  apply hxS
  rw [← hn]
  clear hn
  induction n with
  | zero => exact hyS
  | succ n ih => simpa only [pow_succ', mul_apply] using hS _ ih

/-- Each switch at distinct points on a cycle strictly increases the number of orbits. -/
theorem count_lt_swap (p : Perm E) {x y : E} (hne : x ≠ y) (hxy : p.SameCycle x y) :
    count p < count (p * Equiv.swap x y) := by
  classical
  let q := p * Equiv.swap x y
  let f : Orbit q → Orbit p := Quotient.map id (fun _ _ h => refine_swap p hxy h)
  have hsurj : Function.Surjective f := by
    rintro ⟨v⟩; exact ⟨Quotient.mk _ v, rfl⟩
  have hninj : ¬Function.Injective f := by
    intro hf
    apply not_sameCycle_swap p hne hxy
    exact Quotient.exact (hf (show f (Quotient.mk _ x) = f (Quotient.mk _ y) from Quotient.sound hxy))
  simpa [count, Nat.card_eq_fintype_card, q] using Fintype.card_lt_of_surjective_not_injective f hsurj hninj

/-- After swapping any two successors, new orbits that separate must meet one of the cuts. -/
theorem sameCycle_swap_join (q : Perm E) (x y : E) {u v : E}
    (hv : (q * Equiv.swap x y).SameCycle u v) :
    q.SameCycle u v ∨ (q.SameCycle u x ∨ q.SameCycle u y) ∧
      (q.SameCycle v x ∨ q.SameCycle v y) := by
  obtain ⟨n,rfl⟩ := hv.exists_nat_pow_eq
  clear hv
  induction n with
  | zero => exact Or.inl SameCycle.rfl
  | succ n ih =>
    rw [pow_succ', mul_apply, mul_apply, sameCycle_apply_right,
        sameCycle_apply_left, sameCycle_apply_left]
    generalize h : ((q * Equiv.swap x y)^n) u = z at *
    by_cases hx : z = x
    · rw [hx,Equiv.swap_apply_left]; rw [hx] at ih
      apply Or.inr
      exact ⟨ih.elim Or.inl And.left, Or.inr SameCycle.rfl⟩
    by_cases hy : z = y
    · rw [hy,Equiv.swap_apply_right]; rw [hy] at ih
      apply Or.inr
      exact ⟨ih.elim Or.inr And.left, Or.inl SameCycle.rfl⟩
    simpa [swap_apply_of_ne_of_ne hx hy] using ih

/-- Exact orbit count after switching two successors on the same orbit. -/
theorem count_swap (p : Perm E) {x y : E} (hne : x ≠ y) (hxy : p.SameCycle x y) :
    count (p * Equiv.swap x y) = count p + 1 := by
  classical
  let q := p * Equiv.swap x y
  have hq : q * Equiv.swap x y = p := by simp [q,mul_assoc]
  let f : Orbit q → Orbit p := Quotient.map id (fun _ _ h => refine_swap p hxy h)
  let g : Orbit q → Option (Orbit p) := fun z =>
    if z = Quotient.mk _ x then none else some (f z)
  have hg : Function.Injective g := by
    rintro ⟨u⟩ ⟨v⟩ huv
    dsimp only [g] at huv
    split_ifs at huv with hu hv hv <;> try contradiction
    · exact hu.trans hv.symm
    · have hold : (q * Equiv.swap x y).SameCycle u v := by
        rw [hq]; exact Quotient.exact (Option.some.inj huv)
      rcases sameCycle_swap_join q x y hold with huv | ⟨h1,h2⟩
      · exact Quotient.sound huv
      obtain h1|h1 := h1
      · exact (hu (Quotient.sound h1)).elim
      obtain h2|h2 := h2
      · exact (hv (Quotient.sound h2)).elim
      exact Quotient.sound (h1.trans h2.symm)
  have he := Fintype.card_le_of_injective g hg
  have hl := count_lt_swap p hne hxy
  rw [Fintype.card_option] at he
  simp only [← Nat.card_eq_fintype_card] at he
  change count q ≤ count p + 1 at he
  change count p < count q at hl
  change count q = count p + 1
  omega

end TrailSwitch
