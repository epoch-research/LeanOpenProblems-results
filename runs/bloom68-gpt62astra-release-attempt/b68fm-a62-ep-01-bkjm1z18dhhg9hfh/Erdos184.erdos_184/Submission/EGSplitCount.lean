import Submission.EGInterfaces

/-! Descent accounting on subsets of directed edges. -/

namespace EG.Split

open Finset

variable {E : Edges}

/-- The weak two-step descent charged to an arrival. -/
def charge (o : Orient E) (f : Equiv.Perm E) (e : E) : ℕ :=
  if o.dst (f e) ≤ o.src e then 1 else 0

def tally (o : Orient E) (f : Equiv.Perm E) (s : Finset E) : ℕ :=
  ∑ e ∈ s, charge o f e

theorem tally_card (o : Orient E) (f : Equiv.Perm E) (s : Finset E) :
    tally o f s = (s.filter fun e => o.dst (f e) ≤ o.src e).card := by
  simp [tally, charge]

/-- Exchanging two exits cannot turn two rises into two descents. -/
private theorem cross_bound (a b c d : ℕ) :
    (if d ≤ a then 1 else 0) + (if b ≤ c then 1 else 0) ≤
      (if b ≤ a then 1 else 0) + (if d ≤ c then 1 else 0) + 1 := by
  split_ifs <;> omega

theorem tally_swap (o : Orient E) (f : Equiv.Perm E) (s : Finset E) {a b : E}
    (ha : a ∈ s) (hb : b ∈ s) :
    tally o (f * Equiv.swap a b) s ≤ tally o f s + 1 := by
  classical
  by_cases hab : a = b
  · subst b
    have hh : f * Equiv.swap a a = f := by ext x; simp
    rw [hh]; omega
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨Ne.symm hab, hb⟩
  let r := (s.erase a).erase b
  have splitSum (w : E → ℕ) : ∑ x ∈ s, w x = w a + w b + ∑ x ∈ r, w x := by
    rw [← add_sum_erase s w ha, ← add_sum_erase (s.erase a) w hb']
    simp only [r, Nat.add_assoc]
  have hrest : ∑ x ∈ r, charge o (f * Equiv.swap a b) x = ∑ x ∈ r, charge o f x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxb, hx'⟩ := mem_erase.mp hx
    rw [charge, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hx').1 hxb]
    rfl
  unfold tally
  rw [splitSum, splitSum (charge o f), hrest]
  simp only [charge, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have := cross_bound (o.src a) (o.dst (f a)) (o.src b) (o.dst (f b))
  omega

/-- Maximizing the source on each color class gives two different weak descents.
This works for any nonempty successor-closed set, not just a simple cycle. -/
theorem two_descents (A : Set ℕ) (ac : Across A E) (o : Orient E) (f : Equiv.Perm E)
    (hf : ∀ e, o.src (f e) = o.dst e) (s : Finset E) (hs : s.Nonempty)
    (hnext : ∀ e ∈ s, f e ∈ s) : 2 ≤ tally o f s := by
  classical
  have flip (e : E) : o.src e ∈ A ↔ o.src (f e) ∉ A := by
    rw [hf]; exact ac _ _ (o.edge_eq e ▸ e.property)
  have two (e : E) : o.src (f (f e)) ∈ A ↔ o.src e ∈ A := by
    have := flip e
    have := flip (f e)
    tauto
  have witness (e : E) (he : e ∈ s) :
      ∃ x ∈ s, (o.src x ∈ A ↔ o.src e ∈ A) ∧ o.dst (f x) ≤ o.src x := by
    let t := s.filter (fun x => o.src x ∈ A ↔ o.src e ∈ A)
    have het : e ∈ t := mem_filter.mpr ⟨he, Iff.rfl⟩
    obtain ⟨x, hx, hmax⟩ := exists_max_image t o.src ⟨e, het⟩
    obtain ⟨hxs, hxc⟩ := mem_filter.mp hx
    refine ⟨x, hxs, hxc, ?_⟩
    rw [← hf (f x)]
    exact hmax _ (mem_filter.mpr ⟨hnext _ (hnext _ hxs), (two x).trans hxc⟩)
  obtain ⟨e, he⟩ := hs
  obtain ⟨x, hx, hxc, hxd⟩ := witness e he
  obtain ⟨y, hy, hyc, hyd⟩ := witness (f e) (hnext _ he)
  rw [tally_card]
  refine one_lt_card.mpr ⟨x, mem_filter.mpr ⟨hx, hxd⟩, y, mem_filter.mpr ⟨hy, hyd⟩, ?_⟩
  rintro rfl
  have := flip e
  tauto

end EG.Split
