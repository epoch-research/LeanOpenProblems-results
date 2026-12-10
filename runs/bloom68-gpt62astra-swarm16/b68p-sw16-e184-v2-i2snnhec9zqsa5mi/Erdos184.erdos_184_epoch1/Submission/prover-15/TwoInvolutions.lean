import FormalConjecturesUtil

/-! Simultaneously alternating signs on two collections of disjoint pairs. -/
namespace Erdos184
open Function Equiv.Perm

private theorem flipCol_free {α : Type*} (f g : Equiv.Perm α)
    (hf : Involutive f) (hg : Involutive g)
    (hff : ∀ x, f x ≠ x) (hgf : ∀ x, g x ≠ x) :
    ∃ c : α → Bool, (∀ x, c (f x) ≠ c x) ∧ (∀ x, c (g x) ≠ c x) := by
  classical
  let p := g * f
  have hfi : f⁻¹ = f := inv_eq_of_mul_eq_one_left (Equiv.ext hf : f * f = 1)
  have hgi : g⁻¹ = g := inv_eq_of_mul_eq_one_left (Equiv.ext hg : g * g = 1)
  have hcj : SemiconjBy f p p⁻¹ := by
    change f * (g * f) = (g * f)⁻¹ * f
    simp [mul_assoc, hfi, hgi]
  have hfx (j : ℤ) (x : α) : f ((p ^ j) x) = (p ^ (-j)) (f x) := by
    simpa only [SemiconjBy, ← Equiv.Perm.mul_apply, inv_zpow, zpow_neg] using
      congrArg (fun h : Equiv.Perm α => h x) (hcj.zpow_right j)
  have hn (x : α) : ¬ p.SameCycle x (f x) := by
    rintro ⟨j, hj⟩
    let k := j / 2
    by_cases he : j % 2 = 0
    · apply hff ((p ^ k) x)
      rw [hfx, ← hj, ← Equiv.Perm.mul_apply, ← zpow_add]
      congr 2
      dsimp [k]
      omega
    · apply hgf ((p ^ (k + 1)) x)
      calc g ((p ^ (k + 1)) x)
          = p (f ((p ^ (k + 1)) x)) := by rw [show ∀ y, p (f y) = g y from fun y => by simp [p, hf _]]
        _ = p ((p ^ (-(k + 1))) ((p ^ j) x)) := by rw [hfx, hj]
        _ = (p ^ (k+1)) x := by
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add, ← Equiv.Perm.mul_apply, ← zpow_add]
          congr 1
          congr 1
          dsimp [k]
          omega
  let Q := Quotient (Equiv.Perm.SameCycle.setoid p)
  let q : α → Q := Quotient.mk _
  let : LinearOrder Q := linearOrderOfSTO WellOrderingRel
  have hnx (x : α) : q x ≠ q (f x) := fun he => hn x (Quotient.exact he)
  let c (x : α) : Bool := decide (q x < q (f x))
  have hfc (x : α) : c (f x) ≠ c x := by
    dsimp only [c]
    rw [hf]
    rcases (hnx x).lt_or_gt with h | h <;> simp [h, not_lt_of_gt h]
  refine ⟨c, hfc, fun x => ?_⟩
  have hgq : q (g x) = q (f x) := by
    apply Quotient.sound
    change p.SameCycle (g x) (f x)
    rw [show g x = p (f x) by simp [p, hf _]]
    exact (SameCycle.refl _ _).apply_left
  have hfgq : q (f (g x)) = q x := by
    apply Quotient.sound
    change p.SameCycle (f (g x)) x
    exact ⟨1, by simp only [zpow_one, p, Equiv.Perm.mul_apply, hf _, hg _]⟩
  convert hfc x using 1
  simp [c, hgq, hfgq, hf _]

private noncomputable def noFixLift {α : Type*} (f : α → α) (hf : Involutive f) :
    Equiv.Perm (α × Bool) := by
  classical
  let F (x : α × Bool) := (f x.1, if f x.1 = x.1 then !x.2 else x.2)
  have hF : Involutive F := by
    rintro ⟨x, b⟩
    by_cases hx : f x = x
    · simp [F, hx]
    · simp [F, hf _, hx, Ne.symm hx]
  exact hF.toPerm F

/-- The union of two matchings can be two-colored, recorded here with each matching
as an involution (its fixed points are the unmatched elements). -/
theorem exists_flip_coloring {α : Type*} (f g : α → α) (hf : Involutive f) (hg : Involutive g) :
    ∃ c : α → Bool, (∀ x, f x ≠ x → c (f x) ≠ c x) ∧ (∀ x, g x ≠ x → c (g x) ≠ c x) := by
  classical
  have h {k : α → α} (hk : Involutive k) : Involutive (noFixLift k hk) := by
    rintro ⟨x, b⟩
    by_cases hx : k x = x
    · simp [noFixLift, Involutive.toPerm, hx]
    · simp [noFixLift, Involutive.toPerm, hk _, hx, Ne.symm hx]
  have h' {k : α → α} (hk : Involutive k) (z : α × Bool) : noFixLift k hk z ≠ z := by
    rcases z with ⟨x, b⟩
    by_cases hx : k x = x <;> cases b <;> simp [noFixLift, Involutive.toPerm, hx]
  obtain ⟨c, hc, hd⟩ := flipCol_free (noFixLift f hf) (noFixLift g hg) (h hf) (h hg) (h' hf) (h' hg)
  refine ⟨fun x => c (x, false), fun x hx => ?_, fun x hx => ?_⟩
  · simpa [noFixLift, Involutive.toPerm, hx] using hc (x, false)
  · simpa [noFixLift, Involutive.toPerm, hx] using hd (x, false)

end Erdos184
