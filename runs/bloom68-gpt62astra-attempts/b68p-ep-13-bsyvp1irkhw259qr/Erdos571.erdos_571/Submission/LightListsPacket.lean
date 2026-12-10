import Submission.LightListsRecursion

/-! Multiplicities in a single clean anchored packet. -/
namespace T571.LightLists
open Finset SimpleGraph
open scoped Classical

variable {X : Type} [Fintype X] {G : SimpleGraph X} {f : ℕ → ℕ}
variable {m : ℕ} {P : Finset (Seq X (m+3))} {u v : X}

/-- With the two anchors fixed, the central block between the poles determines the path. -/
theorem pole_pair_le (ends : ∀ p ∈ P, p 0 = u ∧ p (Fin.last (m+3)) = v)
    (clean : ∀ p ∈ P, Clean G f (m+1) p) (x y : X) :
    (P.filter (fun p ↦ p 1 = x ∧ p ⟨m+2,by omega⟩ = y)).card ≤ f (m+1) := by
  classical
  let center (p : Seq X (m+3)) := seg p 1 (m+1) (by omega)
  apply le_trans _ (light_fiber_le G f (m+1) x y)
  apply card_le_card_of_injOn center
  · intro p hp
    obtain ⟨hp,hx,hy⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨clean p hp _ (by omega) le_rfl 1 _,
      (seg_at p 0 1 (by simp)).trans hx,
      (seg_at p (Fin.last _) ⟨m+2,by omega⟩ (by simp; omega)).trans hy⟩
  · intro p hp q hq he
    obtain ⟨hu,hv⟩ := ends p (mem_filter.mp hp).1
    obtain ⟨hu',hv'⟩ := ends q (mem_filter.mp hq).1
    funext i
    by_cases h₀ : i.val = 0
    · have hi : i = 0 := Fin.ext h₀
      simpa only [hi] using hu.trans hu'.symm
    by_cases hlast : i.val = m+3
    · have hi : i = Fin.last _ := Fin.ext hlast
      simpa only [hi] using hv.trans hv'.symm
    let t : Fin (m+1+1) := ⟨i.val-1, by omega⟩
    have ht : 1+t.val = i.val := by dsimp [t]; omega
    exact (seg_at p t i ht).symm.trans ((congrFun he t).trans (seg_at q t i ht))

/-- A hit at any internal core position splits off two positive pieces of lengths
at most `m+1`, both ending at fixed vertices (the hit and an anchor). -/
theorem middle_hit_le (mono : Monotone f) (ends : ∀ p ∈ P, p 0 = u ∧ p (Fin.last (m+3)) = v)
    (clean : ∀ p ∈ P, Clean G f (m+1) p) (i : Fin m) (z : X) :
    (P.filter (fun p ↦ p ⟨i.val+2,by omega⟩ = z)).card ≤ f (m+1)^2 := by
  let hit : Fin (m+3+1) := ⟨i.val+2, by omega⟩
  have h₁ : 0 < hit.val ∧ hit.val ≤ m+1 := by dsimp [hit]; omega
  have h₂ : 0 < m+3-hit.val ∧ m+3-hit.val ≤ m+1 := by dsimp [hit]; omega
  apply (hit_le G f P hit u v z ends (fun p hp ↦
    ⟨clean p hp _ h₁.1 h₁.2 0 _, clean p hp _ h₂.1 h₂.2 hit.val _⟩)).trans
  rw [pow_two]
  exact Nat.mul_le_mul (mono h₁.2) (mono h₂.2)

end T571.LightLists
