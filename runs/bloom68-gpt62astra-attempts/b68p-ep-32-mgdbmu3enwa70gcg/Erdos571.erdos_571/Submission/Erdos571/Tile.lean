import Submission.Erdos571.Interface

/-! A bipartite rooted pattern with `r` shared vertices, `a` private vertices,
    and `a+c` edges. `power t` is a *single* graph formed from `t` petals. -/

namespace E571Work

abbrev Role (a r : ℕ) := Fin r ⊕ Fin a
abbrev Slots (t a r : ℕ) := Fin r ⊕ Fin t × Fin a

structure Tile (a c r : ℕ) where
  left : Fin (a+c) → Role a r
  right : Fin (a+c) → Role a r
  tag : Role a r → Bool
  tag_left : ∀ e, tag (left e) = false
  tag_right : ∀ e, tag (right e) = true
  injective : Function.Injective (fun e ↦ (left e, right e))
  private_end : ∀ e, ∃ i : Fin a, left e = Sum.inr i ∨ right e = Sum.inr i
  covered : ∀ z, ∃ e, z = left e ∨ z = right e

namespace Tile

variable {a c r t : ℕ}

def slot (i : Fin t) : Role a r → Slots t a r := Sum.elim Sum.inl (fun x ↦ Sum.inr (i,x))

def role : Slots t a r → Role a r := Sum.elim Sum.inl (fun z ↦ Sum.inr z.2)

@[simp] theorem role_slot (i : Fin t) (x : Role a r) : role (slot i x) = x := by cases x <;> rfl

def power (P : Tile a c r) (t : ℕ) : SimpleGraph (Slots t a r) :=
  SimpleGraph.fromRel fun x y ↦ ∃ (i : Fin t) (e : Fin (a+c)), x = slot i (P.left e) ∧ y = slot i (P.right e)

theorem power_adj (P : Tile a c r) (i : Fin t) (e : Fin (a+c)) :
    (P.power t).Adj (slot i (P.left e)) (slot i (P.right e)) := by
  refine ⟨?_, .inl ⟨i,e,rfl,rfl⟩⟩
  intro h
  have h' := congrArg (P.tag ∘ role) h
  simp [P.tag_left, P.tag_right] at h'

theorem power_bipartite (P : Tile a c r) (t : ℕ) : (P.power t).IsBipartite := by
  let f : Slots t a r → Fin 2 := fun v ↦ if P.tag (role v) then 1 else 0
  refine ⟨SimpleGraph.Coloring.mk f (fun {x y} h ↦ ?_)⟩
  rcases h.2 with ⟨i,e,rfl,rfl⟩ | ⟨i,e,rfl,rfl⟩ <;> simp [f,P.tag_left,P.tag_right]

theorem power_no_isolates (P : Tile a c r) (ht : 0 < t) (z : Slots t a r) :
    ∃ v, (P.power t).Adj z v := by
  have aux (i : Fin t) (x : Role a r) : ∃ v, (P.power t).Adj (slot i x) v := by
    obtain ⟨e, rfl|rfl⟩ := P.covered x
    · exact ⟨_, P.power_adj i e⟩
    · exact ⟨_, (P.power_adj i e).symm⟩
  rcases z with x|⟨i,x⟩
  · exact aux ⟨0,ht⟩ (.inl x)
  · exact aux i (.inr x)

theorem power_edge_injective (P : Tile a c r) : Function.Injective (fun z : Fin t × Fin (a+c) ↦
    s(slot z.1 (P.left z.2), slot z.1 (P.right z.2))) := by
  rintro ⟨i,e⟩ ⟨j,d⟩ he
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,_⟩
  · have hl := congrArg (@role a r t) h1
    have hr := congrArg (@role a r t) h2
    simp only [role_slot] at hl hr
    have : e = d := P.injective (Prod.ext hl hr)
    subst d
    obtain ⟨x, hx|hx⟩ := P.private_end e
    · rw [hx] at h1
      have : i = j := by simpa [slot] using h1
      exact Prod.ext this rfl
    · rw [hx] at h2
      have : i = j := by simpa [slot] using h2
      exact Prod.ext this rfl
  · have ht := congrArg (P.tag ∘ role) h1
    simp [P.tag_left, P.tag_right] at ht

end Tile
end E571Work
