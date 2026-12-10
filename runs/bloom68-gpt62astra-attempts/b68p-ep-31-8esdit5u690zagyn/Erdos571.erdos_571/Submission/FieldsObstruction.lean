import Submission.FieldsPrivate
import Submission.FieldsIncidence

/-! For generic polynomial coefficients an uncountable family of disjoint copies is impossible. -/
namespace Erdos571.Work.Fields

variable {k K J : Type*} [Field k] [Field K] [Algebra k K] [Countable k] [Uncountable J]
variable {e d a m : ℕ} {P : Pattern} {σ : Fin d ⊕ Fin a ≃ Fin e} {c : Label e d a m → K}

/-- The dimension deficit: `e*r+1` independent private coordinates cost one more than all the
root coordinates can supply after accounting for every edge constraint. -/
theorem no_generic_blocks (hE : Fintype.card P.E = e) (hA : Fintype.card P.A = a)
    (ha : 0 < a) (hm : (e*Fintype.card P.R+1)*e ≤ m) (hc : AlgebraicIndependent k c) :
    IsEmpty (Blocks P J σ c) := by
  classical
  constructor
  intro b
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (hA ▸ ha : 0 < Fintype.card P.A)
  let v : J ↪ Vert e K := ⟨fun j => b.vert (.inr (j,u)), by
    intro i j h; simpa using b.vert.injective h⟩
  let T := e * Fintype.card P.R + 1
  obtain ⟨f,i,hi⟩ := select_private hc v T
  let z (l : Fin T) := (v (f l)).2 (i l)
  have H := (b.restrict f).incidence_cost z (fun l => ⟨.inr (l,u), i l, rfl⟩)
    (by simpa only [hE] using hm) hi
  rw [hE,hA, show (Fintype.card P.R + T*a)*e = e*Fintype.card P.R + a*(T*e) by ring] at H
  dsimp only [T] at H
  omega

end Erdos571.Work.Fields
