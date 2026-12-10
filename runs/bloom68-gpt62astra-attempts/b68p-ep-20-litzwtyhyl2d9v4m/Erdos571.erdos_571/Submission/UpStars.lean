import Submission.UpRoute

/-! Placing old vertices in terminal stars and attaching mutually avoiding flexible routes. -/
namespace E571.Up
noncomputable section
open Finset SimpleGraph Function
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {P : Pattern} {k : ℕ}

theorem stars_force (a b : V) (X Y : Finset V) (hX : Fintype.card P.V ≤ X.card) (hY : Fintype.card P.V ≤ Y.card)
    (ha : ∀ x ∈ X, G.Adj a x) (hb : ∀ y ∈ Y, G.Adj b y)
    (h₁ : b ∉ insert a X) (h₂ : ∀ y ∈ Y, y ∉ insert a X)
    (hroute : ∀ x ∈ X, ∀ y ∈ Y, ∀ Z, Z.card ≤ room P k → Route G (k+1) x y Z) : P.qgraph k ⊑ G := by
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le (β := X) (by simpa using hX)
  obtain ⟨g⟩ := Embedding.nonempty_of_card_le (β := Y) (by simpa using hY)
  let br (v : P.V) := if P.side v then (g v).val else (f v).val
  let ap (v : Bool) := if v then b else a
  have hab : b ≠ a := fun h => h₁ (h ▸ mem_insert_self ..)
  have hgf (v w : P.V) : (g v).val ≠ (f w).val := fun eq => h₂ _ (g v).2 (eq ▸ mem_insert_of_mem (f w).2)
  have hbr : Injective br := by
    intro v w eq; dsimp only [br] at eq; split_ifs at eq with h h' h'
    · exact g.injective (Subtype.ext eq)
    · exact (hgf _ _ eq).elim
    · exact (hgf _ _ eq.symm).elim
    · exact f.injective (Subtype.ext eq)
  have hap : Injective ap := by intro x y h; cases x <;> cases y <;> simp_all [ap,ne_comm]
  let u := Sum.elim ap br
  have hu : Injective u := by
    apply inj_elim hap hbr; intro x v eq
    cases x <;> cases hh : P.side v <;> simp only [ap,br,hh,Bool.false_eq_true,if_false,if_true] at eq
    · exact (ha _ (f v).2).ne eq
    · exact h₂ _ (g v).2 (eq ▸ mem_insert_self ..)
    · exact h₁ (eq ▸ mem_insert_of_mem (f v).2)
    · exact (hb _ (g v).2).ne eq
  apply lift_flexible u hu
  · intro v; cases hh : P.side v
    · simpa [u,ap,br,hh] using ha _ (f v).2
    · simpa [u,ap,br,hh] using hb _ (g v).2
  · intro e Z hZ; simpa [u,br,P.src_side,P.dst_side] using hroute _ (f (P.src e)).2 _ (g (P.dst e)).2 Z hZ
end
end E571.Up
