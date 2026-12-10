import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Inversions in one strip

A dual line is encoded by its two height ranks on the sides of the strip.
The rank pairs are distinct. Group them into diagonal bands of width `w`.
Two rank pairs in the same band either invert or are within `w` of each
other in **both** coordinates. Cauchy–Schwarz counts pairs in the bands;
the close non-inversions cost at most `(2*w)^2` per line.
-/

noncomputable section
open Finset Function
open scoped Classical
namespace E101.Incid

/-- Strict reversals between two orders with ties. Count ordered pairs;
coincidences at either endpoint are not reversals. -/
def inversions {α β : Type*} [Fintype α] [LT β] (l r : α → β) : Finset (α × α) :=
  univ.filter fun z => (l z.1 < l z.2 ∧ r z.2 < r z.1) ∨ (l z.2 < l z.1 ∧ r z.1 < r z.2)

@[simp] theorem mem_inversions {α β : Type*} [Fintype α] [LT β] {l r : α → β} {z : α × α} :
    z ∈ inversions l r ↔ (l z.1 < l z.2 ∧ r z.2 < r z.1) ∨ (l z.2 < l z.1 ∧ r z.1 < r z.2) := by
  simp [inversions]

private theorem collisions {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    (Fintype.card α)^2 ≤ Fintype.card β * (univ.filter (fun z : α × α => f z.1 = f z.2)).card := by
  let F (b : β) := univ.filter (fun x : α => f x = b)
  let E := univ.filter (fun z : α × α => f z.1 = f z.2)
  have mass : ∑ b, (F b).card = Fintype.card α := by
    simpa only [card_univ] using
      (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (fun _ _ => mem_univ _)).symm
  have fiber (b : β) : E.filter (fun z => f z.1 = b) = F b ×ˢ F b := by
    ext ⟨x,y⟩; simp [E,F]; grind
  have energy : E.card = ∑ b, (F b).card^2 := by
    rw [card_eq_sum_card_fiberwise (s := E) (t := univ) (f := fun z => f z.1) (fun _ _ => mem_univ _)]
    simp_rw [fiber, card_product, sq]
  simpa only [mass, ← energy, card_univ, Nat.cast_id] using
    (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun b => (F b).card))

private def Near (w x y : ℕ) := x < y + w ∧ y < x + w

private theorem near_bound {α : Type*} [Fintype α] (l r : α → ℕ)
    (inj : Injective fun p => (l p, r p)) (w : ℕ) :
    (univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))).card ≤
      Fintype.card α * (2*w)^2 := by
  let N := univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))
  let code (z : α × α) := (z.1, l z.2 + w - l z.1, r z.2 + w - r z.1)
  have mem {p q : α} (h : (p,q) ∈ N) :
      (l p < l q+w ∧ l q < l p+w) ∧ (r p < r q+w ∧ r q < r p+w) := (mem_filter.mp h).2
  have bound : N.card ≤ ((univ : Finset α) ×ˢ (range (2*w) ×ˢ range (2*w))).card := by
    apply card_le_card_of_injOn code
    · rintro ⟨p,q⟩ h
      obtain ⟨⟨_,hq⟩,⟨_,hq'⟩⟩ := mem h
      exact mk_mem_product (mem_univ _) (mk_mem_product (mem_range.mpr (by dsimp [code]; omega))
        (mem_range.mpr (by dsimp [code]; omega)))
    · rintro ⟨p,q⟩ h ⟨a,b⟩ h' eq
      change (p, l q + w - l p, r q + w - r p) = (a, l b + w - l a, r b + w - r a) at eq
      obtain ⟨rfl,el,er⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      obtain ⟨⟨hl,_⟩,⟨hr,_⟩⟩ := mem h
      obtain ⟨⟨hl',_⟩,⟨hr',_⟩⟩ := mem h'
      have eql : l q = l b := by omega
      have eqr : r q = r b := by omega
      have e : q = b := inj (show (l q, r q) = (l b, r b) by rw [eql,eqr])
      rw [e]
  simpa only [card_product,card_univ,card_range,sq] using bound

private theorem near_of_band {a b w : ℕ} (hw : 0 < w) (e : a / w = b / w) : Near w a b := by
  have ha := Nat.mod_add_div a w
  have hb := Nat.mod_add_div b w
  rw [e] at ha
  have := Nat.mod_lt a hw
  have := Nat.mod_lt b hw
  constructor <;> omega

/-- A crossing estimate for a simple two-layer drawing in rank coordinates.
`B` bands of width `w` suffice to contain all sums of the two ranks. -/
theorem strip_bound {α : Type*} [Fintype α] (l r : α → ℕ)
    (inj : Injective fun p => (l p, r p)) {B w : ℕ} (hw : 0 < w)
    (fits : ∀ p, l p + r p < B * w) :
    (Fintype.card α)^2 ≤ B * ((inversions l r).card + Fintype.card α * (2*w)^2) := by
  let band (p : α) : Fin B := ⟨(l p+r p)/w, (Nat.div_lt_iff_lt_mul hw).2 (fits p)⟩
  let N := univ.filter (fun z : α × α => Near w (l z.1) (l z.2) ∧ Near w (r z.1) (r z.2))
  have sub : univ.filter (fun z : α × α => band z.1 = band z.2) ⊆ inversions l r ∪ N := by
    rintro ⟨a,b⟩ h
    by_cases hc : (a,b) ∈ inversions l r
    · exact mem_union_left _ hc
    · apply mem_union_right; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
      have e := near_of_band hw (congrArg Fin.val (mem_filter.mp h).2)
      change l a + r a < l b + r b + w ∧ l b + r b < l a + r a + w at e
      simp only [mem_inversions] at hc
      change (l a < l b+w ∧ l b < l a+w) ∧ (r a < r b+w ∧ r b < r a+w)
      omega
  have hc := (card_le_card sub).trans (card_union_le ..)
  have base := collisions band
  rw [Fintype.card_fin] at base
  apply base.trans; apply Nat.mul_le_mul_left
  convert! hc.trans (Nat.add_le_add_left (near_bound l r inj w) _) using 1
  apply congrArg card; ext; simp

end E101.Incid
