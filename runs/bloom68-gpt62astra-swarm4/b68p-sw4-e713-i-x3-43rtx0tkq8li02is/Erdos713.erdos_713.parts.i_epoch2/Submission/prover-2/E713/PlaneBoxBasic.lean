import Submission.E713.PlaneGridCells

/-! Elementary cardinality estimates for ordered rectangles in two finite pencils. -/

open Finset
open scoped Classical
namespace E713.Pencil.PlaneBoxDetail
noncomputable section

variable {X Y : Type*} [Fintype X]

/-- Number of objects satisfying a predicate on a finite type. -/
def count (P : X → Prop) : ℕ := (univ.filter P).card

theorem count_eq_filter (P : X → Prop) [DecidablePred P] : count P = (univ.filter P).card :=
  congrArg Finset.card (filter_congr_decidable univ P _)

theorem count_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : count P ≤ count Q := by
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

theorem count_or (P Q : X → Prop) : count (fun x => P x ∨ Q x) ≤ count P + count Q := by
  apply (card_le_card (t := univ.filter P ∪ univ.filter Q) ?_).trans (card_union_le _ _)
  intro x hx
  simp only [mem_filter] at hx
  exact mem_union.mpr (hx.2.imp
    (fun hp => mem_filter.mpr ⟨mem_univ _, hp⟩) (fun hq => mem_filter.mpr ⟨mem_univ _, hq⟩))

theorem count_or_le {P Q : X → Prop} {a b : ℕ} (hp : count P ≤ a) (hq : count Q ≤ b) :
    count (fun x => P x ∨ Q x) ≤ a + b := (count_or P Q).trans (Nat.add_le_add hp hq)

theorem count_inj {P : X → Prop} {t : Finset Y} (f : X → Y)
    (maps : ∀ x, P x → f x ∈ t)
    (inj : ∀ x x', P x → P x' → f x = f x' → x = x') : count P ≤ t.card := by
  apply card_le_card_of_injOn f (fun x hx => maps x (mem_filter.mp hx).2)
  exact fun x hx x' hx' h => inj x x' (mem_filter.mp hx).2 (mem_filter.mp hx').2 h

/-- Relational encoding: a counted object has at least one code, and any one code
can encode at most one object. This does not require a default element of the code type. -/
theorem count_codes {P : X → Prop} (t : Finset Y) (R : X → Y → Prop)
    (give : ∀ x, P x → ∃ y ∈ t, R x y)
    (uniq : ∀ {x x' y}, R x y → R x' y → x = x') : count P ≤ t.card := by
  let s := univ.filter P
  have ex (x : s) : ∃ y : t, R x.val y.val := by
    obtain ⟨y,hy,hr⟩ := give x.val (mem_filter.mp x.property).2
    exact ⟨⟨y,hy⟩,hr⟩
  choose f hf using ex
  exact card_le_card_of_injective (f := f) fun x x' h =>
    Subtype.ext (uniq (hf x) (by rw [h]; exact hf x'))

theorem count_precomp [Fintype Y] (P : Y → Prop) (f : X → Y) (hf : Function.Injective f) :
    count (fun x => P (f x)) ≤ count P := by
  apply count_inj f (fun x hx => mem_filter.mpr ⟨mem_univ _, hx⟩)
  exact fun _ _ _ _ h => hf h

variable {R C : Type*} [Fintype R] [Fintype C]
abbrev Rect (R C : Type*) := R × R × C × C

/-- If the first row is forced by the second row, there are only three free indices. -/
theorem count_force_row (P : R → R → Prop) (uniq : ∀ {x y t}, P x t → P y t → x = y)
    {D : ℕ} (hr : Fintype.card R ≤ D) (hc : Fintype.card C ≤ D) :
    count (fun z : Rect R C => P z.1 z.2.1) ≤ D^3 := by
  have h : count (fun z : Rect R C => P z.1 z.2.1) ≤ (univ : Finset (R × C × C)).card := by
    apply count_inj Prod.snd (fun _ _ => mem_univ _)
    rintro ⟨r,rest⟩ ⟨s,rest'⟩ h₁ h₂ he
    change rest = rest' at he
    subst rest'
    exact congrArg (·, rest) (uniq h₁ h₂)
  simp only [card_univ, Fintype.card_prod] at h
  exact h.trans (by simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul hr (Nat.mul_le_mul hc hc))

/-- The analogous count when the first column is forced by the second column. -/
theorem count_force_col (P : C → C → Prop) (uniq : ∀ {x y t}, P x t → P y t → x = y)
    {D : ℕ} (hr : Fintype.card R ≤ D) (hc : Fintype.card C ≤ D) :
    count (fun z : Rect R C => P z.2.2.1 z.2.2.2) ≤ D^3 := by
  have h : count (fun z : Rect R C => P z.2.2.1 z.2.2.2) ≤ (univ : Finset (R × R × C)).card := by
    apply count_inj (fun z => (z.1,z.2.1,z.2.2.2)) (fun _ _ => mem_univ _)
    rintro ⟨r,s,c,t⟩ ⟨r',s',c',t'⟩ h₁ h₂ he
    obtain ⟨rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he : r = r' ∧ s = s' ∧ t = t')
    obtain rfl := uniq h₁ h₂
    rfl
  simp only [card_univ, Fintype.card_prod] at h
  exact h.trans (by simpa [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul hr (Nat.mul_le_mul hr hc))

/-- Once the upper-left cell is specified, only one row and one column remain to choose. -/
theorem count_at_cell (P : R × C → Prop) {D : ℕ} (hr : Fintype.card R ≤ D)
    (hc : Fintype.card C ≤ D) :
    count (fun z : Rect R C => P (z.1,z.2.2.1)) ≤ count P * D^2 := by
  let t := univ.filter P
  have h : count (fun z : Rect R C => P (z.1,z.2.2.1)) ≤ (t ×ˢ (univ : Finset (R × C))).card := by
    apply count_inj (fun z => ((z.1,z.2.2.1),(z.2.1,z.2.2.2)))
    · exact fun x hx => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx⟩, mem_univ _⟩
    · rintro ⟨r,s,c,t₁⟩ ⟨r',s',c',t'⟩ _ _ he
      obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq] using he :
        (r = r' ∧ c = c') ∧ s = s' ∧ t₁ = t')
      rfl
  rw [card_product, card_univ, Fintype.card_prod] at h
  exact h.trans (Nat.mul_le_mul_left _ (by simpa only [pow_two] using Nat.mul_le_mul hr hc))

variable {V : Type*} [Fintype V]

theorem card_pencil_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (i l : V) :
    Fintype.card (pencil G i l) ≤ G.degree i := by
  rw [← G.card_neighborSet_eq_degree i]
  apply Fintype.card_le_of_injective (fun x : pencil G i l => (⟨x.val,x.property.1⟩ : G.neighborSet i))
  exact fun _ _ h => Subtype.ext (congrArg (fun y : G.neighborSet i => y.val) h)

end
end E713.Pencil.PlaneBoxDetail
