import FormalConjecturesUtil

/-!
# Routing a coarse cut by whole original rows

The cutting theorem counts *occurrences* (selected edges). Classification, however, depends only
on the original red row. A deterministic priority (wall, wholly nonpositive sign cone, short
blue list) sends each such row to a single packet. The mixed packets are consequently disjoint
in their red rosters, not only disjoint in their edge masks. No genericity or lower degree bound
on a red degree is needed.
-/

namespace Erdos1083.NegRoute13
open Finset
noncomputable section
variable {α β W τ κ : Type*}

open Classical in

def cone (test : τ → W → ℝ) (s : Finset τ) (w : W) : Prop :=
  ∀ t, 0 ≤ if t ∈ s then test t w else -test t w

open Classical in
def strictCone (test : τ → W → ℝ) (s : Finset τ) (w : W) : Prop :=
  ∀ t, 0 < if t ∈ s then test t w else -test t w

open Classical in
def positive [Fintype τ] (test : τ → W → ℝ) (r : W) : Finset τ :=
  univ.filter fun t ↦ 0 < test t r

def nonpos (test : τ → W → ℝ) (g : W → ℝ) (r : W) : Prop :=
  ∀ w, (∀ t, 0 ≤ test t w * test t r) → g w ≤ 0


def classified (test : τ → W → ℝ) (g : W → ℝ) (q : α → W)
    (N : α → β → Prop) (Y : Finset β) (short : κ → Finset β) (x : α) : Prop :=
  (∃ t, test t (q x) = 0) ∨ nonpos test g (q x) ∨ ∃ k, ∀ y ∈ Y, N x y → y ∈ short k


inductive slot (τ κ : Type*)
  | wall (t : τ) | neg (s : Finset τ) | mixed (i : κ) | bad
  deriving DecidableEq

open Classical in

def onRows (S : Finset (α × β)) (A : Finset α) : Finset (α × β) := S.filter (·.1 ∈ A)

@[simp] theorem mem_onRows {S : Finset (α × β)} {A : Finset α} {z : α × β} :
    z ∈ onRows S A ↔ z ∈ S ∧ z.1 ∈ A := by classical simp [onRows]



structure Pack [Fintype τ] [Fintype κ] (X : Finset α) (Y : Finset β) (S : Finset (α × β))
    (test : τ → W → ℝ) (g : W → ℝ) (q : α → W) (N : α → β → Prop)
    (short : κ → Finset β) (L S₀ : ℕ) where
  dest : α → slot τ κ
  rows : slot τ κ → Finset α
  row_spec : ∀ {i x}, x ∈ rows i ↔ x ∈ X ∧ dest x = i
  wall_hit : ∀ {t x}, x ∈ rows (.wall t) → test t (q x) = 0
  signs : ∀ {s x}, x ∈ rows (.neg s) → strictCone test s (q x)
  neg_cone : ∀ {s}, (rows (.neg s)).Nonempty → ∀ w, cone test s w → g w ≤ 0
  mixed_all : ∀ {i x}, x ∈ rows (.mixed i) → ∀ y ∈ Y, N x y → y ∈ short i
  loss : L * (onRows S (rows .bad)).card ≤ S.card + S₀

section Operations
variable [Fintype τ] [Fintype κ] {X : Finset α} {Y : Finset β} {S : Finset (α × β)}
variable {test : τ → W → ℝ} {g : W → ℝ} {q : α → W} {N : α → β → Prop}
variable {short : κ → Finset β} {L S₀ : ℕ}
variable (P : Pack X Y S test g q N short L S₀)

namespace Pack



theorem disjoint {i j} (hij : i ≠ j) : Disjoint (P.rows i) (P.rows j) :=
  Finset.disjoint_left.mpr fun _ hi hj ↦ hij ((P.row_spec.mp hi).2.symm.trans (P.row_spec.mp hj).2)
















theorem retain (hE : S ⊆ X ×ˢ Y) : (L-1)*S.card ≤ S₀ + L *
    ((∑ t : τ, (onRows S (P.rows (.wall t))).card) +
     (∑ s : Finset τ, (onRows S (P.rows (.neg s))).card) +
     ∑ i : κ, (onRows S (P.rows (.mixed i))).card) := by
  classical
  let B := (univ : Finset τ).biUnion fun t ↦ onRows S (P.rows (.wall t))
  let C := (univ : Finset (Finset τ)).biUnion fun s ↦ onRows S (P.rows (.neg s))
  let D := (univ : Finset κ).biUnion fun i ↦ onRows S (P.rows (.mixed i))
  let Z := onRows S (P.rows .bad)
  have hs : S ⊆ B ∪ C ∪ D ∪ Z := by
    intro z hz
    have hxr := (mem_product.mp (hE hz)).1
    cases he : P.dest z.1 with
    | wall t => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨t,mem_univ _,mem_onRows.mpr ⟨hz,P.row_spec.mpr ⟨hxr,he⟩⟩⟩)))
    | neg s => exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨s,mem_univ _,mem_onRows.mpr ⟨hz,P.row_spec.mpr ⟨hxr,he⟩⟩⟩)))
    | mixed i => exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_onRows.mpr ⟨hz,P.row_spec.mpr ⟨hxr,he⟩⟩⟩))
    | bad => exact mem_union_right _ (mem_onRows.mpr ⟨hz,P.row_spec.mpr ⟨hxr,he⟩⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 := card_union_le (B ∪ C) D
  have h3 := card_union_le B C
  have b := card_biUnion_le (s := (univ : Finset τ)) (t := fun t ↦ onRows S (P.rows (.wall t)))
  have c := card_biUnion_le (s := (univ : Finset (Finset τ))) (t := fun s ↦ onRows S (P.rows (.neg s)))
  have d := card_biUnion_le (s := (univ : Finset κ)) (t := fun i ↦ onRows S (P.rows (.mixed i)))
  have h4 : S.card ≤ Z.card + ((∑ t : τ, (onRows S (P.rows (.wall t))).card) +
      (∑ s : Finset τ, (onRows S (P.rows (.neg s))).card) +
       ∑ i : κ, (onRows S (P.rows (.mixed i))).card) := by
    change B.card ≤ _ at b; change C.card ≤ _ at c; change D.card ≤ _ at d; omega
  have loss := P.loss
  change L*Z.card ≤ _ at loss
  have HL := Nat.mul_le_mul_left L h4
  rw [Nat.mul_add] at HL
  rw [Nat.sub_mul,one_mul]
  omega

end Pack
end Operations

open Classical in


theorem select [Fintype τ] [Fintype κ] (X : Finset α) (Y : Finset β) (S : Finset (α × β))
    (hE : S ⊆ X ×ˢ Y) (test : τ → W → ℝ) (g : W → ℝ) (q : α → W) (N : α → β → Prop)
    (short : κ → Finset β) (L S₀ : ℕ)
    (loss : L*(S.filter fun z ↦ ¬classified test g q N Y short z.1).card ≤ S.card + S₀) :
    Nonempty (Pack X Y S test g q N short L S₀) := by
  classical
  let hit (x : α) := ∃ t, test t (q x) = 0
  let inside (x : α) := nonpos test g (q x)
  let small (x : α) (i : κ) := ∀ y ∈ Y, N x y → y ∈ short i
  let dest (x : α) : slot τ κ := if h : hit x then .wall h.choose else if inside x then
    .neg (positive test (q x)) else if h : ∃ i, small x i then .mixed h.choose else .bad
  let rows (t : slot τ κ) := X.filter fun x ↦ dest x = t
  have spec {t x} : x ∈ rows t ↔ x ∈ X ∧ dest x = t := mem_filter
  refine ⟨dest,rows,spec,?_,?_,?_,?_,?_⟩
  · intro t x hx
    obtain ⟨hx,hd⟩ := spec.mp hx
    simp only [dest] at hd
    split_ifs at hd with h hn hsm; try contradiction
    exact slot.wall.inj hd ▸ h.choose_spec
  · intro s x hx
    obtain ⟨hx,hd⟩ := spec.mp hx
    simp only [dest] at hd
    split_ifs at hd with h hn hsm; try contradiction
    have hh := slot.neg.inj hd
    subst s
    intro t
    by_cases ht : 0 < test t (q x)
    · simp [positive,ht]
    · have hneg : test t (q x) < 0 := lt_of_le_of_ne (le_of_not_gt ht) (fun hz ↦ h ⟨t,hz⟩)
      simpa [positive,ht] using neg_pos.mpr hneg
  · intro s hs w hw
    obtain ⟨x,hx⟩ := hs
    have hd := (spec.mp hx).2
    simp only [dest] at hd
    split_ifs at hd with h hn hsm; try contradiction
    have eq := slot.neg.inj hd
    subst s
    apply hn
    intro t
    specialize hw t
    by_cases ht : 0 < test t (q x)
    · exact mul_nonneg (by simpa [positive,ht] using hw) ht.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by simpa [positive,ht] using hw) (le_of_not_gt ht)
  · intro i x hx
    obtain ⟨hx,hd⟩ := spec.mp hx
    simp only [dest] at hd
    split_ifs at hd with h hn hsm; try contradiction
    exact slot.mixed.inj hd ▸ hsm.choose_spec
  · convert loss using 1
    congr 1
    apply congrArg Finset.card
    ext z
    simp only [mem_onRows,mem_filter,spec]
    constructor
    · rintro ⟨hz,_,hd⟩
      refine ⟨hz,?_⟩
      simp only [dest] at hd
      split_ifs at hd with h hn hsm; try contradiction
      exact fun hc ↦ hc.elim h (fun h₂ ↦ h₂.elim hn hsm)
    · rintro ⟨hz,hn⟩
      refine ⟨hz,(mem_product.mp (hE hz)).1,?_⟩
      simp only [classified, not_or] at hn
      simp [dest,hit,inside,small,hn]

end
end Erdos1083.NegRoute13
