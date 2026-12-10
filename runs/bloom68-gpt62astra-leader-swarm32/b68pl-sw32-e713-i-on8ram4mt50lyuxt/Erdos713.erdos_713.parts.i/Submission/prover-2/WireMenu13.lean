import Submission.WireFill13

/-! # Lifting root-indexed menus and collar size budgets -/
namespace Erdos713.WireFill
open Erdos713.Collar
open SimpleGraph Function
variable {X Y P K I Z : Type*}

/-- Any data indexed by a vertex and its light flag (e.g., a finite menu of rich
anchors) extends immediately from the two vertex classes to all collared roots. -/
def atCtr {Menu : Z → Bool → Sort*} (ix : X → Z) (iy : Y → Z)
    (a : P → X) (b : K → Y) (post : I → Bool → Y)
    (mx : ∀ x, Menu (ix x) false) (my : ∀ y, Menu (iy y) true) :
    ∀ c : Ctr P K I, Menu (rootLabel ix iy a b post c) (centerSide c)
  | .point p => mx (a p)
  | .line l => my (b l)
  | .post e h => my (post e h)

theorem mate_light {c : Ctr P K I} (hm : mate c ≠ c) : centerSide c = true := by
  rcases (mate_ne_iff c).mp hm with ⟨e,h,rfl⟩
  rfl

/-- Prop-valued light flags: a menu needs to be light only at posts, and ordinary
logical labels can use generic menus. `weaken` throws away an optional light guarantee. -/
def atCtrPaired {Menu : Z → Prop → Sort*} (weaken : ∀ {z : Z} {A B : Prop}, (B → A) → Menu z A → Menu z B)
    (ix : X → Z) (iy : Y → Z) (a : P → X) (b : K → Y) (post : I → Bool → Y)
    (mx : ∀ x, Menu (ix x) False) (my : ∀ y, Menu (iy y) True) :
    ∀ c : Ctr P K I, Menu (rootLabel ix iy a b post c) (mate c ≠ c)
  | .point p => weaken (fun h => h rfl) (mx (a p))
  | .line l => weaken (fun _ => True.intro) (my (b l))
  | .post e h => weaken (fun _ => True.intro) (my (post e h))

/-- The three DAG-edge predicates in `Collar.copy_of_frames`, read at the typed
wire labels. `R` has the fixed orientation from the point class into the line class. -/
theorem wire_arcs (Xend : I → P) (Yend : I → K) {R : X → Y → Prop}
    {G : SimpleGraph Z} {ix : X → Z} {iy : Y → Z} (sub : ∀ ⦃x y⦄, R x y → G.Adj (ix x) (iy y))
    {a : P → X} {b : K → Y} {port : I → X} {post : I → Bool → Y}
    (h₁ : ∀ e h, R (a (Xend e)) (post e h)) (h₂ : ∀ e h, R (port e) (post e h))
    (h₃ : ∀ e, R (port e) (b (Yend e))) :
    let vRoot := rootLabel ix iy a b post
    let vPort := ix ∘ port
    (∀ e h, G.Adj (vRoot (.point (Xend e))) (vRoot (.post e h))) ∧
      (∀ e h, G.Adj (vRoot (.post e h)) (vPort e)) ∧
      (∀ e, G.Adj (vPort e) (vRoot (.line (Yend e)))) :=
  ⟨fun e h => sub (h₁ e h),fun e h => (sub (h₂ e h)).symm,fun e => sub (h₃ e)⟩

/-- Explicit labels, avoiding reduction of large `Fintype` enumerators under `decide`. -/
def ctrEquiv : Ctr P K I ≃ (P ⊕ K) ⊕ (I × Bool) where
  toFun
    | .point p => .inl (.inl p)
    | .line l => .inl (.inr l)
    | .post e h => .inr (e,h)
  invFun
    | .inl (.inl p) => .point p
    | .inl (.inr l) => .line l
    | .inr (e,h) => .post e h
  left_inv c := by cases c <;> rfl
  right_inv := by rintro ((p|l)|⟨e,h⟩) <;> rfl

section Cardinal
variable [Fintype P] [Fintype K] [Fintype I]

theorem card_ctr : Fintype.card (Ctr P K I) = Fintype.card P + Fintype.card K + Fintype.card I * 2 := by
  simpa using Fintype.card_congr (@ctrEquiv P K I)

theorem card_core : Fintype.card (Ctr P K I ⊕ I) = Fintype.card P + Fintype.card K + Fintype.card I * 3 := by
  rw [Fintype.card_sum, card_ctr]; ring

/-- The additive margin `C` in the layout width suffices for all damaged pages
and a split of any overlap of the two collared posts. The big constant need NOT
depend on any quantitative losses in the forbidden-book deletion step. -/
theorem width_budget {b C : ℕ}
    (h : 8 + 4*(2*Fintype.card P + 2*Fintype.card K + 5*Fintype.card I) ≤ 3*C) :
    let r := 2*b+C
    width b + ((r+3)/4) + Fintype.card (Ctr P K I ⊕ I) + Fintype.card (Ctr P K I) ≤ r := by
  simp only [width, card_core, card_ctr]
  omega

/-- Numerical margin for the seven point, nine line pattern; no evaluation of
the concrete 24-element incidence subtype is necessary. -/
theorem nf_width_budget (b : ℕ) (hI : Fintype.card I ≤ 63) :
    let r := 2*b+10001
    width b + ((r+3)/4) + Fintype.card (Ctr (Fin 7) (Fin 9) I ⊕ I) +
      Fintype.card (Ctr (Fin 7) (Fin 9) I) ≤ r := by
  apply width_budget
  simp only [Fintype.card_fin]
  omega

theorem nf_width_budget_subtype {A : Fin 7 × Fin 9 → Prop} [DecidablePred A] (b : ℕ) :
    let r := 2*b+10001
    width b + ((r+3)/4) + Fintype.card (Ctr (Fin 7) (Fin 9) (Subtype A) ⊕ Subtype A) +
      Fintype.card (Ctr (Fin 7) (Fin 9) (Subtype A)) ≤ r := by
  apply nf_width_budget
  simpa using Fintype.card_le_of_injective (Subtype.val : Subtype A → Fin 7 × Fin 9) Subtype.val_injective

end Cardinal
end Erdos713.WireFill
