import Submission.Objects

/-!
# The capped subdivision of a rooted shape

Caps are roots shared by all pages. Only the old *free* vertices receive cap edges;
adding one at an old root would make a root-root edge. Interior vertices belong to
one edge on one page. We first list the edges in path order, then orient by color.
-/

namespace E571
namespace Rooted
namespace Transform

variable (P : Rooted) (k : ℕ)

abbrev V := (P.R ⊕ Bool) ⊕ (P.F ⊕ (P.E × Fin k))
abbrev Edge := (P.E × Fin (k+1)) ⊕ P.F

def core : P.R ⊕ P.F → V P k := Sum.map Sum.inl Sum.inl

def cap (b : Bool) : V P k := .inl (.inr b)

def inside (e : P.E) (j : Fin k) : V P k := .inr (.inr (e, j))

/-- An old false vertex starts a path at position zero; an old true vertex
finishes a path at position `k+1`. This rule also colors isolated old vertices. -/
def coreColor (b : Bool) : Bool := b && (k+1).bodd

private def color : V P k → Bool
  | .inl (.inl r) => coreColor k (P.col (.inl r))
  | .inl (.inr b) => !(coreColor k b)
  | .inr (.inl v) => coreColor k (P.col (.inr v))
  | .inr (.inr (_,j)) => (j.val+1).bodd

private theorem color_core (v : P.R ⊕ P.F) : color P k (core P k v) = coreColor k (P.col v) := by
  cases v <;> rfl

/-- All positions on the path, including its two old endpoints. -/
def step (e : P.E) : Fin (k+2) → V P k :=
  Fin.cases (core P k (P.src e)) (Fin.lastCases (core P k (P.dst e)) (inside P k e))

@[simp] theorem step_zero (e : P.E) : step P k e 0 = core P k (P.src e) := rfl

@[simp] theorem step_last (e : P.E) : step P k e (Fin.last (k+1)) = core P k (P.dst e) := by
  rw [← Fin.succ_last, step, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem step_inside (e : P.E) (j : Fin k) : step P k e j.castSucc.succ = inside P k e j := by
  rw [step, Fin.cases_succ, Fin.lastCases_castSucc]

private theorem color_step (e : P.E) (i : Fin (k+2)) : color P k (step P k e i) = i.val.bodd := by
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) i
  · simp [color_core, coreColor, P.src_col]
  · simp [color_core, coreColor, P.dst_col]
  · rw [step_inside]; rfl

/-- Before orienting by color: a path edge goes forward, a cap edge goes to its core. -/
private def raw : Edge P k → V P k × V P k
  | .inl (e,i) => (step P k e i.castSucc, step P k e i.succ)
  | .inr v => (cap P k (P.col (.inr v)), core P k (.inr v))

private theorem raw_colors (a : Edge P k) :
    color P k (raw P k a).2 = !(color P k (raw P k a).1) := by
  rcases a with ⟨e,i⟩ | v
  · simp only [raw, color_step, Fin.val_castSucc, Fin.val_succ, Nat.bodd_succ]
  · change coreColor k _ = !(!(coreColor k _))
    rw [Bool.not_not]

/-- Height zero distinguishes caps. Along any path the heights run from 1 to `k+2`,
so height recovers path order after orienting the edge by color. -/
private def height : V P k → ℕ
  | .inl (.inl r) => (if P.col (.inl r) then k+1 else 0) + 1
  | .inl (.inr _) => 0
  | .inr (.inl v) => (if P.col (.inr v) then k+1 else 0) + 1
  | .inr (.inr (_,j)) => (j.val+1)+1

private theorem height_cap (b : Bool) : height P k (cap P k b) = 0 := rfl

private theorem height_core (v : P.R ⊕ P.F) :
    height P k (core P k v) = (if P.col v then k+1 else 0) + 1 := by cases v <;> rfl

private theorem height_step (e : P.E) (i : Fin (k+2)) : height P k (step P k e i) = i.val+1 := by
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) i
  · simp [height_core, P.src_col]
  · simp [height_core, P.dst_col]
  · rw [step_inside]; rfl

private theorem raw_increasing (a : Edge P k) : height P k (raw P k a).1 < height P k (raw P k a).2 := by
  rcases a with ⟨e,i⟩ | v
  · simp [raw, height_step]
  · simp [raw, height_cap, height_core]

private theorem core_injective : Function.Injective (core P k) :=
  Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩

private theorem inside_edge {e d : P.E} {j l : Fin k} (h : inside P k e j = inside P k d l) : e = d :=
  congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))

/-- A left path endpoint identifies the old source (or the entire old edge), and
likewise a right endpoint identifies the old destination. Works for `k = 0` too. -/
private theorem path_ext {e d : P.E} (i : Fin (k+1))
    (hl : step P k e i.castSucc = step P k d i.castSucc)
    (hr : step P k e i.succ = step P k d i.succ) : e = d := by
  apply P.simple
  apply Prod.ext
  · revert hl
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fun h => core_injective P k h
    · rw [Fin.castSucc_succ, step_inside, step_inside]
      exact fun h => congrArg P.src (inside_edge P k h)
  · revert hr
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.succ_last, step_last, step_last]
      exact fun h => core_injective P k h
    · rw [step_inside, step_inside]
      exact fun h => congrArg P.dst (inside_edge P k h)

private theorem raw_injective : Function.Injective (raw P k) := by
  rintro (⟨e,i⟩ | v) (⟨d,j⟩ | w) h
  · have ⟨hl,hr⟩ := Prod.mk.inj h
    have hij : i = j := Fin.ext (by simpa only [height_step, Fin.val_castSucc,
      Nat.add_right_cancel_iff] using congrArg (height P k) hl)
    subst j
    rw [path_ext P k i hl hr]
  · have hh := congrArg (fun t => height P k t.1) h
    simp [raw, height_step, height_cap] at hh
  · have hh := congrArg (fun t => height P k t.1) h
    simp [raw, height_step, height_cap] at hh
  · exact congrArg Sum.inr (Sum.inr.inj (core_injective P k (congrArg Prod.snd h)))

private abbrev FreeEnd (x : V P k) := ∃ v, x = .inr v

private theorem raw_private (a : Edge P k) : FreeEnd P k (raw P k a).1 ∨ FreeEnd P k (raw P k a).2 := by
  rcases a with ⟨e,i⟩ | v
  · obtain ⟨v,hv⟩ | ⟨v,hv⟩ := P.private_end e
    · left
      change FreeEnd P k (step P k e i.castSucc)
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨.inl v, by change core P k (P.src e) = _; rw [hv]; rfl⟩
      · rw [Fin.castSucc_succ, step_inside]; exact ⟨_, rfl⟩
    · right
      change FreeEnd P k (step P k e i.succ)
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.succ_last, step_last, hv]; exact ⟨_, rfl⟩
      · rw [step_inside]; exact ⟨_, rfl⟩
  · exact Or.inr ⟨.inl v, rfl⟩

private def ends (a : Edge P k) : V P k × V P k :=
  if color P k (raw P k a).1 then (raw P k a).swap else raw P k a

private theorem ends_colors (a : Edge P k) :
    color P k (ends P k a).1 = false ∧ color P k (ends P k a).2 = true := by
  cases h : color P k (raw P k a).1 <;> simp [ends, h, raw_colors]

private theorem ends_injective : Function.Injective (ends P k) := by
  let restore (t : V P k × V P k) := if height P k t.1 < height P k t.2 then t else t.swap
  have leftInv (a : Edge P k) : restore (ends P k a) = raw P k a := by
    have h := raw_increasing P k a
    cases hc : color P k (raw P k a).1 <;> simp [restore, ends, hc, h, not_lt_of_gt h]
  intro a b h
  exact raw_injective P k (by simpa only [leftInv] using congrArg restore h)

private theorem ends_private (a : Edge P k) : FreeEnd P k (ends P k a).1 ∨ FreeEnd P k (ends P k a).2 := by
  have h := raw_private P k a
  cases hc : color P k (raw P k a).1
  · simpa only [ends, hc, Bool.false_eq_true, ↓reduceIte] using h
  · simpa only [ends, hc, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] using h.symm

end Transform

open Transform

/-- Subdivide every old edge with `k` private vertices, and join each old free
vertex to the shared cap named by its old color. -/
def transform (P : Rooted) (k : ℕ) : Rooted where
  R := P.R ⊕ Bool
  F := P.F ⊕ (P.E × Fin k)
  E := Edge P k
  col := color P k
  src a := (ends P k a).1
  dst a := (ends P k a).2
  src_col a := (ends_colors P k a).1
  dst_col a := (ends_colors P k a).2
  simple := ends_injective P k
  private_end := ends_private P k

variable (P : Rooted) (k : ℕ)

@[simp] theorem transform_card_R : Fintype.card (P.transform k).R = Fintype.card P.R + 2 := by
  change Fintype.card (P.R ⊕ Bool) = _
  simp

@[simp] theorem transform_card_F :
    Fintype.card (P.transform k).F = Fintype.card P.F + Fintype.card P.E * k := by
  change Fintype.card (P.F ⊕ (P.E × Fin k)) = _
  simp

@[simp] theorem transform_card_E :
    Fintype.card (P.transform k).E = Fintype.card P.E * (k+1) + Fintype.card P.F := by
  change Fintype.card ((P.E × Fin (k+1)) ⊕ P.F) = _
  simp

@[simp] theorem transform_col_core (v : P.R ⊕ P.F) :
    (P.transform k).col (core P k v) = if k % 2 = 0 then P.col v else false := by
  change color P k (core P k v) = _
  rw [color_core, coreColor, Nat.mod_two_of_bodd, Nat.bodd_succ]
  cases k.bodd <;> simp

@[simp] theorem transform_col_cap (b : Bool) :
    (P.transform k).col (cap P k b) = !(coreColor k b) := rfl

@[simp] theorem transform_col_step (e : P.E) (i : Fin (k+2)) :
    (P.transform k).col (step P k e i) = i.val.bodd := color_step P k e i

end Rooted

namespace Shape

variable (H : Shape) (k : ℕ)

/-- The coloring of a layout before the possible swap of the host colors. -/
def capColor : H.CapV k → Bool
  | .inl b => !(Rooted.Transform.coreColor k b)
  | .inr (.inl v) => Rooted.Transform.coreColor k (H.col v)
  | .inr (.inr (_,j)) => (j.val+1).bodd

@[simp] theorem stepV_zero (e : H.E) : H.stepV k e 0 = .inr (.inl (H.src e)) := rfl

@[simp] theorem stepV_last (e : H.E) : H.stepV k e (Fin.last (k+1)) = .inr (.inl (H.dst e)) := by
  rw [← Fin.succ_last, stepV, Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem stepV_inside (e : H.E) (j : Fin k) : H.stepV k e j.castSucc.succ = .inr (.inr (e,j)) := by
  rw [stepV, Fin.cases_succ, Fin.lastCases_castSucc]

end Shape

/-- One edge-path synchronizes the two cap colors. Since the layout has cap
adjacency even at isolated cores, the *same* flip works at every vertex. -/
theorem Layout.exists_flip {H : Shape} {k : ℕ} {W : Type} {G : SimpleGraph W}
    (l : Layout H k G) (hE : Nonempty H.E) (c : W → Bool)
    (proper : ∀ ⦃a b⦄, G.Adj a b → c a ≠ c b) :
    ∃ flip : Bool, ∀ x, c (l.f x) = xor flip (H.capColor k x) := by
  let flip := !(c (l.f (.inl false)))
  have core_rule (v : H.V) : c (l.f (.inr (.inl v))) = !(c (l.f (.inl (H.col v)))) :=
    Bool.eq_not_of_ne (proper (l.cap_adj v)).symm
  have path_rule (e : H.E) : ∀ t : Fin (k+2), c (l.f (H.stepV k e t)) = xor flip t.val.bodd := by
    refine Fin.induction ?_ (fun j ih => ?_)
    · simp only [Shape.stepV_zero, core_rule, H.src_col, Fin.val_zero, Nat.bodd_zero, Bool.xor_false, flip]
    · rw [Bool.eq_not_of_ne (proper (l.path_adj e j)).symm, ih, Fin.val_castSucc, Fin.val_succ,
        Nat.bodd_succ, Bool.xor_not]
  have class_rule (b : Bool) : (!(c (l.f (.inl b)))) = xor flip (Rooted.Transform.coreColor k b) := by
    cases b
    · simp only [Rooted.Transform.coreColor, Bool.false_and, Bool.xor_false, flip]
    · obtain ⟨e⟩ := hE
      simpa only [Shape.stepV_last, core_rule, H.dst_col, Fin.val_last,
        Rooted.Transform.coreColor, Bool.true_and] using path_rule e (Fin.last (k+1))
  refine ⟨flip, ?_⟩
  rintro (b | (v | ⟨e,j⟩))
  · change c (l.f (.inl b)) = xor flip (!(Rooted.Transform.coreColor k b))
    rw [Bool.xor_not, ← class_rule, Bool.not_not]
  · exact (core_rule v).trans (class_rule (H.col v))
  · simpa only [Shape.stepV_inside, Shape.capColor, Fin.val_succ, Fin.val_castSucc] using path_rule e j.castSucc.succ

namespace Rooted

open Transform

variable (P : Rooted) (k : ℕ)

/-- Reorder the powered vertex type into the layout vertex type: the caps and old
roots are shared, and the layout's private edge index contains its page number. -/
def transformPowerEquiv (p : ℕ) : ((P.transform k).power p).V ≃ (P.power p).CapV k where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr b) => .inl b
    | .inr (i, .inl v) => .inr (.inl (.inr (i,v)))
    | .inr (i, .inr (e,j)) => .inr (.inr ((i,e),j))
  invFun
    | .inl b => .inl (.inr b)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr (i,v))) => .inr (i, .inl v)
    | .inr (.inr ((i,e),j)) => .inr (i, .inr (e,j))
  left_inv := by rintro ((r | b) | ⟨i, v | ⟨e,j⟩⟩) <;> rfl
  right_inv := by rintro (b | ((r | ⟨i,v⟩) | ⟨⟨i,e⟩,j⟩)) <;> rfl

private theorem equiv_core {p : ℕ} (i : Fin p) (v : P.R ⊕ P.F) :
    P.transformPowerEquiv k p ((P.transform k).place i (core P k v)) = .inr (.inl (P.place i v)) := by
  cases v <;> rfl

private theorem equiv_cap {p : ℕ} (i : Fin p) (b : Bool) :
    P.transformPowerEquiv k p ((P.transform k).place i (cap P k b)) = .inl b := rfl

private theorem equiv_step {p : ℕ} (i : Fin p) (e : P.E) (t : Fin (k+2)) :
    P.transformPowerEquiv k p ((P.transform k).place i (step P k e t)) = (P.power p).stepV k (i,e) t := by
  refine Fin.cases ?_ (fun b => Fin.lastCases ?_ (fun j => ?_) b) t
  · rw [step_zero, Shape.stepV_zero (P.power p) k (i,e), equiv_core]; rfl
  · rw [Fin.succ_last, step_last, Shape.stepV_last (P.power p) k (i,e), equiv_core]; rfl
  · rw [step_inside, Shape.stepV_inside (P.power p) k (i,e) j]; rfl

@[simp] theorem transformPowerEquiv_col (p : ℕ) (v : ((P.transform k).power p).V) :
    (P.power p).capColor k (P.transformPowerEquiv k p v) = ((P.transform k).power p).col v := by
  rcases v with ((r | b) | ⟨i, v | ⟨e,j⟩⟩) <;> rfl

variable {p : ℕ} {W : Type} {G : SimpleGraph W}

/-- The actual vertex embedding, independent of a choice of host coloring. -/
def transformEmbedding (l : Layout (P.power p) k G) : ((P.transform k).power p).V ↪ W :=
  (P.transformPowerEquiv k p).toEmbedding.trans l.f

theorem transformEmbedding_adj (l : Layout (P.power p) k G) (a : ((P.transform k).power p).E) :
    G.Adj (P.transformEmbedding k l (((P.transform k).power p).src a))
      (P.transformEmbedding k l (((P.transform k).power p).dst a)) := by
  rcases a with ⟨i,a⟩
  let f (x : V P k) := l.f (P.transformPowerEquiv k p ((P.transform k).place i x))
  change G.Adj (f (ends P k a).1) (f (ends P k a).2)
  have hadj : G.Adj (f (raw P k a).1) (f (raw P k a).2) := by
    rcases a with ⟨e,j⟩ | v
    · simp only [f, raw, equiv_step]
      exact l.path_adj (i,e) j
    · simp only [f, raw, equiv_cap, equiv_core]
      exact l.cap_adj (P.place i (.inr v))
  cases hc : color P k (raw P k a).1
  · simpa only [ends, hc, Bool.false_eq_true, ↓reduceIte] using hadj
  · simpa only [ends, hc, ↓reduceIte, Prod.fst_swap, Prod.snd_swap] using hadj.symm

/-- A layout upper bound forces an embedding of the transformed power, with the
coloring respected up to a single swap. The density constant does not change. -/
theorem transform_power_upper (hp : 1 ≤ p) (hE : Nonempty P.E) {y : ℝ}
    (h : (P.power p).LayoutUpper k y) : ((P.transform k).power p).Upper y := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC, ?_⟩
  intro W _ G _ c proper hdense
  obtain ⟨l⟩ := h W G hdense
  have hPE : Nonempty (P.power p).E := hE.elim fun e => ⟨(⟨0,hp⟩,e)⟩
  obtain ⟨flip,hflip⟩ := l.exists_flip hPE c proper
  refine ⟨P.transformEmbedding k l, P.transformEmbedding_adj k l, flip, ?_⟩
  intro v
  change c (l.f (P.transformPowerEquiv k p v)) = _
  simpa only [transformPowerEquiv_col] using hflip (P.transformPowerEquiv k p v)

end Rooted
end E571
