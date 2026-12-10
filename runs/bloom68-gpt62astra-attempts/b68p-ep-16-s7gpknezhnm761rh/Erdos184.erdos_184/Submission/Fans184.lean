import Submission.FansChoice184
import Submission.Ribbon184

/-! # Balanced fans and reserving arms for the ribbon endpoints

`fans_exists` supplies `Fans` at a uniform scale. Given any `D : Ready F`,
`D.assignEndpoints` supplies an `EndpointAssignment D`. Endpoint occurrences
are indexed by `(ribbon index, end)`, with `false` for start and `true` for stop;
this Boolean is independent of the ribbon's return side.
-/
namespace EG184
open Finset
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

/-- Count occurrences in a mapped list, without identifying repeated entries. -/
private theorem card_occurrences {α : Type*} (l : List α) (f : α → V) (x : V) :
    (univ.filter (fun i : Fin l.length => f (l.get i) = x)).card = (l.map f).count x := by
  classical
  rw [card_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    change (∑ i : Fin (l.length+1), if f ((a::l).get i) = x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    change (if f a = x then 1 else 0) + (∑ i : Fin l.length, if f (l.get i) = x then 1 else 0) = _
    rw [ih, List.map_cons, List.count_cons]
    simp only [beq_iff_eq, add_comm]

private theorem card_both_ends {I : Type*} [Fintype I] (p : I × Bool → Prop) :
    (univ.filter p).card = (univ.filter (fun i => p (i,false))).card +
      (univ.filter (fun i => p (i,true))).card := by
  simp only [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool, add_comm]

namespace Ready
variable (D : Ready F)

/-- Index each occurrence, even when two ribbons have identical endpoints. -/
abbrev EndIndex := Fin D.rs.length × Bool

/-- The active vertex asking for an arm at occurrence `o`. -/
def endVertex (o : D.EndIndex) : V :=
  if o.2 then (D.rs.get o.1).stop else (D.rs.get o.1).start

@[simp] theorem endVertex_false (i : Fin D.rs.length) : D.endVertex (i,false) = (D.rs.get i).start := rfl
@[simp] theorem endVertex_true (i : Fin D.rs.length) : D.endVertex (i,true) = (D.rs.get i).stop := rfl

theorem endVertex_active (o : D.EndIndex) : D.endVertex o ∈ active J B.Z P.col := by
  obtain ⟨i,b⟩ := o
  have good := D.good _ (D.rs.get_mem i)
  cases b with
  | false => exact good.activeAnc _ List.mem_cons_self
  | true => exact good.activeAnc _ List.getLastD_mem_cons

theorem endVertex_load (x : V) : (univ.filter (fun o : D.EndIndex => D.endVertex o = x)).card ≤ cap184 := by
  apply le_trans _ (D.ends x)
  rw [card_both_ends, List.count_append]
  exact (congrArg₂ (· + ·) (card_occurrences D.rs Ribbon.start x) (card_occurrences D.rs Ribbon.stop x)).le

end Ready

/-- A tip at each ribbon end, in the prescribed fan. Injectivity is on actual
undirected edges; `load` counts *all occurrences* having a given tip. -/
structure EndpointAssignment (D : Ready F) where
  tip : D.EndIndex → V
  mem : ∀ o, tip o ∈ F.fan (D.endVertex o) (D.rs.get o.1).side
  arms_injective : Function.Injective (fun o : D.EndIndex => s(D.endVertex o, tip o))
  load : ∀ y, (univ.filter (fun o => tip o = y)).card ≤ t^50

namespace EndpointAssignment
variable {D : Ready F} (T : EndpointAssignment D)

/-- The selected tip at the start of ribbon `i`. -/
def tip₁ (i : Fin D.rs.length) : V := T.tip (i,false)
/-- The selected tip at the stop of ribbon `i`. -/
def tip₂ (i : Fin D.rs.length) : V := T.tip (i,true)

theorem tip₁_mem (i : Fin D.rs.length) : T.tip₁ i ∈ F.fan (D.rs.get i).start (D.rs.get i).side :=
  T.mem (i,false)
theorem tip₂_mem (i : Fin D.rs.length) : T.tip₂ i ∈ F.fan (D.rs.get i).stop (D.rs.get i).side :=
  T.mem (i,true)

/-- The reserved physical edge at this endpoint occurrence. -/
def arm (o : D.EndIndex) : Sym2 V := s(D.endVertex o, T.tip o)

@[simp] theorem arm_false (i : Fin D.rs.length) : T.arm (i,false) = s((D.rs.get i).start, T.tip₁ i) := rfl
@[simp] theorem arm_true (i : Fin D.rs.length) : T.arm (i,true) = s((D.rs.get i).stop, T.tip₂ i) := rfl

theorem arms_pairwise : Pairwise (fun i j => T.arm i ≠ T.arm j) := T.arms_injective.pairwise_ne

theorem arm_mem_reserve (o : D.EndIndex) : T.arm o ∈ reserve F :=
  F.arm_mem_reserve (D.endVertex_active o) (T.mem o)

/-- Load written using the two tip functions separately. -/
theorem tip_load (y : V) : (univ.filter (fun i => T.tip₁ i = y)).card +
    (univ.filter (fun i => T.tip₂ i = y)).card ≤ t^50 := by
  have h := T.load y
  rw [card_both_ends] at h
  exact h

end EndpointAssignment

/-- Within each fiber of `key`, assign distinct elements of the designated
stock. Empty fibers need no nonemptiness assumption on their stock. -/
private theorem select_in_fibers {I K W : Type*} [Fintype I] [DecidableEq K] (key : I → K) (stock : K → Finset W)
    (capacity : ∀ i, (univ.filter (fun j => key j = key i)).card ≤ (stock (key i)).card) :
    ∃ tip : I → W, (∀ i, tip i ∈ stock (key i)) ∧
      ∀ i j, key i = key j → tip i = tip j → i = j := by
  classical
  let fiber (k : K) := univ.filter (fun i => key i = k)
  have bound (k : K) : (fiber k).card ≤ (stock k).card := by
    rcases (fiber k).eq_empty_or_nonempty with h | ⟨i,hi⟩
    · simp [h]
    · have hk : key i = k := (mem_filter.mp hi).2
      exact hk ▸ capacity i
  let e (k : K) : ↥(fiber k) ↪ ↥(stock k) := Classical.choice <|
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using bound k)
  let pick (k : K) (i : I) (h : key i = k) : ↥(stock k) :=
    e k ⟨i, mem_filter.mpr ⟨mem_univ _,h⟩⟩
  let tip (i : I) : W := (pick (key i) i rfl).val
  have eval (i : I) (k : K) (h : key i = k) : tip i = (pick k i h).val := by subst k; rfl
  refine ⟨tip, fun i => (pick (key i) i rfl).property, ?_⟩
  intro i j hk hy
  have same : pick (key j) i hk = pick (key j) j rfl := Subtype.ext ((eval i _ hk).symm.trans hy)
  exact congrArg Subtype.val ((e (key j)).injective same)

/-- Allocate arms to all endpoint occurrences, counting repeated starts/stops
with multiplicity. No lower bound on the scale is needed once `F` exists. -/
theorem endpoint_assignment_exists (D : Ready F) : Nonempty (EndpointAssignment D) := by
  classical
  let key (o : D.EndIndex) : Bool × V := ((D.rs.get o.1).side, D.endVertex o)
  let stock (q : Bool × V) := F.fan q.2 q.1
  have capacity (o : D.EndIndex) : (univ.filter (fun j => key j = key o)).card ≤ (stock (key o)).card := calc
    _ ≤ (univ.filter (fun j : D.EndIndex => D.endVertex j = D.endVertex o)).card := by
      apply card_le_card
      exact fun _ hj => mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd (mem_filter.mp hj).2⟩
    _ ≤ cap184 := D.endVertex_load _
    _ = _ := (F.size _ (D.endVertex_active o) _).symm
  obtain ⟨tip, mem, uniq⟩ := select_in_fibers key stock capacity
  have color (o : D.EndIndex) : P.col (tip o) = Ycol (key o).1 := F.fan_color (D.endVertex_active o) (mem o)
  refine ⟨⟨tip, mem, ?_, ?_⟩⟩
  · intro i j he
    rcases Sym2.eq_iff.mp he with ⟨hx,hy⟩ | ⟨hx,_⟩
    · have hinj : Function.Injective Ycol := by intro a b; cases a <;> cases b <;> decide
      have hg := hinj ((color i).symm.trans ((congrArg P.col hy).trans (color j)))
      exact uniq i j (Prod.ext hg hx) hy
    · exact (F.fan_not_active (D.endVertex_active j) (mem j) (hx ▸ D.endVertex_active i)).elim
  · intro y
    apply (card_le_card_of_injOn key ?_ ?_).trans (F.load_pairs y)
    · intro i hi
      have hy : tip i = y := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,D.endVertex_active i⟩, hy ▸ mem i⟩
    · intro i hi j hj hk
      exact uniq i j hk ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- A chosen assignment, for direct use as `D.assignEndpoints.tip₁` and `tip₂`. -/
noncomputable def Ready.assignEndpoints (D : Ready F) : EndpointAssignment D :=
  Classical.choice (endpoint_assignment_exists D)

end EG184
