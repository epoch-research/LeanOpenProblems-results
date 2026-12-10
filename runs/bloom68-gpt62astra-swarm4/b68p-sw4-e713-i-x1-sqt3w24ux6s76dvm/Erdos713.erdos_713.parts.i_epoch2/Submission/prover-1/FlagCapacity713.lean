import Submission.FlagGraphDefs713

/-! # Exact capacity of the guarded flag paths

In the projection of a copy to a four-cycle-free base each page spends a distinct
vertex on one of the spine fibers. The resulting saturation forces both the flag
propagation and the separation of point and line roles.
-/

namespace FlagGraph713
open Finset SimpleGraph Function

/-- A (not necessarily injective) square in a square-free graph identifies a diagonal. -/
private theorem square_diagonal {V : Type*} {D : SimpleGraph V} (h4 : (cycleGraph 4).Free D)
    {u v x y : V} (hux : D.Adj u x) (hvx : D.Adj v x) (huy : D.Adj u y) (hvy : D.Adj v y) :
    u = v ∨ x = y := by
  by_cases huv : u = v
  · exact Or.inl huv
  right
  by_contra hxy
  let p : D.Walk u u := .cons hux (.cons hvx.symm (.cons hvy (.cons huy.symm .nil)))
  apply h4
  refine (cycleGraph_isContained_iff (by decide : 2 < 4)).2 ⟨u, p, ?_, rfl⟩
  refine Walk.isCycle_iff_isPath_tail_and_le_length.2 ⟨?_, (by decide : 3 ≤ 4)⟩
  rw [Walk.isPath_def]
  change [x, v, y, u].Nodup
  simp [hvx.ne', hxy, hux.ne', hvy.ne, Ne.symm huv, huy.ne']

/-- If `2*r` different vertices land in two fibers, these fibers have no room left. -/
private theorem exhausted {T I V : Type*} [Fintype I] {r : ℕ}
    (f : T → V × Fin r) (hf : Injective f) (a : I → T) (ha : Injective a)
    (size : Fintype.card I = 2*r) {x y : V}
    (h : ∀ i, (f (a i)).1 = x ∨ (f (a i)).1 = y) {z : T} (hz : (f z).1 = x) :
    ∃ i, a i = z := by
  classical
  let fiber (v : V) := univ.image fun j : Fin r ↦ (v, j)
  have hit {u : T} {v : V} (hu : (f u).1 = v) : f u ∈ fiber v :=
    mem_image.mpr ⟨(f u).2, mem_univ _, Prod.ext hu.symm rfl⟩
  let S := univ.image (f ∘ a)
  have hS : S ⊆ fiber x ∪ fiber y := by
    rintro _ hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    exact mem_union.mpr ((h i).imp hit hit)
  have cb (v : V) : (fiber v).card ≤ r := by
    simpa using (card_image_le (s := (univ : Finset (Fin r))) (f := fun j ↦ (v,j)))
  have cs : S.card = 2*r := by
    rw [Finset.card_image_of_injective _ (hf.comp ha), card_univ, size]
  have eq := eq_of_subset_of_card_le hS (calc
    (fiber x ∪ fiber y).card ≤ (fiber x).card + (fiber y).card := card_union_le _ _
    _ ≤ r + r := Nat.add_le_add (cb x) (cb y)
    _ = S.card := by omega)
  have mem : f z ∈ S := eq ▸ mem_union_left _ (hit hz)
  obtain ⟨i, _, hi⟩ := mem_image.mp mem
  exact ⟨i, hf hi⟩

private abbrev Vert (P L : Type*) (s : ℕ) := GP P L s ⊕ GLine L s

section Book
variable {P L V : Type*} {s r : ℕ} {D : SimpleGraph V} {R : P → L → Prop}

private abbrev point (p : P) : Vert P L s := .inl (.inl p)
private abbrev line (g : L) : Vert P L s := .inr (.inl g)
private abbrev spur (g : L) : Vert P L s := .inl (.inr (g, none))
private abbrev pageP (g : L) (i : Fin s) : Vert P L s := .inl (.inr (g, some i))
private abbrev pageL (g : L) (i : Fin s) : Vert P L s := .inr (.inr (g,i))

/-- Which private book does a vertex belong to (including both spine ends)? -/
private def bookOf : Vert P L s → Option L
  | .inl (.inl _) => none
  | .inl (.inr (g,_)) | .inr (.inl g) | .inr (.inr (g,_)) => some g

private def pageIndex : Vert P L s → Option (Option (Fin s))
  | .inr (.inl _) | .inl (.inl _) => none
  | .inl (.inr (_,i)) => some i
  | .inr (.inr (_,i)) => some (some i)

private theorem book_saturated (h4 : (cycleGraph 4).Free D)
    (f : (guarded R s).Copy (blow D r)) (hsize : s + 2 = 2*r) (g : L) {z : Vert P L s}
    (hz : (f z).1 = (f (line g)).1) : bookOf z = some g := by
  classical
  let π (w : Vert P L s) := (f w).1
  have adj {a b : Vert P L s} (e : (guarded R s).Adj a b) : D.Adj (π a) (π b) :=
    f.toHom.map_adj e
  have square (i : Fin s) : π (pageP g i) = π (spur g) ∨ π (pageL g i) = π (line g) :=
    square_diagonal h4 (adj (show (guarded R s).Adj (pageP g i) (pageL g i) from ⟨rfl,rfl⟩))
      (adj (show (guarded R s).Adj (spur g) (pageL g i) from rfl))
      (adj (show (guarded R s).Adj (pageP g i) (line g) from rfl))
      (adj (show (guarded R s).Adj (spur g) (line g) from rfl))
  let pick : Option (Option (Fin s)) → Vert P L s
    | none => line g
    | some none => spur g
    | some (some i) => if π (pageP g i) = π (spur g) then pageP g i else pageL g i
  have idx (i) : pageIndex (pick i) = i := by
    rcases i with _|(_|i)
    · rfl
    · rfl
    · dsimp only [pick]; split <;> rfl
  have bk (i) : bookOf (pick i) = some g := by
    rcases i with _|(_|i)
    · rfl
    · rfl
    · dsimp only [pick]; split <;> rfl
  have two (i) : π (pick i) = π (line g) ∨ π (pick i) = π (spur g) := by
    rcases i with _|(_|i)
    · exact .inl rfl
    · exact .inr rfl
    · dsimp only [pick]
      split
      · exact Or.inr ‹_›
      · exact Or.inl ((square i).resolve_left ‹_›)
  obtain ⟨i, rfl⟩ := exhausted f f.injective pick (LeftInverse.injective idx)
    (by simpa using hsize) two hz
  exact bk i

end Book

/-- The two hinge flags and each pair of linked flags have distinct lines, so
only their point diagonal can collapse. Induction carries this along each wire. -/
private theorem trace_wires {V : Type*} {D : SimpleGraph V} {k : ℕ}
    (h4 : (cycleGraph 4).Free D) {u : CP k → V} {v : CL k → V}
    (hinc : ∀ {p g}, core k p g → D.Adj (u p) (v g)) (hv : Injective v) :
    (∀ s : Slot k, u (some s) = u (some (.inl (owner s)))) ∧
      u none = u (some (.inl 0)) := by
  have square {a b : CP k} {g l : CL k} (hne : g ≠ l)
      (ag : core k a g) (bg : core k b g) (al : core k a l) (bl : core k b l) : u a = u b :=
    (square_diagonal h4 (hinc ag) (hinc bg) (hinc al) (hinc bl)).resolve_right (hv.ne hne)
  have irr (a : Slot k) : ¬ forward a a := by
    rcases a with i|⟨e,j⟩
    · exact id
    · rintro ⟨_, h⟩
      omega
  have link {a b : Slot k} (h : forward a b) : u (some a) = u (some b) :=
    square (g := .inl a) (l := .inl b) (fun he => irr a ((Sum.inl.inj he) ▸ h))
      (.inl rfl) (.inr (.inr h)) (.inr (.inl h)) (.inl rfl)
  constructor
  · rintro (i|⟨e,j⟩)
    · rfl
    · induction j using Fin.induction with
      | zero => exact (link (a := .inl e.val.1) (b := .inr (e,0)) ⟨rfl,rfl⟩).symm
      | succ j ih =>
        exact (link (a := .inr (e,j.castSucc)) (b := .inr (e,j.succ)) ⟨rfl,rfl⟩).symm.trans ih
  · exact square (g := .inr (.inr 0)) (l := .inr (.inr 1)) (by simp) trivial rfl trivial rfl

/-- Specializing at the terminal flag recovers every incidence of `side`. -/
private theorem station_inc {V : Type*} {D : SimpleGraph V} {k : ℕ}
    {u : CP k → V} {v : CL k → V} (hinc : ∀ {p g}, core k p g → D.Adj (u p) (v g))
    (wire : ∀ s : Slot k, u (some s) = u (some (.inl (owner s)))) {i : Fin 7} {l : Fin 8}
    (h : side i l) : D.Adj (u (some (.inl i))) (v (.inr (.inl l))) := by
  let e : Inc := ⟨(i,l), h⟩
  let s : Slot k := .inr (e, Fin.last k)
  have term : core k (some s) (.inr (.inl l)) := ⟨rfl,rfl⟩
  have t := hinc term
  rw [wire s] at t
  exact t

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The only subsets of the seven roles closed under taking a common point of two
stations touching the subset are the empty set, singletons and the full set.
This finite check is independent of the wire length and uses kernel reduction. -/
private theorem cut_growth : ∀ t : Finset (Fin 7), 2 ≤ t.card → t ≠ univ →
    ∃ x ∉ t, ∃ l : Fin 8, side x l ∧ (∃ a ∈ t, side a l) ∧
      ∃ m : Fin 8, m ≠ l ∧ side x m ∧ ∃ b ∈ t, side b m := by decide +kernel

private theorem point_dichotomy {V : Type*} {D : SimpleGraph V}
    (h4 : (cycleGraph 4).Free D) {P : Fin 7 → V} {B : Fin 8 → V} (hb : Injective B)
    (hinc : ∀ {i l}, side i l → D.Adj (P i) (B l)) : Injective P ∨ ∀ i, P i = P 0 := by
  classical
  by_cases hin : Injective P
  · exact .inl hin
  right
  obtain ⟨i,j,hij,hne⟩ : ∃ i j, P i = P j ∧ i ≠ j := by simpa [Injective] using hin
  let t := univ.filter fun a ↦ P a = P i
  have mem (a) : a ∈ t ↔ P a = P i := by simp [t]
  have ht : 2 ≤ t.card := one_lt_card.mpr ⟨i, (mem i).mpr rfl, j, (mem j).mpr hij.symm, hne⟩
  have full : t = univ := by
    by_contra hn
    obtain ⟨x,hx,l,hxl,⟨a,ha,hal⟩,m,hml,hxm,b,hb',hbm⟩ := cut_growth t ht hn
    have al : D.Adj (P i) (B l) := (mem a).mp ha ▸ hinc hal
    have bm : D.Adj (P i) (B m) := (mem b).mp hb' ▸ hinc hbm
    exact hx ((mem x).mpr ((square_diagonal h4 (hinc hxm) bm (hinc hxl) al).resolve_right (hb.ne hml)))
  have same (a) := (mem a).mp (full ▸ mem_univ a)
  exact fun a ↦ (same a).trans (same 0).symm

/-- The independent `cap k`-fold blowup of a four-cycle- and `J`-free graph avoids `H k`. -/
theorem free_blow {V : Type*} (D : SimpleGraph V) (h4 : (cycleGraph 4).Free D) (hJ : J.Free D)
    (k : ℕ) : (H k).Free (blow D (cap k)) := by
  classical
  rintro ⟨f⟩
  let u (p : CP k) := (f (point p)).1
  let v (g : CL k) := (f (line g)).1
  have hsize : pages k + 2 = 2 * cap k := by
    have hpos : 0 < cap k := Fintype.card_pos_iff.mpr ⟨Sum.inl 0⟩
    unfold pages
    omega
  have hv : Injective v := by
    intro g l he
    exact Option.some.inj (book_saturated h4 f hsize l (z := line g) he)
  have sep (p : CP k) (g : CL k) : u p ≠ v g := by
    intro he
    have h : (none : Option (CL k)) = some g := book_saturated h4 f hsize g (z := point p) he
    cases h
  have hcore {p g} (h : core k p g) : D.Adj (u p) (v g) :=
    f.toHom.map_adj (show (H k).Adj (point p) (line g) from h)
  obtain ⟨wire, hinge⟩ := trace_wires h4 hcore hv
  let P (i : Fin 7) := u (some (.inl i))
  let B (l : Fin 8) := v (.inr (.inl l))
  have hb : Injective B := fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj (hv he))
  have inc {i l} (h : side i l) : D.Adj (P i) (B l) := station_inc hcore wire h
  rcases point_dichotomy h4 hb inc with hp|hp
  · apply hJ
    refine ⟨⟨⟨Sum.elim P B, ?_⟩, hp.sumElim hb (fun i l ↦ sep _ _)⟩⟩
    rintro (i|l) (j|m) e
    · exact False.elim e
    · exact inc e
    · exact (inc e).symm
    · exact False.elim e
  · have flat (p : CP k) : u p = P 0 := by
      cases p with
      | none => exact hinge
      | some s => exact (wire s).trans (hp (owner s))
    let rank (p : CP k) := (f (point p)).2
    have hr : Injective rank := by
      intro p q he
      have eq : f (point p) = f (point q) := Prod.ext ((flat p).trans (flat q).symm) he
      exact Sum.inl.inj (Sum.inl.inj (f.injective eq))
    have bad := Fintype.card_le_of_injective rank hr
    have count : Fintype.card (CP k) = cap k + 1 := Fintype.card_option
    rw [count, Fintype.card_fin] at bad
    omega

end FlagGraph713
