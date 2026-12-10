import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splitting finite systems of alternating closed trails

`FormalSplit` works with a finite type of directed edges. It does not require a
finite vertex type, an enumeration of cycles, or a simple-graph representation.

* `Edges.exists_simple_of_budgets` is the main existence theorem. Writing `q`
  for the number of orbits and `a,b` for the initial layer budgets, the final
  threading satisfies `q(final) + q(initial) ≤ a + b`.
* `Edges.split_layers` also returns the intermediate threading and exact traces
  of the two stages. `Edges.TwoPhase.mid_bound` bounds the intermediate orbit
  count; `Edges.Splits.descents_eq` and `Edges.Splits.card_descents_le` give the
  descent invariants for either trace.

A descent means failure of strict increase. `Edges.descents_eq_strict` converts
from ordinary strict descents when outer ranks do not tie initially. Edges are
distinguished elements: in a directed multigraph the conclusion allows a simple
two-edge cycle on antiparallel edges. This cannot occur for an orientation with
one directed edge per edge of a simple undirected graph.
-/

namespace FormalSplit

open Equiv Equiv.Perm Finset

variable {E V L : Type*}

/-- The orbit containing an edge, as a quotient by mathlib's `SameCycle`. -/
abbrev Orbits (σ : Perm E) := Quotient (SameCycle.setoid σ)

/-- Number of all orbits, including singleton orbits. -/
noncomputable def orbitCount (σ : Perm E) : ℕ := Nat.card (Orbits σ)

/-- Every new orbit is contained in an old orbit (new permutation first). -/
def Refines (τ σ : Perm E) : Prop := ∀ ⦃x y⦄, τ.SameCycle x y → σ.SameCycle x y

/-- Exchange the *successors* of `i` and `j`, leaving the other successors alone. -/
noncomputable def switch (σ : Perm E) (i j : E) : Perm E := by
  classical exact σ * swap i j

@[simp] theorem switch_left (σ : Perm E) (i j : E) : switch σ i j i = σ j := by
  classical simp [switch]

@[simp] theorem switch_right (σ : Perm E) (i j : E) : switch σ i j j = σ i := by
  classical simp [switch]

theorem switch_of_ne (σ : Perm E) {i j x : E} (hi : x ≠ i) (hj : x ≠ j) :
    switch σ i j x = σ x := by
  classical simp [switch, swap_apply_of_ne_of_ne hi hj]

section Orbits

variable [Finite E] {σ : Perm E} {i j : E}

/-- A forward-invariant property holds on the whole finite orbit of any point
satisfying it. -/
theorem of_forward_closed {p : E → Prop} (h : ∀ x, p x → p (σ x))
    {x y : E} (hxy : σ.SameCycle x y) (hx : p x) : p y := by
  obtain ⟨k, rfl⟩ := hxy.exists_nat_pow_eq
  clear hxy
  induction k with
  | zero => exact hx
  | succ k ih => simpa only [pow_succ', mul_apply] using h _ ih

theorem switch_refines (hij : σ.SameCycle i j) : Refines (switch σ i j) σ := by
  intro x y hxy
  apply of_forward_closed (p := σ.SameCycle x) _ hxy SameCycle.rfl
  intro z hz
  by_cases hi : z = i
  · subst z; simpa using (hz.trans hij).apply_right
  by_cases hj : z = j
  · subst z; simpa using (hz.trans hij.symm).apply_right
  rw [switch_of_ne _ hi hj]
  exact hz.apply_right

/-- A switch inside one orbit separates the two cut points. The segment from
`σ i` through the first occurrence of `j` is closed under the new successor,
contains `j`, and does not contain `i`. -/
theorem switch_separates (hne : i ≠ j) (hij : σ.SameCycle i j) :
    ¬ (switch σ i j).SameCycle i j := by
  classical
  let m := Nat.find hij.exists_nat_pow_eq
  have hm : (σ ^ m) i = j := Nat.find_spec hij.exists_nat_pow_eq
  have hmin {k : ℕ} (hk : (σ ^ k) i = j) : m ≤ k := Nat.find_min' _ hk
  have hmpos : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    exact hne (by simpa [hz] using hm)
  let seg := fun x : E => ∃ k : ℕ, 0 < k ∧ k ≤ m ∧ (σ ^ k) i = x
  have hjseg : seg j := ⟨m, hmpos, le_rfl, hm⟩
  have hiseg : ¬ seg i := by
    rintro ⟨k, hk, hkm, hki⟩
    have h : (σ ^ (m - k)) i = j := by
      calc
        (σ ^ (m - k)) i = (σ ^ (m - k)) ((σ ^ k) i) := by rw [hki]
        _ = (σ ^ (m - k + k)) i := by rw [pow_add, mul_apply]
        _ = j := by rwa [Nat.sub_add_cancel hkm]
    have := hmin h
    omega
  intro h
  apply hiseg
  apply of_forward_closed (p := seg) _ h.symm hjseg
  intro x hx
  by_cases hxj : x = j
  · subst x
    exact ⟨1, by decide, hmpos, by simp⟩
  have hxi : x ≠ i := fun h => hiseg (h ▸ hx)
  obtain ⟨k, hk, hkm, hkx⟩ := hx
  have hlt : k < m := lt_of_le_of_ne hkm (fun h => hxj (hkx.symm.trans (h ▸ hm)))
  exact ⟨k + 1, by omega, hlt, by rw [switch_of_ne _ hxi hxj, pow_succ', mul_apply, hkx]⟩

private def orbitMap {τ σ : Perm E} (h : Refines τ σ) : Orbits τ → Orbits σ :=
  Quotient.map id h

omit [Finite E] in
private theorem orbitMap_surjective {τ σ : Perm E} (h : Refines τ σ) :
    Function.Surjective (orbitMap h) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x => exact ⟨Quotient.mk _ x, rfl⟩

/-- Strict refinement increases the number of orbits. -/
theorem orbitCount_lt_of_separates {τ σ : Perm E} (h : Refines τ σ)
    (hij : σ.SameCycle i j) (hsep : ¬ τ.SameCycle i j) : orbitCount σ < orbitCount τ := by
  classical
  let := Fintype.ofFinite E
  simp only [orbitCount, Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_surjective_not_injective (orbitMap h) (orbitMap_surjective h)
  intro hinj
  apply hsep
  apply Quotient.exact (s := SameCycle.setoid τ)
  apply hinj
  exact Quotient.sound (s := SameCycle.setoid σ) hij

/-- The orbit after a switch is unchanged if it contains neither cut point. -/
private theorem outside_switch {x y : E} (hi : ¬ (switch σ i j).SameCycle x i)
    (hj : ¬ (switch σ i j).SameCycle x j) (h : σ.SameCycle x y) :
    (switch σ i j).SameCycle x y := by
  apply of_forward_closed (p := (switch σ i j).SameCycle x) _ h SameCycle.rfl
  intro z hz
  have hzi : z ≠ i := fun e => hi (e ▸ hz)
  have hzj : z ≠ j := fun e => hj (e ▸ hz)
  rw [← switch_of_ne σ hzi hzj]
  exact hz.apply_right

/-- A same-orbit successor switch makes exactly one additional orbit. -/
theorem orbitCount_switch (hne : i ≠ j) (hij : σ.SameCycle i j) :
    orbitCount (switch σ i j) = orbitCount σ + 1 := by
  classical
  have h := switch_refines hij
  have hlo := orbitCount_lt_of_separates h hij (switch_separates hne hij)
  apply Nat.le_antisymm _ hlo
  let := Fintype.ofFinite E
  let τ := switch σ i j
  let qi : Orbits τ := Quotient.mk _ i
  let f : Orbits τ → Option (Orbits σ) := fun q => if q = qi then none else some (orbitMap h q)
  have hf : Function.Injective f := by
    intro q r heq
    by_cases hq : q = qi
    · by_cases hr : r = qi
      · exact hq.trans hr.symm
      · simp [f, hq, hr] at heq
    by_cases hr : r = qi
    · simp [f, hq, hr] at heq
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective r
    have eqold : orbitMap h (Quotient.mk _ x) = orbitMap h (Quotient.mk _ y) := by
      simpa [f, hq, hr] using heq
    have hxy : σ.SameCycle x y := Quotient.exact (s := SameCycle.setoid σ) eqold
    have hxi : ¬ τ.SameCycle x i := fun hx => hq (Quotient.sound hx)
    have hyi : ¬ τ.SameCycle y i := fun hy => hr (Quotient.sound hy)
    apply Quotient.sound (s := SameCycle.setoid τ)
    by_cases hxj : τ.SameCycle x j
    · by_cases hyj : τ.SameCycle y j
      · exact hxj.trans hyj.symm
      · exact (outside_switch hyi hyj hxy.symm).symm
    · exact outside_switch hxi hxj hxy
  simpa only [orbitCount, Nat.card_eq_fintype_card, Fintype.card_option] using
    Fintype.card_le_of_injective f hf

theorem orbitCount_le_card (σ : Perm E) : orbitCount σ ≤ Nat.card E :=
  Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

end Orbits

/-- A bipartite directed edge system. The vertex type may be infinite. -/
structure Edges (E V : Type*) where
  src : E → V
  dst : E → V
  side : V → Bool
  crosses : ∀ e, side (src e) ≠ side (dst e)

namespace Edges

variable (G : Edges E V)

/-- `σ` respects endpoints (on a finite edge type, it threads the edges into closed trails). -/
def Follows (σ : Perm E) : Prop := ∀ e, G.src (σ e) = G.dst e

/-- No target in layer `s` occurs twice in an orbit. -/
def LayerSimple (s : Bool) (σ : Perm E) : Prop :=
  ∀ ⦃i j⦄, σ.SameCycle i j → G.side (G.dst i) = s → G.dst i = G.dst j → i = j

/-- The target map is injective on each orbit. -/
def Simple (σ : Perm E) : Prop := ∀ ⦃i j⦄, σ.SameCycle i j → G.dst i = G.dst j → i = j

/-- Set-based form of vertex simplicity, useful when extracting individual cycles. -/
theorem Simple.injOn_orbit {G : Edges E V} {σ : Perm E} (h : G.Simple σ) (x : E) :
    Set.InjOn G.dst {y | σ.SameCycle x y} :=
  fun _ hi _ hj hd => h (hi.symm.trans hj) hd

/-- For a valid threading, simplicity also holds when each edge is indexed by
its source rather than its target. -/
theorem Simple.src_injOn_orbit {G : Edges E V} {σ : Perm E} (h : G.Simple σ)
    (hf : G.Follows σ) (x : E) : Set.InjOn G.src {y | σ.SameCycle x y} := by
  intro i hi j hj hs
  apply σ.symm.injective
  apply h ((hi.symm.trans hj).symm_apply_left.symm_apply_right)
  rwa [← hf (σ.symm i), ← hf (σ.symm j), apply_symm_apply, apply_symm_apply]

theorem follows_switch {σ : Perm E} (hf : G.Follows σ) {i j : E} (h : G.dst i = G.dst j) :
    G.Follows (switch σ i j) := by
  intro e
  by_cases hi : e = i
  · subst e; simpa using (hf j).trans h.symm
  by_cases hj : e = j
  · subst e; simpa using (hf i).trans h
  rw [switch_of_ne _ hi hj, hf]

section Counts

variable [Fintype E] [LinearOrder L] (rank : V → L)

/-- Turns whose two outer vertices lie in layer `s` and fail to increase
strictly. The incoming edge `e` indexes the turn `src e → dst e → dst (σ e)`.
For `Follows` permutations the two outer vertices automatically have the same
side. Counting ties makes the statement valid even for antiparallel edges
and non-injective rank maps. -/
def descents (s : Bool) (σ : Perm E) : Finset E :=
  univ.filter fun e => G.side (G.src e) = s ∧ rank (G.dst (σ e)) ≤ rank (G.src e)

@[simp] theorem mem_descents {s : Bool} {σ : Perm E} {e : E} :
    e ∈ G.descents rank s σ ↔ G.side (G.src e) = s ∧ rank (G.dst (σ e)) ≤ rank (G.src e) := by
  simp [descents]

/-- When the outer ranks never tie on the initial threading, ordinary strict
descents give exactly the budget used here. -/
theorem descents_eq_strict (s : Bool) {σ : Perm E}
    (h : ∀ e, rank (G.dst (σ e)) ≠ rank (G.src e)) :
    G.descents rank s σ = univ.filter fun e =>
      G.side (G.src e) = s ∧ rank (G.dst (σ e)) < rank (G.src e) := by
  ext e
  simp [lt_iff_le_and_ne, h]

/-- Mark a maximum-rank source of layer `s` in an orbit. Its two-step
successor cannot have higher rank, so the outgoing turn is charged to `s`. -/
theorem exists_descent (s : Bool) {σ : Perm E} (hf : G.Follows σ) (x : E) :
    ∃ e ∈ G.descents rank s σ, σ.SameCycle x e := by
  classical
  have flip (e : E) : G.side (G.src (σ e)) = !(G.side (G.src e)) := by
    rw [hf]; exact Bool.eq_not_of_ne (G.crosses e).symm
  let A := univ.filter fun e => σ.SameCycle x e ∧ G.side (G.src e) = s
  have hA {e : E} : e ∈ A ↔ σ.SameCycle x e ∧ G.side (G.src e) = s := by simp [A]
  have hn : A.Nonempty := by
    by_cases hx : G.side (G.src x) = s
    · exact ⟨x, hA.mpr ⟨SameCycle.rfl, hx⟩⟩
    · exact ⟨σ x, hA.mpr ⟨SameCycle.rfl.apply_right, by simp [flip, Bool.eq_not_of_ne hx]⟩⟩
  obtain ⟨e, he, hm⟩ := A.exists_max_image (fun e => rank (G.src e)) hn
  obtain ⟨horb, hside⟩ := hA.mp he
  have he' : σ (σ e) ∈ A := hA.mpr ⟨horb.apply_right.apply_right, by simp [flip, hside]⟩
  exact ⟨e, (G.mem_descents rank).mpr ⟨hside, by simpa only [hf (σ e)] using hm _ he'⟩, horb⟩

/-- Each orbit uses a distinct descent in each layer. -/
theorem orbitCount_le_descents (s : Bool) {σ : Perm E} (hf : G.Follows σ) :
    orbitCount σ ≤ (G.descents rank s σ).card := by
  let f : G.descents rank s σ → Orbits σ := fun e => Quotient.mk _ e.val
  have surj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      obtain ⟨e, he, hx⟩ := G.exists_descent rank s hf x
      exact ⟨⟨e, he⟩, Quotient.sound (s := SameCycle.setoid σ) hx.symm⟩
  exact (Nat.card_le_card_of_surjective f surj).trans_eq (Nat.card_eq_finsetCard _)

/-- A switch at an `s` vertex does not touch any layer-`s` descent. -/
theorem descents_switch_eq {s : Bool} (σ : Perm E) {i j : E}
    (hs : G.side (G.dst i) = s) (hij : G.dst i = G.dst j) :
    G.descents rank s (switch σ i j) = G.descents rank s σ := by
  have hi : G.side (G.src i) ≠ s := hs ▸ G.crosses i
  have hj : G.side (G.src j) ≠ s := (hij ▸ hs : G.side (G.dst j) = s) ▸ G.crosses j
  ext x
  by_cases hxi : x = i
  · simp [hxi, hi]
  by_cases hxj : x = j
  · simp [hxj, hj]
  simp [switch_of_ne _ hxi hxj]

private theorem cost_swap_le_one (x y a b : L) (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ b ≤ x then 1 else 0 : ℕ) + (if q ∧ a ≤ y then 1 else 0) ≤
    (if p ∧ a ≤ x then 1 else 0) + (if q ∧ b ≤ y then 1 else 0) + 1 := by
  split_ifs <;> first | decide | grind

/-- In fact a switch increases any one layer's count by at most **one**:
if both new comparisons descend, both old comparisons cannot strictly rise. -/
theorem card_descents_switch_le (s : Bool) (σ : Perm E) {i j : E} (hne : i ≠ j) :
    (G.descents rank s (switch σ i j)).card ≤ (G.descents rank s σ).card + 1 := by
  classical
  let c := fun (π : Perm E) (x : E) =>
    if G.side (G.src x) = s ∧ rank (G.dst (π x)) ≤ rank (G.src x) then 1 else (0 : ℕ)
  have hc (π : Perm E) : (G.descents rank s π).card = ∑ x, c π x :=
    (Finset.sum_boole (R := ℕ) _ _).symm
  let S := ((univ : Finset E).erase i).erase j
  have sep (f : E → ℕ) : ∑ x, f x = f i + (f j + ∑ x ∈ S, f x) := by
    rw [← add_sum_erase univ f (mem_univ i), ← add_sum_erase _ f (mem_erase.mpr ⟨hne.symm, mem_univ j⟩)]
  have heq : ∑ x ∈ S, c (switch σ i j) x = ∑ x ∈ S, c σ x := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨hxj, hx'⟩ := mem_erase.mp hx
    simp [c, switch_of_ne _ (mem_erase.mp hx').1 hxj]
  have hloc : c (switch σ i j) i + c (switch σ i j) j ≤ c σ i + c σ j + 1 := by
    simpa only [c, switch_left, switch_right] using
      cost_swap_le_one (rank (G.src i)) (rank (G.src j)) (rank (G.dst (σ i))) (rank (G.dst (σ j)))
        (G.side (G.src i) = s) (G.side (G.src j) = s)
  rw [hc, hc, sep, sep, heq]
  omega

end Counts

/-- An explicit finite derivation by same-orbit switches at repeated targets
in layer `s`. The index `k` is the exact number of switches performed. -/
inductive Splits (G : Edges E V) (s : Bool) : ℕ → Perm E → Perm E → Prop where
  | nil (σ : Perm E) : Splits G s 0 σ σ
  | cons {k : ℕ} {σ τ : Perm E} {i j : E} (hne : i ≠ j) (hc : σ.SameCycle i j)
      (hs : G.side (G.dst i) = s) (hd : G.dst i = G.dst j)
      (tail : Splits G s k (switch σ i j) τ) : Splits G s (k + 1) σ τ

namespace Splits

variable {G : Edges E V} {s : Bool} {k : ℕ} {σ τ : Perm E}

theorem follows (h : G.Splits s k σ τ) : G.Follows σ → G.Follows τ := by
  induction h with
  | nil => exact id
  | cons _ _ _ hd _ ih => exact fun hf => ih (G.follows_switch hf hd)

theorem refines [Finite E] (h : G.Splits s k σ τ) : Refines τ σ := by
  induction h with
  | nil => exact fun _ _ h => h
  | cons _ hc _ _ _ ih => exact fun _ _ h => switch_refines hc (ih h)

theorem count [Finite E] (h : G.Splits s k σ τ) : orbitCount τ = orbitCount σ + k := by
  induction h with
  | nil => simp
  | cons hne hc _ _ _ ih => rw [ih, orbitCount_switch hne hc]; omega

theorem descents_eq [Fintype E] [LinearOrder L] (h : G.Splits s k σ τ) (rank : V → L) :
    G.descents rank s τ = G.descents rank s σ := by
  induction h with
  | nil => rfl
  | cons _ _ hs hd _ ih => exact ih.trans (G.descents_switch_eq rank _ hs hd)

theorem card_descents_le [Fintype E] [LinearOrder L] (h : G.Splits s k σ τ)
    (rank : V → L) (t : Bool) : (G.descents rank t τ).card ≤ (G.descents rank t σ).card + k := by
  induction h with
  | nil => simp
  | @cons _ π _ _ _ hne _ _ _ _ ih =>
    have := G.card_descents_switch_le rank t π hne
    omega

end Splits

/-- Repeatedly split on a single layer, without changing the finite edge set.
The number of orbits strictly increases and is bounded by `Nat.card E`. -/
theorem split_layer [Finite E] (s : Bool) (σ : Perm E) :
    ∃ (k : ℕ) (μ : Perm E), G.Splits s k σ μ ∧ G.LayerSimple s μ := by
  classical
  by_cases hsimp : G.LayerSimple s σ
  · exact ⟨0, σ, .nil _, hsimp⟩
  simp only [LayerSimple, not_forall] at hsimp
  push Not at hsimp
  obtain ⟨i, j, hc, hs, hd, hne⟩ := hsimp
  obtain ⟨k, μ, htail, hsimple⟩ := split_layer s (switch σ i j)
  exact ⟨k + 1, μ, .cons hne hc hs hd htail, hsimple⟩
termination_by Nat.card E - orbitCount σ
decreasing_by
  have := orbitCount_switch hne hc
  have := orbitCount_le_card (switch σ i j)
  omega

/-- Certificate recording the two stages. `μ` is the intermediate threading,
`τ` the final one, and `k,l` count actual successor switches. -/
structure TwoPhase (G : Edges E V) (s : Bool) (σ μ τ : Perm E) (k l : ℕ) : Prop where
  first : G.Splits s k σ μ
  mid_simple : G.LayerSimple s μ
  second : G.Splits (!s) l μ τ
  simple : G.Simple τ

/-- Resolve all repeated vertices on side `s` first, then on its complement. -/
theorem split_layers [Finite E] (s : Bool) (σ : Perm E) :
    ∃ (μ τ : Perm E) (k l : ℕ), G.TwoPhase s σ μ τ k l := by
  obtain ⟨k, μ, hk, hm⟩ := G.split_layer s σ
  obtain ⟨l, τ, hl, ht⟩ := G.split_layer (!s) μ
  refine ⟨μ, τ, k, l, hk, hm, hl, ?_⟩
  intro i j hij hd
  by_cases hs : G.side (G.dst i) = s
  · exact hm (hl.refines hij) hs hd
  · exact ht hij (Bool.eq_not_of_ne hs) hd

namespace TwoPhase

variable {G : Edges E V} {s : Bool} {σ μ τ : Perm E} {k l : ℕ}

theorem follows (h : G.TwoPhase s σ μ τ k l) (hf : G.Follows σ) : G.Follows τ :=
  h.second.follows (h.first.follows hf)

theorem refines [Finite E] (h : G.TwoPhase s σ μ τ k l) : Refines τ σ :=
  fun _ _ hc => h.first.refines (h.second.refines hc)

variable [Fintype E] [LinearOrder L]

/-- The initial `s` budget pays for the intermediate orbits (in particular,
for the `k` first-stage splits). -/
theorem mid_bound (h : G.TwoPhase s σ μ τ k l) (rank : V → L) (hf : G.Follows σ) :
    orbitCount μ ≤ (G.descents rank s σ).card := by
  rw [← h.first.descents_eq rank]
  exact G.orbitCount_le_descents rank s (h.first.follows hf)

/-- The final number of orbits plus the initial number is at most the sum of
the two initial descent budgets. This sharper form uses the one-descent cost. -/
theorem bound (h : G.TwoPhase s σ μ τ k l) (rank : V → L) (hf : G.Follows σ) :
    orbitCount τ + orbitCount σ ≤ (G.descents rank s σ).card + (G.descents rank (!s) σ).card := by
  have hmid := h.mid_bound rank hf
  have hcount := h.first.count
  have hother := h.first.card_descents_le rank (!s)
  have hfinal := G.orbitCount_le_descents rank (!s) (h.follows hf)
  rw [h.second.descents_eq rank] at hfinal
  omega

end TwoPhase

/-- Main budget interface. `τ` uses exactly the same directed edges and its
orbits refine those of `σ`; each orbit visits each target vertex at most once. -/
theorem exists_simple_of_budgets [Fintype E] [LinearOrder L] (rank : V → L) (σ : Perm E)
    (hf : G.Follows σ) {a b : ℕ} (hA : (G.descents rank false σ).card ≤ a)
    (hB : (G.descents rank true σ).card ≤ b) :
    ∃ τ : Perm E, G.Follows τ ∧ Refines τ σ ∧ G.Simple τ ∧ orbitCount τ + orbitCount σ ≤ a + b := by
  obtain ⟨μ, τ, k, l, h⟩ := G.split_layers false σ
  refine ⟨τ, h.follows hf, h.refines, h.simple, ?_⟩
  exact (h.bound rank hf).trans (Nat.add_le_add hA hB)

/-- Common symmetric-budget corollary: at most `2*n` vertex-simple orbits. -/
theorem exists_simple_le_twice [Fintype E] [LinearOrder L] (rank : V → L) (σ : Perm E)
    (hf : G.Follows σ) (n : ℕ) (hA : (G.descents rank false σ).card ≤ n)
    (hB : (G.descents rank true σ).card ≤ n) :
    ∃ τ : Perm E, G.Follows τ ∧ Refines τ σ ∧ G.Simple τ ∧ orbitCount τ ≤ 2 * n := by
  obtain ⟨τ, ht, hr, hs, hb⟩ := G.exists_simple_of_budgets rank σ hf hA hB
  exact ⟨τ, ht, hr, hs, by omega⟩

end Edges
end FormalSplit
