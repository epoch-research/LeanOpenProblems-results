import Submission.StarWindowAtomPartition

/-!
# The audited internal/cross/exceptional geometry

`home` names the once-fixed disjoint core supports (unhosted labels may have
`none`). Only selected anchors must be hosted. Rows and the three spoke
classes below are literal filters of the ORIGINAL ambient graph. A retained
selected--selected cross atom uses cross spokes at BOTH ends; failure at
EITHER end switches both reservations to internal spokes, and the whole atom
is tagged for deferral.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (S X : Finset V) (home : V → Option H)

/-- All original internal neighbors, including internal occurrences of `X`. -/
def internalRow (v : V) : Finset V := G.neighborFinset v |>.filter fun x => home x = home v

/-- The frozen `K_v`, BEFORE selection: external neighbors outside `X`. -/
def crossRow (v : V) : Finset V := G.neighborFinset v |>.filter fun x => home x ≠ home v ∧ x ∉ X

/-- Original selected count in a deterministic finite row. -/
def selectedCount (K : Finset V) : ℕ := (K ∩ S).card

/-- Both endpoints must pass their OWN raw `K` row. -/
def retainedCross (v w : V) : Bool := decide
  (home v ≠ home w ∧
    ¬StarWindowBernoulli.bad (crossRow G X home v).card (selectedCount S (crossRow G X home v)) ∧
    ¬StarWindowBernoulli.bad (crossRow G X home w).card (selectedCount S (crossRow G X home w)))

/-- False means an internal reservation, including a failed cross edge. -/
def reservationRow (v : V) (b : Bool) : Finset V :=
  (if b then crossRow G X home v else internalRow G home v) \ S

/-- EXACTLY three residual classes. Internal `X` is class zero. -/
def spokeClass (v x : V) : Fin 3 := if home x = home v then 0 else if x ∈ X then 1 else 2

@[simp] lemma mem_internalRow (v x : V) :
    x ∈ internalRow G home v ↔ G.Adj v x ∧ home x = home v := by simp [internalRow]

@[simp] lemma mem_crossRow (v x : V) :
    x ∈ crossRow G X home v ↔ G.Adj v x ∧ home x ≠ home v ∧ x ∉ X := by simp [crossRow]

lemma retainedCross_symm (v w : V) : retainedCross G S X home v w = retainedCross G S X home w v := by
  simp only [retainedCross]
  congr 1
  apply propext
  simp only [ne_comm (a := home v), and_comm, and_left_comm]

@[simp] lemma retainedCross_true (v w : V) : retainedCross G S X home v w = true ↔
    home v ≠ home w ∧
    ¬StarWindowBernoulli.bad (crossRow G X home v).card (selectedCount S (crossRow G X home v)) ∧
    ¬StarWindowBernoulli.bad (crossRow G X home w).card (selectedCount S (crossRow G X home w)) := by
  simp [retainedCross]

lemma reservationRow_subset (v : V) (b : Bool) :
    reservationRow G S X home v b ⊆ G.neighborFinset v \ S := by
  intro x hx
  have hx' := Finset.mem_sdiff.mp hx
  refine Finset.mem_sdiff.mpr ⟨?_, hx'.2⟩
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hx'
  · exact (Finset.mem_filter.mp hx'.1).1
  · exact (Finset.mem_filter.mp hx'.1).1

lemma reservationRows_disjoint (v : V) :
    Disjoint (reservationRow G S X home v false) (reservationRow G S X home v true) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' : G.Adj v x ∧ home x = home v := (mem_internalRow G home v x).mp (Finset.mem_sdiff.mp hx).1
  have hy' : G.Adj v x ∧ home x ≠ home v ∧ x ∉ X := (mem_crossRow G X home v x).mp (Finset.mem_sdiff.mp hy).1
  exact hy'.2.1 hx'.2

/-- The actual external exposure of a center, not the helper minimum degree. -/
def externalRow (v : V) : Finset V := G.neighborFinset v \ internalRow G home v

lemma selected_neighbors_bound (v : V) : (selectedNeighbors G S v).card ≤
    selectedCount S (internalRow G home v) + (externalRow G home v).card := by
  have hsub : selectedNeighbors G S v ⊆ (internalRow G home v ∩ S) ∪ externalRow G home v := by
    intro x hx
    have hx' := (mem_selectedNeighbors G S v x).mp hx
    by_cases hh : home x = home v
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨(mem_internalRow G home v x).mpr ⟨hx'.1, hh⟩, hx'.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hx'.1, by simp [hh]⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Scalar core rows imply the exact reservation inequality. No `t=o(d0)` is used. -/
lemma internal_margin_of_scalar {p t s h : ℝ} (hp : 0 ≤ 1 - 4 * p)
    (hgate : 0 < (1 - 4 * p) * (h - t) - 2 * s - t) (v : V)
    (hdeg : h - t ≤ ((internalRow G home v).card : ℝ))
    (hsel : (selectedCount S (internalRow G home v) : ℝ) ≤ 2 * p * (internalRow G home v).card + s)
    (hext : ((externalRow G home v).card : ℝ) ≤ t) :
    2 * selectedCount S (internalRow G home v) + (externalRow G home v).card <
      (internalRow G home v).card := by
  have hmul := mul_le_mul_of_nonneg_left hdeg hp
  have hn : (2 * selectedCount S (internalRow G home v) + (externalRow G home v).card : ℝ) <
      (internalRow G home v).card := by nlinarith
  exact_mod_cast hn

/-- Discharge the finite-greedy row premise from the actual good-row test and
one internal scalar margin at each selected center. -/
lemma reservationRoom (hXS : Disjoint X S)
    (hmargin : ∀ v ∈ S, 2 * selectedCount S (internalRow G home v) + (externalRow G home v).card <
      (internalRow G home v).card) :
    ∀ v ∈ S, ∀ w ∈ selectedNeighbors G S v,
      (demandGroup G S (retainedCross G S X home) v (retainedCross G S X home v w)).card <
        (reservationRow G S X home v (retainedCross G S X home v w)).card := by
  intro v hv w hw
  cases hb : retainedCross G S X home v w with
  | false =>
    have hbnd := selected_neighbors_bound G S home v
    have hgroup : (demandGroup G S (retainedCross G S X home) v false).card ≤
        (selectedNeighbors G S v).card := Finset.card_filter_le _ _
    have hsplit := Finset.card_sdiff_add_card_inter (internalRow G home v) S
    change (internalRow G home v \ S).card + selectedCount S (internalRow G home v) = _ at hsplit
    have hm := hmargin v hv
    change _ < (internalRow G home v \ S).card
    omega
  | true =>
    have hgood := (StarWindowBernoulli.good_iff _ _).mp ((retainedCross_true G S X home v w).mp hb).2.1
    have hsub : demandGroup G S (retainedCross G S X home) v true ⊆ crossRow G X home v ∩ S := by
      intro x hx
      obtain ⟨hxN, hxT⟩ := Finset.mem_filter.mp hx
      obtain ⟨ha, hxS⟩ := (mem_selectedNeighbors G S v x).mp hxN
      have hxC := (retainedCross_true G S X home v x).mp hxT
      exact Finset.mem_inter.mpr ⟨(mem_crossRow G X home v x).mpr
        ⟨ha, Ne.symm hxC.1, fun hxX => Finset.disjoint_left.mp hXS hxX hxS⟩, hxS⟩
    have hgroup := Finset.card_le_card hsub
    have hsplit := Finset.card_sdiff_add_card_inter (crossRow G X home v) S
    have hsmall : 2 * selectedCount S (crossRow G X home v) < (crossRow G X home v).card := by
      have hk : (32 : ℝ) ≤ (crossRow G X home v).card := by exact_mod_cast hgood.1
      have hh : (2 * selectedCount S (crossRow G X home v) : ℝ) < (crossRow G X home v).card := by linarith [hgood.2]
      exact_mod_cast hh
    change _ < (crossRow G X home v \ S).card
    change _ + selectedCount S (crossRow G X home v) = _ at hsplit
    change _ ≤ selectedCount S (crossRow G X home v) at hgroup
    omega

/-- The complete physical original-star partition with the audited reservations.
Disjoint prepared cores provide `home`; the only sample premise is the proved
scalar internal margin. No matching, partition, or routing is postulated. -/
theorem exists_lsmw_atomization [Nonempty V] (he : PhysicalGraph.EvenGraph G)
    (hXS : Disjoint X S)
    (hmargin : ∀ v ∈ S, 2 * selectedCount S (internalRow G home v) + (externalRow G home v).card <
      (internalRow G home v).card) :
    Nonempty (Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)) := by
  apply exists_atomization he (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home)
  · exact fun v _ b => reservationRow_subset G S X home v b
  · exact fun v _ => reservationRows_disjoint G S X home v
  · exact reservationRoom G S X home hXS hmargin

/-- Retained-cross reservations really use external nonexceptional spokes. -/
lemma retained_reservation_is_cross
    (R : Reservations G S (retainedCross G S X home) (reservationRow G S X home))
    {v w : V} (hv : v ∈ S) (hw : w ∈ selectedNeighbors G S v)
    (hc : retainedCross G S X home v w = true) :
    home (R.port v w) ≠ home v ∧ R.port v w ∉ X := by
  have hm := R.member v hv w hw
  rw [hc] at hm
  exact ((mem_crossRow G X home v _).mp (Finset.mem_sdiff.mp hm).1).2

/-- Every failed selected--selected cross edge reserves INTERNALLY. The
classification below defers its WHOLE length-three atom, not just its middle. -/
lemma failed_reservation_is_internal
    (R : Reservations G S (retainedCross G S X home) (reservationRow G S X home))
    {v w : V} (hv : v ∈ S) (hw : w ∈ selectedNeighbors G S v)
    (hc : retainedCross G S X home v w = false) : home (R.port v w) = home v := by
  have hm := R.member v hv w hw
  rw [hc] at hm
  exact ((mem_internalRow G home v _).mp (Finset.mem_sdiff.mp hm).1).2

inductive Kind | internal | exceptional | normal | deferredCross | mixed
  deriving DecidableEq

instance : Fintype Kind where
  elems := {.internal, .exceptional, .normal, .deferredCross, .mixed}
  complete := by intro x; cases x <;> simp

/-- Omission is a property of an entire original atom. -/
def kind : Shape V → Kind
  | .one x v y =>
      if spokeClass X home v x ≠ spokeClass X home v y then .mixed
      else if home x = home v then .internal
      else if x ∈ X then .exceptional else .normal
  | .two _ v w _ =>
      if home v = home w then .internal
      else if retainedCross G S X home v w then .normal else .deferredCross

@[simp] lemma internal_X_class (v x : V) (h : home x = home v) : spokeClass X home v x = 0 := by
  simp [spokeClass, h]

end StarWindowAtom
