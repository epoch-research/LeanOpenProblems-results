import Submission.FixedPalette26
import Submission.PairPrefix26
import Submission.GenericLensField104
import Submission.Fip25
import Submission.RectCircle25

/-!
# A fixed-palette blocked rectangle is impossible

The coefficient field of the row data is algebraically closed of characteristic zero.
The row split coordinates are individually injective. At an endpoint we require only
*joint* injectivity of its split coordinates on the window (only eventually). The two
roles may have different label types, different fixed bounds on their varying column
palettes, and different fixed bounds for the linear size of their windows.

`blocked_end_false` uses the actual speed identities, not a hypothesized classifier.
The geometry is precisely `RectCircle25.ThreeUnique` and the incidence and distinctness
in `TrueStar`. The separate construction of velocities and speed palettes from a given
curve or derivation is not needed here. No countability conditions on the field or rows.
-/

namespace Erdos104.FixedPalette26

open Filter ColGeneric25 RectCircle25

noncomputable section
variable {F I R B C L : Type*}

/-- Split coordinates of an actual jet (discarding the two velocity entries). -/
def point (p : Pin F) : F × F := (p.z, p.w)

/-- The radius-one equation, on both actual endpoints and the fixed rows. All pairs
in the coefficient field are possible centers, not only the chosen finite stars. -/
def splitUnit [Field F] (s : F × F) : Set (F × F) :=
  {p | (p.1 - s.1) * (p.2 - s.2) = 1}

/-- The underlying finite data in one endpoint role. The jet and palette assigned to
`(r,b)` are the same irrespective of the row or mark that chose label `b`. -/
structure Role (F I R L : Type*) where
  window : R → Finset L
  jet : R × L → Pin F
  palette : R × L → Finset F
  adj : I → R × L → Prop
  label : I → R → (F × F) → L

def Role.endpoint (e : Role F I R L) : Endpoint I R (F × F) (F × F) L where
  window := e.window
  adj := e.adj
  point x := point (e.jet x)
  label := e.label

variable [Field F] [CharZero F] [IsAlgClosed F]

/-- The hypotheses on one endpoint role. Both palette/value coordinates of the fixed
row are shared for all stages. There is *no* upper bound on `(A i).card` as `i` varies.
Window and palette caps and injectivity are required only eventually on `U`. -/
structure Role.Input (e : Role F I R L) (U : Ultrafilter R) (N : R → ℕ)
    (a : I → Pin F) (A : I → Finset F) (W M : ℕ) : Prop where
  upper : ∀ᶠ r in U, (e.window r).card ≤ W * N r
  injective : ∀ᶠ r in U, Set.InjOn (fun b => point (e.jet (r,b))) (e.window r)
  cap : ∀ᶠ r in U, ∀ b ∈ e.window r, (e.palette (r,b)).card ≤ M
  speed : ∀ i, ∀ᶠ r in U, ∀ b ∈ e.window r, e.adj i (r,b) →
    ActualSpeed (a i) (e.jet (r,b)) (A i) (e.palette (r,b))

variable {U : Ultrafilter R} {N : R → ℕ} {a : I → Pin F} {A : I → Finset F}

/-- Either the original f261 separate-coordinate hypotheses (on every window), or
joint pair injectivity only on the `U`-large windows. In the first case the generic
column is directly `ColGeneric25.exists_generic_of_prefixMany` with no new argument. -/
def WindowInj {M : ℕ} (U : Ultrafilter R) (window : R → Finset L) (X : Slot M → R × L → F) : Prop :=
  ((∀ r, Set.InjOn (fun b => X .z (r,b)) (window r)) ∧
    (∀ r, Set.InjOn (fun b => X .w (r,b)) (window r))) ∨
    (∀ᶠ r in U, Set.InjOn (fun b => (X .z (r,b), X .w (r,b))) (window r))

/-- Pre-enumerated interface for a client that already has `RectCircle25.Endpoint`
and `ColGeneric25.Row`; no conversion back to sets of possible speeds is required. -/
structure SlotInput (e : Endpoint I R (F × F) (F × F) L) (U : Ultrafilter R) (N : R → ℕ)
    (a : I → Pin F) (A : I → Finset F) {M : ℕ} (X : Slot M → R × L → F) (W : ℕ) : Prop where
  upper : ∀ᶠ r in U, (e.window r).card ≤ W * N r
  coords : ∀ x, e.point x = (X .z x, X .w x)
  injective : WindowInj U e.window X
  row : ∀ i, ∀ᶠ r in U, ∀ b ∈ e.window r, e.adj i (r,b) →
    Row (a i) (A i) (fun s => X s (r,b))

omit [CharZero F] [IsAlgClosed F] in
/-- Finset-palette data supply pre-enumerated column slots without recording a slot
choice for all rows or stages at once. -/
theorem Role.Input.toSlots {e : Role F I R L} {W M : ℕ} (g : e.Input U N a A W M) :
    SlotInput e.endpoint U N a A (paletteSlots M e.jet e.palette) W where
  upper := g.upper
  coords _ := rfl
  injective := Or.inr g.injective
  row i := (g.cap.and (g.speed i)).mono fun _ ⟨hc, hs⟩ b hb ha => row_of_actual (hc b hb) (hs b hb ha)

/-- The FIP choice of rows, the ultrafilter choice of actual columns, and f338 all
operate on the *same* optionally off-circle adjacency tests. A circle excluded on
these columns cannot be the circle provided by the field theorem. -/
theorem SlotInput.circle_of_dense {e : Endpoint I R (F × F) (F × F) L} {W M : ℕ}
    {X : Slot M → R × L → F} (g : SlotInput e U N a A X W)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (grow : Tendsto N U atTop) (T : Set I) (hT : T.Infinite) (ban : Option (F × F)) {d : ℕ}
    (hd : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ d * (e.neighbors splitUnit ban i r).card) :
    ∃ s, s ∉ ban ∧ (T ∩ rows (fun i => point (a i)) splitUnit s).Infinite := by
  classical
  let P := e.test splitUnit ban
  obtain ⟨f, hf, many⟩ := Fip25.exists_prefix_many T e.window P hT grow g.upper hd
  have trueRow (n : ℕ) : ∀ᶠ r in U, ∀ b ∈ e.window r, P (f n) (r,b) →
      Row (a (f n)) (A (f n)) (fun s => X s (r,b)) :=
    (g.row (f n)).mono fun _ hr b hb hp => hr b hb hp.1
  have pick : ∃ V : Ultrafilter (R × L), (∀ n : ℕ, ∀ᶠ x in V, P (f n) x) ∧
      (Transcendental F (coord V X .z) ∨ Transcendental F (coord V X .w)) ∧
      ∀ n : ℕ, Row (a (f n)) (A (f n)) (coord V X) := by
    rcases g.injective with ⟨hz, hw⟩ | hp
    · obtain ⟨V, support, real⟩ := exists_generic_of_prefixMany (X := X) e.window
        (fun n => P (f n)) many hz hw (a ∘ f) (A ∘ f) trueRow
      exact ⟨V, support.test, Or.inl real.z_trans, real.row⟩
    · obtain ⟨V, support, trans, actual⟩ := pairGeneric_of_prefixMany (X := X) e.window
        (fun n => P (f n)) many hp (a ∘ f) (A ∘ f) trueRow
      exact ⟨V, support.test, trans, actual⟩
  obtain ⟨V, htest, trans, actual⟩ := pick
  let v := coord V X
  obtain ⟨o, o', onGeneric, onRows⟩ := GenericLens.unitCircle_finitelyGenerated trans
    (fun n => (a (f n)).z) (fun n => (a (f n)).w)
    (az.comp f.injective) (aw.comp f.injective) (fun n => (actual n).isSquare)
  let on (t : F × F) :=
    (v .z - algebraMap F (generated V X) t.1) * (v .w - algebraMap F (generated V X) t.2) = 1
  refine classified_of_cofinite (ban := ban) (s := (o,o')) f.injective hf on onGeneric ?_ onRows
  intro t ht
  apply off_unit_of_eventually (X := X) t.1 t.2
  filter_upwards [htest 0] with x hx
  have ho := hx.2 t ht
  rw [g.coords] at ho
  exact ho

/-- The precise classifier premise in the pre-enumerated slot interface. -/
theorem SlotInput.classifies {e : Endpoint I R (F × F) (F × F) L} {W M : ℕ}
    {X : Slot M → R × L → F} (g : SlotInput e U N a A X W)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (grow : Tendsto N U atTop) : e.Classifies U N (fun i => point (a i)) splitUnit :=
  fun T ban hT _ _ _ hd => g.circle_of_dense az aw grow T hT ban hd

/-- Public hereditary extraction for actual Finset palettes. No preceding assumption
that all rows lie on the banned circle is needed. -/
theorem Role.Input.circle_of_dense {e : Role F I R L} {W M : ℕ} (g : e.Input U N a A W M)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (grow : Tendsto N U atTop) (T : Set I) (hT : T.Infinite) (ban : Option (F × F)) {d : ℕ}
    (hd : ∀ i ∈ T, ∀ᶠ r in U, N r ≤ d * (e.endpoint.neighbors splitUnit ban i r).card) :
    ∃ s, s ∉ ban ∧ (T ∩ rows (fun i => point (a i)) splitUnit s).Infinite :=
  g.toSlots.circle_of_dense az aw grow T hT ban hd

/-- The precise row-classifier hypothesis of `RectCircle25.no_rectangle`. -/
theorem Role.Input.classifies {e : Role F I R L} {W M : ℕ} (g : e.Input U N a A W M)
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (grow : Tendsto N U atTop) : e.endpoint.Classifies U N (fun i => point (a i)) splitUnit :=
  g.toSlots.classifies az aw grow

/-- Direct entry for pre-enumerated slots and `RectCircle25.Endpoint` (e.g. f202/f196
upstream). `Ab, Ac` need not be uniformly bounded or even the same row palette. -/
theorem slot_blocked_end_false [Infinite I] (b : Endpoint I R (F × F) (F × F) B)
    (c : Endpoint I R (F × F) (F × F) C) {Wb Wc Mb Mc K : ℕ} {Ab Ac : I → Finset F}
    {Xb : Slot Mb → R × B → F} {Xc : Slot Mc → R × C → F} (stars : I → R → Finset (F × F))
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (ib : SlotInput b U N a Ab Xb Wb) (ic : SlotInput c U N a Ac Xc Wc)
    (vb : b.Valid stars U) (vc : c.Valid stars U) (unique3 : ThreeUnique (splitUnit (F := F)))
    (proper : ∀ i, ∀ᶠ r in U, ∀ q ∈ stars i r,
      TrueStar splitUnit q (point (a i)) (b.atMark i r q) (c.atMark i r q))
    (grow : Tendsto N U atTop) (hK : 0 < K)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K * (stars i r).card) : False :=
  no_rectangle vb vc (ib.classifies az aw grow) (ic.classifies az aw grow)
    (fun _ _ h => az (congrArg Prod.fst h)) unique3 proper grow hK rich

/-- **Fixed-palette blocked-end theorem.** There are no such two endpoint streams with
a growing scale and a uniformly rich true-star count at each fixed row. Different
row palettes could be combined by finite union; here there is one fixed palette `A i`
per row. No upper bound on the count of exceptions in the field classifier is used. -/
theorem blocked_end_false [Infinite I] (b : Role F I R B) (c : Role F I R C)
    {Wb Wc Mb Mc K : ℕ} (stars : I → R → Finset (F × F))
    (az : Function.Injective (fun i => (a i).z)) (aw : Function.Injective (fun i => (a i).w))
    (ib : b.Input U N a A Wb Mb) (ic : c.Input U N a A Wc Mc)
    (vb : b.endpoint.Valid stars U) (vc : c.endpoint.Valid stars U)
    (unique3 : ThreeUnique (splitUnit (F := F)))
    (proper : ∀ i, ∀ᶠ r in U, ∀ q ∈ stars i r,
      TrueStar splitUnit q (point (a i)) (b.endpoint.atMark i r q) (c.endpoint.atMark i r q))
    (grow : Tendsto N U atTop) (hK : 0 < K)
    (rich : ∀ i, ∀ᶠ r in U, N r ≤ K * (stars i r).card) : False :=
  slot_blocked_end_false b.endpoint c.endpoint stars az aw ib.toSlots ic.toSlots vb vc
    unique3 proper grow hK rich

end
end Erdos104.FixedPalette26
