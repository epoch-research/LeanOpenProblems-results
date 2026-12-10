import Submission.PivotGrid

/-! # Rooted bipartite patterns and clean realizations in the polynomial host

`false` means left, `true` means right. Both sides use the same index set `Axis` for
coordinates, but are **different vertex classes**. The polynomial sees the whole left
vertex and the right vertex's first `b-a` coordinates; its `a` outputs complete the right
vertex. `IsPacking` is stated using only within-petal injections, disjoint interiors, and
incidences. In particular interpolation inputs are *not* assumed distinct.
-/

namespace PowerAlgebra

open scoped Classical

abbrev Label (r a : ℕ) := Fin r ⊕ Fin a

/-- Root labels are `.inl`, interior labels are `.inr`. Edges are enumerated without
multiplicity; each has at least one interior endpoint. Isolates are allowed. -/
structure Pattern (r a b : ℕ) where
  side : Label r a → Bool
  left : Fin b → Label r a
  right : Fin b → Label r a
  left_side : ∀ e, side (left e) = false
  right_side : ∀ e, side (right e) = true
  simple : Function.Injective (fun e => (left e, right e))
  root_independent : ∀ e, (∃ n, left e = .inr n) ∨ (∃ n, right e = .inr n)

variable {r a b t : ℕ}

def Pattern.flip (P : Pattern r a b) : Pattern r a b where
  side v := !(P.side v)
  left := P.right
  right := P.left
  left_side e := by simp [P.right_side]
  right_side e := by simp [P.left_side]
  simple := fun _ _ h => P.simple (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
  root_independent e := (P.root_independent e).symm

/-- The two orientations that will be avoided by one and the same host. -/
def Pattern.orient (P : Pattern r a b) : Bool → Pattern r a b
  | false => P
  | true => P.flip

abbrev Axis (a b : ℕ) := Fin (b-a) ⊕ Fin a
abbrev Input (a b : ℕ) := Axis a b ⊕ Fin (b-a)
abbrev Vec (a b : ℕ) (K : Type) := Axis a b → K

@[simp] theorem card_axis (hab : a ≤ b) : Fintype.card (Axis a b) = b := by
  simp [Axis, Nat.sub_add_cancel hab]

/-- Number of probes is fixed independently of the packing size and the field size. -/
abbrev probes (r b : ℕ) := r*b + 2
abbrev boxDegree (r b : ℕ) := probes r b * b - 1
abbrev Coeff (r a b : ℕ) (K : Type) := Fin a × Box (Input a b) (boxDegree r b) → K

/-- Input determined by a potential left and right endpoint. -/
def edgeInput {K : Type} (x y : Vec a b K) : Input a b → K :=
  Sum.elim x (fun j => y (.inl j))

/-- Polynomial outputs equal the last `a` coordinates of the right endpoint. -/
def Incidence {K : Type} [CommSemiring K] (c : Coeff r a b K) (x y : Vec a b K) : Prop :=
  ∀ o, boxEval c (edgeInput x y) o = y (.inr o)

/-- Petals have shared roots by construction. No disjointness is imposed on their scalar
coordinates (not even on whole coordinate vectors of vertices on opposite sides). -/
structure Petals (r a b t : ℕ) (K : Type) where
  root : Fin r → Vec a b K
  inner : Fin t → Fin a → Vec a b K

variable {K : Type}

def Petals.vertex (X : Petals r a b t K) (i : Fin t) : Label r a → Vec a b K :=
  Sum.elim X.root (X.inner i)

/-- This is a labeled, not necessarily induced, realization of a clean power. Distinct
petals can, and do, share their roots. The side tags are essential in both inequalities. -/
structure IsPacking [CommSemiring K] (P : Pattern r a b) (c : Coeff r a b K)
    (X : Petals r a b t K) : Prop where
  inj : ∀ i, Function.Injective (fun v => (P.side v, X.vertex i v))
  disjoint : ∀ i j, i ≠ j → ∀ n m : Fin a,
    (P.side (.inr n), X.inner i n) ≠ (P.side (.inr m), X.inner j m)
  incident : ∀ i e, Incidence c (X.vertex i (P.left e)) (X.vertex i (P.right e))

/-- The abstract containment predicate. -/
def HasPower [CommSemiring K] (P : Pattern r a b) (c : Coeff r a b K) (t : ℕ) : Prop :=
  ∃ X : Petals r a b t K, IsPacking P c X

/-- Formal vertex labels of the whole clean power. -/
abbrev PowerLabel (r a s : ℕ) := Fin r ⊕ (Fin s × Fin a)

def liftLabel (i : Fin t) : Label r a → PowerLabel r a t :=
  Sum.map id (Prod.mk i)

private def forgetPetal : PowerLabel r a t → Label r a :=
  Sum.map id Prod.snd

private theorem forget_lift (i : Fin t) (v : Label r a) : forgetPetal (liftLabel i v) = v := by
  cases v <;> rfl

/-- Root independence is exactly what prevents a formal edge recurring in two petals. -/
theorem Pattern.distinct_rows (P : Pattern r a b) : Function.Injective
    (fun p : Fin t × Fin b => (liftLabel p.1 (P.left p.2), liftLabel p.1 (P.right p.2))) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hl : liftLabel i (P.left e) = liftLabel j (P.left f) := congrArg Prod.fst h
  have hr : liftLabel i (P.right e) = liftLabel j (P.right f) := congrArg Prod.snd h
  have hef : e = f := P.simple (Prod.ext (by simpa only [forget_lift] using congrArg forgetPetal hl)
    (by simpa only [forget_lift] using congrArg forgetPetal hr))
  subst f
  refine Prod.ext ?_ rfl
  change i = j
  rcases P.root_independent e with ⟨u,hu⟩ | ⟨u,hu⟩
  · rw [hu] at hl
    exact congrArg (Prod.fst : Fin t × Fin a → Fin t) (Sum.inr.inj hl)
  · rw [hu] at hr
    exact congrArg (Prod.fst : Fin t × Fin a → Fin t) (Sum.inr.inj hr)

def Petals.onLabel (X : Petals r a b t K) : PowerLabel r a t → Vec a b K :=
  Sum.elim X.root (fun p => X.inner p.1 p.2)

theorem Petals.onLabel_lift (X : Petals r a b t K) (i : Fin t) (v : Label r a) :
    X.onLabel (liftLabel i v) = X.vertex i v := by cases v <;> rfl

def Petals.select {s : ℕ} (X : Petals r a b t K) (f : Fin s → Fin t) : Petals r a b s K :=
  ⟨X.root, fun i => X.inner (f i)⟩

variable [CommSemiring K] {P : Pattern r a b} {c : Coeff r a b K} {X : Petals r a b t K}

theorem IsPacking.select {s : ℕ} (p : IsPacking P c X) (f : Fin s ↪ Fin t) :
    IsPacking P c (X.select f) where
  inj i := p.inj (f i)
  disjoint i j hij := p.disjoint (f i) (f j) (fun h => hij (f.injective h))
  incident i := p.incident (f i)

private theorem IsPacking.eq_labels (p : IsPacking P c X) {i j : Fin t} {v w : Label r a}
    (h : (P.side v, X.vertex i v) = (P.side w, X.vertex j w)) :
    liftLabel i v = liftLabel j w := by
  by_cases hij : i = j
  · subst j; rw [p.inj i h]
  · cases v with
    | inl u =>
      have he : Sum.inl u = w := p.inj j h
      subst w; rfl
    | inr n =>
      cases w with
      | inl u =>
        have he : (Sum.inr n : Label r a) = Sum.inl u := p.inj i h
        contradiction
      | inr m => exact (p.disjoint i j hij n m h).elim

/-- Equality of interpolation inputs forces equality of the whole right endpoints by the
polynomial incidence rule (this matters for edges with a common left endpoint). Then
injectivity on each petal and disjoint interiors suffice. -/
theorem IsPacking.inputs_injective (p : IsPacking P c X) : Function.Injective
    (fun e : Fin t × Fin b => edgeInput (X.vertex e.1 (P.left e.2))
      (X.vertex e.1 (P.right e.2))) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ h
  have hx : X.vertex i (P.left e) = X.vertex j (P.left f) := funext fun d => congrFun h (.inl d)
  have hy : X.vertex i (P.right e) = X.vertex j (P.right f) := by
    funext d
    cases d with
    | inl u => exact congrFun h (.inr u)
    | inr o =>
      exact ((p.incident i e o).symm.trans (congrArg (fun x => boxEval c x o) h)).trans
        (p.incident j f o)
  apply P.distinct_rows
  exact Prod.ext (p.eq_labels (Prod.ext ((P.left_side e).trans (P.left_side f).symm) hx))
    (p.eq_labels (Prod.ext ((P.right_side e).trans (P.right_side f).symm) hy))

/-- A single interior role already distinguishes all petals of a packing. -/
theorem IsPacking.inner_injective (p : IsPacking P c X) (n : Fin a) :
    Function.Injective (fun i => X.inner i n) := by
  intro i j h
  by_contra hij
  exact p.disjoint i j hij n n (Prod.ext rfl h)

/-! ## The actual finite host and its counts -/

abbrev Host (a b : ℕ) (K : Type) :=
  (Vec a b K) ⊕ ((Fin (b-a) → K) × (Fin a → K))

noncomputable def hostGraph (c : Coeff r a b K) : SimpleGraph (Host a b K) :=
  TreePowerChart.functionGraph (fun x u => boxEval c (Sum.elim x u))

/-- Bridge from the tagged-vector incidence relation to the `SimpleGraph` host. -/
theorem hostGraph_cross (c : Coeff r a b K) (x y : Vec a b K) :
    (hostGraph c).Adj (.inl x) (.inr (fun u => y (.inl u), fun o => y (.inr o))) ↔
      Incidence c x y := by
  rw [hostGraph, TreePowerChart.functionGraph_cross_adj]
  exact ⟨fun h o => (congrFun h o).symm, fun h => funext fun o => (h o).symm⟩

/-- Decode actual host vertices to side-tagged coordinate vectors, without identifying
vectors across the two sides. -/
def hostCoords : Host a b K ≃ Bool × Vec a b K where
  toFun := Sum.elim (fun x => (false,x)) (fun y => (true, Sum.elim y.1 y.2))
  invFun p := match p.1 with
    | false => .inl p.2
    | true => .inr (fun u => p.2 (.inl u), fun o => p.2 (.inr o))
  left_inv := by rintro (x | ⟨u,y⟩) <;> rfl
  right_inv := by
    rintro ⟨s,v⟩
    cases s with
    | false => rfl
    | true =>
      refine Prod.ext ?_ ?_
      · rfl
      funext h; cases h <;> rfl

/-- Graph packaging interface: an injective assignment of formal power vertices to actual
host vertices needs only the side alignment and the edge homomorphism law to contradict
`¬ HasPower`. No assertion about arbitrary embeddings of disconnected patterns being aligned
is required. For the other orientation, use `P.flip` for `P`. -/
theorem hasPower_of_aligned_injection (P : Pattern r a b) (c : Coeff r a b K)
    (f : PowerLabel r a t ↪ Host a b K)
    (hs : ∀ i v, (hostCoords (f (liftLabel i v))).1 = P.side v)
    (he : ∀ i e, (hostGraph c).Adj (f (liftLabel i (P.left e))) (f (liftLabel i (P.right e)))) :
    HasPower P c t := by
  let X : Petals r a b t K :=
    ⟨fun u => (hostCoords (f (.inl u))).2, fun i n => (hostCoords (f (.inr (i,n)))).2⟩
  have hv (i : Fin t) (v : Label r a) : X.vertex i v = (hostCoords (f (liftLabel i v))).2 := by
    cases v <;> rfl
  have htag (i : Fin t) (v : Label r a) :
      (P.side v, X.vertex i v) = hostCoords (f (liftLabel i v)) := Prod.ext (hs i v).symm (hv i v)
  have recover {i j : Fin t} {v w : Label r a}
      (h : (P.side v, X.vertex i v) = (P.side w, X.vertex j w)) : liftLabel i v = liftLabel j w :=
    f.injective (hostCoords.injective ((htag i v).symm.trans (h.trans (htag j w))))
  refine ⟨X, ⟨?_,?_,?_⟩⟩
  · intro i v w h
    simpa only [forget_lift] using congrArg forgetPetal (recover h)
  · intro i j hij n m h
    have hl : liftLabel i (.inr n) = liftLabel j (.inr m) := recover h
    exact hij (congrArg (Prod.fst : Fin t × Fin a → Fin t) (Sum.inr.inj hl))
  · intro i e
    have enc (v : Label r a) : f (liftLabel i v) = hostCoords.symm (P.side v, X.vertex i v) :=
      (hostCoords.symm_apply_eq.mpr (htag i v)).symm
    have h := he i e
    rw [enc (P.left e), enc (P.right e), P.left_side, P.right_side] at h
    exact (hostGraph_cross c _ _).mp h

/-- Every coefficient array gives exactly the same vertex and edge counts. -/
theorem host_size [Fintype K] (hab : a ≤ b) (c : Coeff r a b K) :
    Fintype.card (Host a b K) = 2 * (Fintype.card K)^b ∧
    (hostGraph c).edgeFinset.card = (Fintype.card K)^(2*b-a) := by
  rw [hostGraph, TreePowerChart.functionGraph_edges]
  simp only [Host, Vec, Fintype.card_sum, Fintype.card_fun, Fintype.card_prod, card_axis hab,
    Fintype.card_fin, ← pow_add, Nat.sub_add_cancel hab, two_mul]
  constructor
  · trivial
  · congr 1; omega

#print axioms IsPacking.inputs_injective
#print axioms hasPower_of_aligned_injection
#print axioms host_size

end PowerAlgebra
