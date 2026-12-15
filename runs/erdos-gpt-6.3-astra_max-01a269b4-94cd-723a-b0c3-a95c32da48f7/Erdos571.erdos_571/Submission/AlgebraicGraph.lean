import Submission.Tile
import Submission.Independent
import Submission.Interpolation

/-!
# Polynomial graphs

Vertices have one coordinate per edge of the tile. There is one polynomial
per free vertex. All directed pairs taking a common vector of values give
edges (discard the diagonal and forget the orientation).

The crucial obstruction to a large power is a dimension count. Given `s`
copies, the points of evaluation (one for each edge) are all distinct. The
interpolation lemma can therefore encode `a*b*s` auxiliary scalars inside
the polynomial coefficients, where `a,b` count free vertices and edges.
This exactly compensates the cost of the `a*s` new vertices with `b`
coordinates each. The remaining cost of the roots and the value vector is
independent of `s`.
-/

namespace Erdos571
open Finset SimpleGraph Function AlgebraicIndependent Generic
open scoped Classical
noncomputable section

namespace Tile

variable (P : Tile)

/-- More copies than the combined number of root coordinates and prescribed values. -/
def samples := Fintype.card P.R * P.b + P.a + 1

abbrev Point (E : Type) := P.E → E
abbrev Input := P.E ⊕ P.E
abbrev Rows := P.Edge P.samples
abbrev Coeff := P.F × Word P.Input P.Rows
abbrev Extra := P.F × P.Rows
abbrev Params := P.Coeff ⊕ P.Extra
abbrev Code := P.Coeff ⊕ (P.F ⊕ (P.Vert P.samples × P.E))

lemma code_lt : Fintype.card P.Code < Fintype.card P.Params + P.samples := by
  simp only [Code,Params,Extra,Rows,Edge,Vert,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  unfold samples a b
  ring_nf
  omega

variable {E : Type} [Field E]

def value (c : P.Params → E) (x y : P.Point E) : P.F → E :=
  evaluate (J := P.Rows) (c ∘ Sum.inl) (Sum.elim x y)

/-- The simple graph supported on one level of the polynomial map. -/
def level (c : P.Params → E) (d : P.F → E) : SimpleGraph (P.Point E) where
  Adj x y := x ≠ y ∧ (P.value c x y = d ∨ P.value c y x = d)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma same_ends {V : Type} {x y a b u v : V}
    (h : Same x y a b) (g : Same x y u v) : Same a b u v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Same]

/-- Orient each edge of the copies to obtain distinct inputs to `evaluate`. -/
lemma orient (c : P.Params → E) (d : P.F → E) (f : P.Vert P.samples → P.Point E)
    (hf : Injective f)
    (had : ∀ j, (P.level c d).Adj (f (P.src j)) (f (P.dst j))) :
    ∃ v : P.Rows → P.Input → E, Injective v ∧
      (∀ j h, evaluate (c ∘ Sum.inl) (v j) h = d h) ∧
      ∀ j i, ∃ z r, v j i = f z r := by
  have pick (e : P.Rows) : ∃ x y, Same x y (P.src e) (P.dst e) ∧ P.value c (f x) (f y) = d := by
    rcases (had e).2 with h|h
    · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨_,_,Or.inr ⟨rfl,rfl⟩,h⟩
  choose x y xy hv using pick
  refine ⟨fun j => Sum.elim (f (x j)) (f (y j)),?_,fun j h => congrFun (hv j) h,?_⟩
  · intro j k e
    have he : x j = x k := hf (funext fun i => congrFun e (.inl i))
    have hd : y j = y k := hf (funext fun i => congrFun e (.inr i))
    have hj := xy j
    rw [he,hd] at hj
    exact P.edge_uniq j k (same_ends hj (xy k))
  · rintro j (i|i)
    · exact ⟨x j,i,rfl⟩
    · exact ⟨y j,i,rfl⟩

/-- No family of copies can supply enough additional independent coordinates
when the coefficients and the auxiliary scalars are already generic. -/
theorem incompressible {K : Type} [Field K] [Algebra K E]
    (c : P.Params → E) (d : P.F → E) (f : P.Vert P.samples → P.Point E)
    (hf : Injective f) (had : ∀ j, (P.level c d).Adj (f (P.src j)) (f (P.dst j)))
    {u : Finset E} (hi : (matroid K E).Indep ↑u)
    (hu : #u = Fintype.card P.Params + P.samples)
    (hm : ∀ x ∈ u, (∃ i, x = c i) ∨ ∃ z r, x = f z r) : False := by
  obtain ⟨v,hv,hev,hmem⟩ := P.orient c d f hf had
  obtain ⟨c',recover⟩ := Generic.encode K hv (c ∘ Sum.inl) d (c ∘ Sum.inr) hev
  let g : P.Code → E := Sum.elim c' (Sum.elim d fun z => f z.1 z.2)
  let A := IntermediateField.adjoin K (Set.range g)
  have has (i : P.Code) : g i ∈ A := IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
  have point (z) (r) : f z r ∈ A := has (.inr (.inr (z,r)))
  obtain ⟨hc,hw⟩ := recover A (by
      intro j i
      obtain ⟨z,r,h⟩ := hmem j i
      rw [h]; exact point _ _)
    (fun h => has (.inr (.inl h))) (fun w => has (.inl w))
  have contained (x) (hx : x ∈ u) : x ∈ A := by
    rcases hm x hx with ⟨i|i,rfl⟩|⟨z,r,rfl⟩
    · exact hc i
    · exact hw i
    · exact point z r
  have := no_compression g hi contained
  rw [hu] at this
  exact (not_lt_of_ge this) P.code_lt

end Tile
end
end Erdos571
