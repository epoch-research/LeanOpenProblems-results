import Submission.Conull8
import Submission.AtlasDrawn8
/-! The stationary law assembled from an a.e. algebraic branch, with original
sample-world incidence, cap and source-frame interfaces (not surrogate chart tests). -/
namespace Erdos101.Stationary8.Chamber
open PrimaryType8 Stencil8 ActiveChart8 AtlasSpatial8 MeasureTheory SquareErgodic15 Set Filter Submodule PrimaryGeo12
open scoped Classical
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {A : FieldFamily Ω ι} {μ : Measure Ω}
  {B : ZAction μ} {C : Coordinates A Lattice} {P : Ω → Prop} (J : Chamber B C P) {T : Moves C B.run} (Z : J.Law T)
private local instance : ∀x : J.support.s, NumberField (E (J.support.coords C) x) := J.number
private local instance pOrder (w : Ω) : LinearOrder (F (A:=A) w) := (A.S w).order
private local instance pStrict (w : Ω) : IsStrictOrderedRing (F (A:=A) w) := (A.S w).strictOrdered

namespace Law

abbrev original (w : J.Sample Z.K Z.d) : Ω := w.val.val.val

/-- The initial event mask is literally the one seen by the terminal chart. -/
@[simp] theorem hot (w : J.Sample Z.K Z.d) (g : Lattice) : (model Z.atlas).hot w g ↔ original J Z w ∈ C.marked g := Iff.rfl

/-- No coercion of the positive intensity through an ambiguous renumbering of rows or events. -/
theorem true_positive : 0 < Z.ν {w | (model Z.atlas).hot w 0} := Z.pos

theorem good (w : J.Sample Z.K Z.d) : P (original J Z w) := J.valid w.val.val

theorem projection (g : Lattice) (w : J.Sample Z.K Z.d) : original J Z ((Z.action J).run g w) = B.run g (original J Z w) := rfl

/-- C.f. `AtlasRoot15.Rechart`: same occurrence and old/new matrix and unary orientation,
where occupancy is measured in the exposed model itself. -/
theorem rechart_data (g : Lattice) (w : J.Sample Z.K Z.d) :
    let w' := (Z.action J).run g w
    let D := model Z.atlas
    (∀x,D.hot w' x ↔ D.hot w (g+x)) ∧
      ∃ (F : (Matrix (Fin Z.d) (Fin Z.d) Z.K.1)ˣ) (s : Lattice → Fin 4 → Z.K.1ˣ), ∀ x i,
        D.q w (D.row w (g+x) i) = s x i • F.val.mulVec (D.q w' (D.row w' x i)) :=
  matrix_rechart Z.atlas (J.support.moves C T) J.conn (undo_shift J.support.action) g w

/-- Source-frame non-zeros, separation, genuine pair-span flags, and **all** line caps
on finite named subsets computed from this arithmetic chart. The caller supplies the
old *primary* finite drawings, and a row name indexing. Nothing is asserted about
spurious relations on an unfaithful projection of these chart columns. -/
theorem drawn (w : J.Sample Z.K Z.d) (real : FinitelyDrawn (primaryXY C (original J Z w)))
    {L : Type*} (name : TrueSlot C (original J Z w) → L) (onto : Function.Surjective name)
    (same : ∀a b, name a = name b ↔ primaryXY C (original J Z w) a = primaryXY C (original J Z w) b) :
    ∃ Q : L ↪ (Fin Z.d → Z.K.1), (∀ u, Q (name u) = Z.atlas.q u.raw w) ∧ (∀a,Q a ≠ 0) ∧
      (∀a b (s : Z.K.1),Q a = s • Q b → a = b) ∧ (∀z,Function.Injective (fun i => name (z,i))) ∧
      (∀ i j : Fin 4, i ≠ j → Function.Injective (fun z => (name (z,i),name (z,j)))) ∧
      (∀ z i j, i ≠ j → ∀ k, Q (name (z,k)) ∈ span Z.K.1 {Q (name (z,i)),Q (name (z,j))}) ∧
      ∀ S : Finset L, ∀ a ∈ S, ∀ b ∈ S, (S.filter fun l => Q l ∈ span Z.K.1 {Q a,Q b}).card ≤ 4 :=
  Z.atlas.drawn_rows w real name onto same

/-- An actual sample from the already assembled `Law`, not an extra stationarity
assumption or a change of sample space: genuine mixed-event rarity suffices for WGP. -/
theorem position (hmix : ∀ᵐ w ∂Z.ν, ∀ t : ℝ, 0 < t → ∀ᶠ R in atTop, ∀ S : Submodule Z.K.1 (Fin Z.d → Z.K.1), S ≠ ⊤ →
      ((((model Z.atlas).web w).mixedSet ((model Z.atlas).q w) S ((model Z.atlas).patch w R)).card : ℝ) ≤ t*(R:ℝ)^2) :
    ∀ᵐ w ∂Z.ν, ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ S : Submodule Z.K.1 (Fin Z.d → Z.K.1), S ≠ ⊤ →
      (((model Z.atlas).web w).incidence ((model Z.atlas).q w) S ((model Z.atlas).patch w R) : ℝ) ≤ ε*(R:ℝ)^2 := by
  let := Z.prob
  exact position_of_mixed Z.atlas (J.support.moves C T) J.conn (undo_shift J.support.action) (Z.action J) (fun _ _ => rfl) hmix

end Law
end
end Erdos101.Stationary8.Chamber
