import Submission.E101.Bridge.LocalGeometry
import Submission.E101.Weld.ArithmeticCountable
import Submission.E101.Camera.BreadthFinite
import Submission.E101.Camera.BreadthChart

/-! # The literal full-list camera mark

Slots enumerate flags, not column values. The origin of each tile reads its
own actual display. The old canonical whole-wire flag is canonicalized in
the receiving lab *before* looking up its slot. -/
namespace E101.Bridge.Local
open Process Camera Weld Arithmetic Finset MeasureTheory Filter
open scoped Classical
noncomputable section
variable {k : Subfield ℝ} {m : ℕ}

def literal (U : Finset Flag) (q : Flag → V k m) : ListMark k m :=
  ⟨U.card,fun j => q (U.equivFin.symm j)⟩

def number (U : Finset Flag) (i : Flag) : ℕ := if h : i ∈ U then (U.equivFin ⟨i,h⟩).val else 0

theorem number_maps (U : Finset Flag) : Set.MapsTo (number U) U (range U.card) := by
  intro i hi; change i ∈ U at hi; apply mem_range.mpr; rw [number,dif_pos hi]; exact (U.equivFin _).isLt

theorem number_inj (U : Finset Flag) : Set.InjOn (number U) U := by
  intro i hi j hj eqn; change i ∈ U at hi; change j ∈ U at hj; simp only [number,dif_pos hi,dif_pos hj] at eqn
  exact congrArg Subtype.val (U.equivFin.injective (Fin.ext eqn))

theorem literal_read {U : Finset Flag} (q : Flag → V k m) {i : Flag} (hi : i ∈ U) :
    entry (literal U q) (number U i) = q i := by
  simp only [number,dif_pos hi,entry_at,literal,Equiv.symm_apply_apply]

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} [Countable k] (L : Law k μ gap X m)

def rootKey (A : ℝ) (s : ℕ) (z : Ω) := literal (strip (A*s) (X z)) (L.view z).q

theorem measurable_rootKey (A : ℝ) (s : ℕ) : @Measurable _ _ _ ⊤ (rootKey L A s) := by
  let _ : MeasurableSpace (ListMark k m) := ⊤
  let f (U : Finset Flag) (z : Ω) := literal U (L.view z).q
  have meas (U) : Measurable (f U) :=
    (measurable_of_countable (fun v : Fin U.card → V k m => (⟨U.card,v⟩ : ListMark k m))).comp
      (measurable_pi_lambda _ fun j => L.measurable_q (U.equivFin.symm j))
  have mf : Measurable (Function.uncurry f) := measurable_from_prod_countable_right meas
  exact mf.comp (((measurable_strip _).comp L.drawing.measurable).prodMk measurable_id)

theorem measurable_fiber (A : ℝ) (s : ℕ) (t : ListMark k m) : MeasurableSet {z | rootKey L A s z = t} :=
  (measurable_rootKey L A s) (t := {t}) trivial

/-- A proper slice tests slots *with multiplicity*. `floor(εs)` is a
natural upper bound, with no need to round the tolerance up. -/
theorem rootKey_cap {A ε : ℝ} {s : ℕ} (hs : 0 < s) {z : Ω}
    (clear : z ∉ Breadth.Heavy (Breadth.ofChart L) univ ((A+1)*s) (ε*s) (m-1)) :
    Residue.HyperplaneCap k (range (rootKey L A s z).1) (entry (rootKey L A s z)) ⌊ε*s⌋₊ := by
  let U := strip (A*s) (X z); let q := (L.view z).q
  have cap : Residue.HyperplaneCap k U q ⌊ε*s⌋₊ := by
    intro f hf
    apply Nat.le_floor; apply le_of_lt; apply lt_of_not_ge; intro many
    apply clear; apply (Breadth.heavy_iff_covector _ (by have := L.two_le; omega) ..).mpr
    refine ⟨f,hf,_,many,fun i hi => ?_⟩
    obtain ⟨hi,zero⟩ := (@Finset.mem_filter Flag (fun i => f (q i) = 0) (fun _ => Classical.propDecidable _) U i).mp hi
    obtain ⟨rep,small⟩ := of_mem_collect (S := {i : Flag | isRep (X z) i ∧ |(X z).off i| ≤ A*s}) hi
    exact ⟨rep,by linarith only [small,(show (0:ℝ) < s from Nat.cast_pos.mpr hs)],mem_univ _,zero⟩
  let pick (n : ℕ) : Flag := if h : n < U.card then U.equivFin.symm ⟨n,h⟩ else default
  apply template_cap cap _ pick _ _ (LinearEquiv.refl k _) _
  · intro n hn; have h : n < U.card := mem_range.mp hn; change pick n ∈ U; simpa only [pick,dif_pos h] using (U.equivFin.symm ⟨n,h⟩).property
  · intro i hi j hj eqn; have h : i < U.card := mem_range.mp hi; have h' : j < U.card := mem_range.mp hj
    simp only [pick,dif_pos h,dif_pos h'] at eqn
    exact congrArg Fin.val (U.equivFin.symm.injective (Subtype.ext eqn))
  · intro n hn; have h : n < U.card := mem_range.mp hn
    refine ⟨1,?_⟩; rw [one_smul,LinearEquiv.refl_apply]; change q (pick n) = entry (literal U q) n
    simp only [pick,dif_pos h]; exact (entry_at (literal U q) ⟨n,h⟩).symm

def key (A : ℝ) (s : ℕ) (z : Ω) (u : Weld.Tile) := rootKey L A s (corner s u +ᵥ z)

def num (X : Ω → Code) (A : ℝ) (s : ℕ) (z : Ω) (u : Weld.Tile) (i : Flag) :=
  number (strip (A*s) (X (corner s u +ᵥ z))) (receive (corner s u) (X z) i)

def frame (s : ℕ) (z : Ω) (u : Weld.Tile) : GLab k m := (L.lift (corner s u) z)⁻¹

variable [MeasurableConstVAdd Cell Ω]

/-- The column in the translated literal template is the actual display
reading; its image in the root display uses the **one inverse lift** for
the tile, not a matrix chosen after seeing the wire. -/
theorem chart_tiles (A : ℝ) (s : ℕ) : ∀ᵐ z ∂μ, ∀ u : Weld.Tile,
    Set.BijOn (num X A s z u) (wires A s u (X z)) (range (key L A s z u).1) ∧
    (∀ i ∈ wires A s u (X z), entry (key L A s z u) (num X A s z u i) =
      (L.view (corner s u +ᵥ z)).q (receive (corner s u) (X z) i)) ∧
    ∀ i ∈ wires A s u (X z), ∃ c : k, c ≠ 0 ∧ (L.view z).q i =
      c • (frame L s z u : Matrix (Fin m) (Fin m) k).mulVec (entry (key L A s z u) (num X A s z u i)) := by
  let _ := (Stationary.pairInvariant_iff_z2 μ).mp L.drawing.erg.toPairInvariant
  apply ae_all_iff.mpr; intro u; let g := corner s u
  filter_upwards [L.drawing.valid,L.drawing.locallyFinite,L.drawing.equivariant g,L.geometry,L.motion,
    (measurePreserving_vadd g μ).quasiMeasurePreserving.tendsto_ae L.drawing.locallyFinite] with z v loc eqn geom motion newLoc
  let U := strip (A*s) (X (g +ᵥ z))
  have re : Set.BijOn (receive g (X z)) (wires A s u (X z)) U := by dsimp [U]; rw [eqn]; exact strip_receive v.nameLaw loc u (eqn ▸ newLoc)
  have rn : Set.BijOn (number U) U (range U.card) := by
    refine ⟨number_maps _,number_inj _,fun n hn => ?_⟩
    let j : Fin U.card := ⟨n,mem_range.mp hn⟩; let i := U.equivFin.symm j
    refine ⟨i,i.property,?_⟩; rw [number,dif_pos i.property]; exact congrArg Fin.val (U.equivFin.apply_symm_apply j)
  have read (i) (hi : i ∈ wires A s u (X z)) : entry (key L A s z u) (num X A s z u i) =
      (L.view (g +ᵥ z)).q (receive g (X z) i) := literal_read (L.view (g +ᵥ z)).q (re.mapsTo hi)
  refine ⟨rn.comp re,read,?_⟩; intro i hi
  have rep := ((mem_wires loc _ _ _ _).mp hi).1
  let j : Process.Rep (X z) := ⟨i,rep⟩
  let e := v.nameLaw.shiftRepEquiv g
  have same := v.nameLaw.shiftRepEquiv_same g (e.symm j)
  change (X z).same (Code.moveFlag g (receive g (X z) i)) (e (e.symm j)) = true at same
  rw [Equiv.apply_symm_apply] at same
  obtain ⟨c,hc⟩ := (motion g).choose_spec.2.rays (receive g (X z) i)
  rw [geom.named same] at hc
  refine ⟨(c⁻¹:kˣ),c⁻¹.ne_zero,?_⟩
  rw [read i hi,hc]
  change (L.view z).q i = ((c⁻¹ : kˣ) : k) • glEquiv (L.lift g z)⁻¹ ((c:k) • (L.lift g z • (L.view z).q i))
  rw [map_smul,gl_apply,inv_smul_smul,smul_smul]; simp

end
end E101.Bridge.Local
