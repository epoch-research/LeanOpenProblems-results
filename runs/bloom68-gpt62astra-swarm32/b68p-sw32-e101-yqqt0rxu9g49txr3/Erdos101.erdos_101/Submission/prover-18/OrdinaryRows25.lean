import Submission.WindowEventRows25
import Submission.WindowModelRows25
import Submission.OrdinaryRosterAPI29

/-! # Borel tangent selection interface on the ordinary roster

The selected array and all row tests use *total natural names*. Geometric proofs
use only the actual active subtypes of `OrdinaryModel`, via exact finset maps.
No stochastic selection of a hypothetical nonmodel global tangent is needed.
-/

namespace Erdos101.OrdinaryRows25

open Erdos101.Ordinary29 Erdos101.WindowGeom25 Erdos101.WindowClip25 Erdos101.ModelResidual
open MeasureTheory
noncomputable section

variable {Ω Γ J : Type*} [MeasurableSpace Ω]

abbrev Test (J : Type*) := EventRows25.Test ℕ ⊕ ModelRows25.Test J

/-- A single row list for all named event tests AND all coordinate model tests. -/
def row (D : Layout Ω) (W : Ω → Finset ℕ) (q : Ω → ℕ → J → ℝ) (R : Ω → ℝ) :
    Test J → Ω → ℕ → ℝ × ℝ := Sum.elim
  (EventRows25.rowRead W D.m (fun x e => (D.pos x e).1) D.edge (fun x e => e ∈ D.event x) R)
  (ModelRows25.rowRead W D.m D.b q R)

theorem measurable_row (D : Layout Ω) {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ}
    (hW : Measurable W) (hq : ∀ i j, Measurable (fun x => q x i j)) (hR : Measurable R)
    (e : Test J) (i : ℕ) : Measurable (fun x => row D W q R e x i) := by
  rcases e with e | e
  · exact EventRows25.measurable_rowRead hW D.hm (fun e => (D.hpos e).fst) D.hedge D.hevent hR e i
  · exact ModelRows25.measurable_rowRead hW D.hm D.hb hq hR e i

def Fits (D : Layout Ω) (W : Ω → Finset ℕ) (q : Ω → ℕ → J → ℝ) (R : Ω → ℝ) (x : Ω) (z : ℕ → ℝ × ℝ) :=
  ∀ t : Test J, ∑ i ∈ W x, ((z i).1*(row D W q R t x i).1+(z i).2*(row D W q R t x i).2) = 0

theorem measurableSet_fits [Countable J] (D : Layout Ω) {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ}
    (hW : Measurable W) (hq : ∀ i j, Measurable (fun x => q x i j)) (hR : Measurable R) :
    MeasurableSet {p : Ω × (ℕ → ℝ × ℝ) | Fits D W q R p.1 p.2} :=
  ModelRows25.measurableSet_rowFit hW (measurable_row D hW hq hR)

variable [AddGroup Γ] [MeasurableSpace Γ] [StandardBorelSpace Ω] [AddAction Γ Ω]
variable {v : Γ →+ Plane} {P : Measure Ω} [IsProbabilityMeasure P] (O : OrdinaryModel v P)

/-- The label/event names in the incidence geometry are ONLY genuine names. -/
def geometry (x : Ω) : Geometry (O.layout.line x) (O.layout.event x) where
  slot i := O.layout.slot x i
  m i := O.layout.m x i
  b i := O.layout.b x i
  time e := (O.layout.pos x e).1
  y e := (O.layout.pos x e).2
  lab := (O.layout.sample x).edge
  slot_lab e k := O.types x e e.property k
  meet e k := by simpa only [OnLine,Layout.sample,add_comm] using O.meet x e e.property k

theorem geometry_gap (x : Ω) : (geometry O x).Gap O.Δ :=
  fun {i j} h => O.gap x i i.property j j.property h

theorem geometry_spread (x : Ω) : (geometry O x).Spread (2*|O.M|) :=
  spread_of_abs_le _ (fun i => (O.bound x i i.property).trans (le_abs_self _))

theorem geometry_position (x : Ω) : Function.Injective fun e => ((geometry O x).time e,(geometry O x).y e) :=
  fun e f h => Subtype.ext (O.distinct_sites x e.property f.property h)

theorem distinct_slopes (x : Ω) (e : ℕ) (he : e ∈ O.layout.event x) :
    Function.Injective (fun j => O.layout.m x (O.layout.edge x e j)) := by
  intro j k h
  have hh {r s : Fin 4} (h : r < s) : O.Δ ≤ O.layout.m x (O.layout.edge x e s) - O.layout.m x (O.layout.edge x e r) :=
    O.gap x _ (O.layout.live _ _ he _) _ (O.layout.live _ _ he _) (by simpa [O.types x e he] using h)
  rcases lt_trichotomy j k with hj|hjk|hk
  · linarith only [hh hj,h,O.gap_pos]
  · exact hjk
  · linarith only [hh hk,h,O.gap_pos]

/-- The name-level constraints denoted by `Fits` without the row syntax. -/
theorem fits_iff {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ} (x : Ω) (z : ℕ → ℝ × ℝ) :
    Fits O.layout W q R x z ↔
      (∀ e, e ∈ O.layout.event x → ∃ A B : ℝ, ∀ j, O.layout.edge x e j ∈ W x →
        (O.layout.pos x e).1/R x * (z (O.layout.edge x e j)).1 + (z (O.layout.edge x e j)).2 =
        A+B*O.layout.m x (O.layout.edge x e j)) ∧
      ModelRows25.RowsZero (W x) z (O.layout.m x) (O.layout.b x) (q x) (R x) := by
  unfold Fits
  rw [Sum.forall]
  exact and_congr (EventRows25.rowRead_iff_affine W O.layout.m (fun x e => (O.layout.pos x e).1)
    O.layout.edge (fun x e => e ∈ O.layout.event x) R z x (distinct_slopes O x))
    (ModelRows25.rowRead_iff_rowsZero W O.layout.m O.layout.b q R z x)

/-- Convert the geometric strip roster on active subtypes into an exact raw-name roster. -/
def names {x : Ω} (S : Finset (O.layout.line x)) : Finset ℕ :=
  S.map (Function.Embedding.subtype _)

@[simp] theorem coe_mem_names {x : Ω} {S : Finset (O.layout.line x)} (i : O.layout.line x) :
    (i.val ∈ names O S) ↔ i ∈ S := Finset.mem_map' _

theorem mem_names {x : Ω} {S : Finset (O.layout.line x)} {i : ℕ} (hi : i ∈ names O S) : i ∈ O.layout.line x := by
  obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
  exact j.property

theorem energy_names {x : Ω} {S : Finset (O.layout.line x)} (z : ℕ → ℝ × ℝ) :
    ∑ i ∈ names O S, ((z i).1^2+(z i).2^2) = ∑ j ∈ S, ((z j).1^2+(z j).2^2) := by
  simp [names]

/-- Exact translation of the one true combined row system to the geometric
fit on the active roster, including labels on incompletely retained events. -/
theorem fits_iff_active {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ} {x : Ω}
    {S : Finset (O.layout.line x)} (hn : W x = names O S) (z : ℕ → ℝ × ℝ) :
    Fits O.layout W q R x z ↔
      ScaledFlex (geometry O x) S (R x) (z ∘ Subtype.val) ∧
      ModelRows25.RowsZero S (z ∘ Subtype.val) (O.layout.m x ∘ Subtype.val)
        (O.layout.b x ∘ Subtype.val) (q x ∘ Subtype.val) (R x) := by
  rw [fits_iff,hn]
  refine and_congr ?_ (ModelRows25.rowsZero_map _ S z _ _ _ _)
  constructor
  · intro h e
    obtain ⟨A,B,H⟩ := h e e.property
    exact ⟨A,B,fun j hj => H j ((coe_mem_names O _).2 hj)⟩
  · intro h e he
    obtain ⟨A,B,H⟩ := h ⟨e,he⟩
    exact ⟨A,B,fun j hj => H j ((coe_mem_names O _).1 hj)⟩

/-- Given any raw-name selector solving the Borel row system, normalized
energy automatically gives a uniform pointwise bound on its retained entries. -/
theorem bound_fit {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} {R : Ω → ℝ} {x : Ω}
    {z : ℕ → ℝ × ℝ} {a C ρ : ℝ} (S : Strip (geometry O x) (R x) a C ρ) (hn : W x = names O S.keep)
    (hf : Fits O.layout W q R x z) (hen : ∑ i ∈ W x, ((z i).1^2+(z i).2^2) ≤ R x)
    (hR : 0 < R x) (ha : 0 < a) (hC : 0 ≤ C) (hρ : 0 < ρ) (hsmall : 4*a*(2*|O.M|) ≤ 1) :
    ∀ i ∈ W x, weight z i ≤ coordBound a O.Δ (2*|O.M|) C ρ := by
  have he := (fits_iff_active O hn z).1 hf
  rw [hn,energy_names] at hen
  have hb := coordinate_bound (geometry O x) hR ha O.gap_pos (by positivity : (0:ℝ) ≤ 2*|O.M|) hC hρ hsmall
    (geometry_gap O x) (geometry_spread O x) (pairUnique_of_position _ O.gap_pos (geometry_gap O x) (geometry_position O x))
    S.in_slab S.sub S.size S.lost S.clocks he.1 hen
  rw [hn]
  intro i hi; obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi; exact hb j hj

/-- Zero-filling the inactive complement does not change values on actual geometric lines. -/
def activate {x : Ω} (z : O.layout.line x → ℝ × ℝ) (i : ℕ) : ℝ × ℝ :=
  open Classical in if h : i ∈ O.layout.line x then z ⟨i,h⟩ else 0

@[simp] theorem activate_coe {x : Ω} (z : O.layout.line x → ℝ × ℝ) (i : O.layout.line x) :
    activate O z i = z i := dif_pos i.property

theorem activate_comp {x : Ω} (z : O.layout.line x → ℝ × ℝ) : activate O z ∘ Subtype.val = z :=
  funext (activate_coe O z)

/-- A nonmodel tangent needn't be chosen measurably. It forces **feasibility**
of the fixed measurable row system on every eventually witnessing good strip. -/
theorem feasible_of_nonmodel [Fintype J] {W : Ω → Finset ℕ} {q : Ω → ℕ → J → ℝ} (x : Ω)
    {w : O.layout.line x → ℝ × ℝ} (haff : AffineLift (geometry O x) (q x ∘ Subtype.val))
    (hf : Flex (geometry O x) w) (hnon : w ∉ LinearMap.range (model (geometry O x) (q x ∘ Subtype.val))) :
    ∃ F : Finset (O.layout.line x), F.card ≤ 3*Fintype.card J+1 ∧
      ∀ {R : Ω → ℝ}, 0 < R x → ∀ S : Finset (O.layout.line x), W x = names O S → F ⊆ S →
        ∃ z : ℕ → ℝ × ℝ, Fits O.layout W q R x z ∧
          (∀ i, i ∉ W x → z i = 0) ∧ ∑ i ∈ W x, ((z i).1^2+(z i).2^2) = R x := by
  obtain ⟨F,hcard,_,hF⟩ := finite_normalization hnon
  have hcard' := LinearMap.finrank_range_le (model (geometry O x) (q x ∘ Subtype.val))
  have hp : Module.finrank ℝ (Params (J → ℝ)) = 3*Fintype.card J := by
    simp [Params,Subspace.dual_finrank_eq]; omega
  refine ⟨F,by omega,?_⟩
  intro R hR S hW hFS
  have H := hF S hFS (R x) hR
  let zi := normalizedArray (model (geometry O x) (q x ∘ Subtype.val)) w S (R x)
  let z := activate O (extendArray S zi)
  have hfz : ScaledFlex (geometry O x) S (R x) (extendArray S zi) := scaledFlex_of_correction _ H hf (model_flex _ haff)
  refine ⟨z,(fits_iff_active O hW z).2 ?_,?_,?_⟩
  · simp only [z,activate_comp]
    exact ⟨hfz,ModelRows25.rowsZero_of_arraySpec (geometry O x) _ S _ H hR.ne' LinearMap.id⟩
  · rw [hW]; intro i hi
    by_cases h : i ∈ O.layout.line x
    · have hn : (⟨i,h⟩ : O.layout.line x) ∉ S := fun he => hi ((coe_mem_names O _).2 he)
      simp [z,activate,h,extend_notMem _ _ hn]
    · simp [z,activate,h]
  · rw [hW,energy_names]
    simpa [z] using extend_energy H

end
end Erdos101.OrdinaryRows25
