import Submission.OrdinaryRosterAPI29
import Submission.Scratch.RulerBridge27Use12

/-! # Two typed cuts for chart closure

Specifications on the *given* ordinary process, not a construction of it or a proof of
rigidity. The local cut uses the literal unrestricted slope predicate of f357. The rational
cut is a proposed exchange format, not a replacement for an arithmetic integrator. -/

namespace Erdos101.ChartClosure29
open Ordinary29 MeasureTheory Set
open scoped MatrixGroups
noncomputable section

variable {I J : Type*}

abbrev support (D : Sample I J) (e : J) := Set.range (D.edge e)
abbrev slope (D : Sample I J) (i : I) := (D.coeff i).1
abbrev time (D : Sample I J) (e : J) := (D.pos e).1
abbrev Y (D : Sample I J) := FlexLift.flexSpace (support D) (slope D)

/-- No measurable choice of seed/paths and no uniform bound on their size. -/
def Ruler (D : Sample I J) : Prop := ∃ S : Finset I,
  ∀ i, RulerSeed.Reached S (RulerSeed.fourParents (support D) (slope D) (time D)) i

/-- The *only* velocity field exported here is a predicate, not a stationary choice. -/
structure Closed (D : Sample I J) : Prop where
  ruler : Ruler D
  tangent : FlexLift.SlopeModel (support D) (slope D) (time D)

/-- The intercept half of the same projective derivative is forced using concurrence;
no hypothesis `Y = span(bounded intrinsic flexes,b)` is involved. -/
theorem common_mode {k : Type*} [Field k] {H : J → Set I} {m b : I → k} {t y : J → k}
    (concur : ∀ e i, i ∈ H e → b i + t e*m i = y e) (h : FlexLift.SlopeModel H m t)
    {u d : I → k} (hvel : FlexLift.IsVelocity H m t u d) :
    ∃ h₁ ∈ FlexLift.flexSpace H m, ∃ h₂ ∈ FlexLift.flexSpace H m,
      ∃ a ∈ FlexLift.flexSpace H m, ∀ i, u i = h₁ i + a i*m i ∧ d i = h₂ i + a i*b i := by
  obtain ⟨h₁,hh,a,ha,hu⟩ := h u d hvel
  refine ⟨h₁,hh,fun i => d i - a i*b i,?_,a,ha,fun i => ⟨hu i,by ring⟩⟩
  intro e
  obtain ⟨c₀,c₁,hc⟩ := hvel e
  obtain ⟨f₀,f₁,hf⟩ := hh e
  obtain ⟨g₀,g₁,hg⟩ := ha e
  refine ⟨c₀ - t e*f₀ - y e*g₀, c₁ - t e*f₁ - y e*g₁, fun i hi => ?_⟩
  have hr := hc i hi
  rw [hu i,hf i hi] at hr
  have hy : b i = y e - t e * m i := eq_sub_of_add_eq (concur e i hi)
  change d i - a i*b i = _
  rw [hy]; rw [hg i hi] at hr ⊢; linear_combination hr

/-- Literal f357 consumer for *any* full basis. Its FG hypothesis is constructed by f500
from the very same finite ruler; it is NOT another field of `Closed`. -/
theorem sample_field {r : ℕ} (D : Sample I J) (B : Module.Basis (Fin r) ℝ (Y D))
    (meet : ∀ e j, OnLine (D.coeff (D.edge e j)) (D.pos e)) (hc : Closed D) :
    ∃ (F : IntermediateField ℚ ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (s : I → ℝ),
      NumberField F ∧ IsUnit A ∧ (∀ i, s i ≠ 0) ∧ ∀ j i, s i * (A * UniversalPivots.basisRows B) j i ∈ F := by
  obtain ⟨S,hS⟩ := hc.ruler
  have marked : RulerBridge.Marked D.edge (slope D) (fun i => (D.coeff i).2) (time D) (fun e => (D.pos e).2) := meet
  apply FlexLift.basisRows_numberField B _ (RulerBridge.seedField_fg S _ _)
    (fun i => (RulerBridge.mem_seedField marked (hS i)).1) (b := fun i => (D.coeff i).2) (y := fun e => (D.pos e).2) _ hc.tangent
  rintro e i ⟨j,rfl⟩; simpa only [OnLine, time, slope, mul_comm, add_comm] using meet e j

/-- Even the dimension and basis are outputs; exact call to f500's f357 bridge. -/
theorem exists_sample_field (D : Sample I J) (meet : ∀ e j, OnLine (D.coeff (D.edge e j)) (D.pos e))
    (hc : Closed D) : ∃ r, ∃ B : Module.Basis (Fin r) ℝ (Y D),
      ∃ (F : IntermediateField ℚ ℝ) (A : Matrix (Fin r) (Fin r) ℝ) (s : I → ℝ),
      NumberField F ∧ IsUnit A ∧ (∀ i, s i ≠ 0) ∧ ∀ j i, s i * (A * UniversalPivots.basisRows B) j i ∈ F := by
  obtain ⟨S,hS⟩ := hc.ruler
  have marked : RulerBridge.Marked D.edge (slope D) (fun i => (D.coeff i).2) (time D) (fun e => (D.pos e).2) := meet
  obtain ⟨r,_,B,hB⟩ := RulerBridge.numberField_of_reached_of_slopeModel marked hS hc.tangent
  exact ⟨r,B,hB⟩

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
variable [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane}
variable {P : Measure Ω} [IsProbabilityMeasure P]

abbrev AEClosed (O : OrdinaryModel v P) := ∀ᵐ x ∂P, Closed (O.layout.sample x)

/-- A positive connected actual coedge core. The chosen incident root rules out the
empty and isolated-only sample; no equivariant root or path choice. -/
def Connected (D : Sample I J) : Prop := ∃ e₀ : J, ∀ i,
  Relation.ReflTransGen (fun a b => ∃ e, a ∈ support D e ∧ b ∈ support D e) (D.edge e₀ 0) i

theorem participates (D : Sample I J) (hc : Connected D) (i : I) : ∃ e j, D.edge e j = i := by
  obtain ⟨e₀,h⟩ := hc
  cases h i with
  | refl => exact ⟨e₀,0,rfl⟩
  | tail _ hp => obtain ⟨e,_,j,hj⟩ := hp; exact ⟨e,j,hj⟩

/-- The literal ordinary-terminal participation binder; it is not a field of f558. -/
theorem ae_participates (O : OrdinaryModel v P) (hc : ∀ᵐ x ∂P, Connected (O.layout.sample x)) :
    ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, ∃ e ∈ O.layout.event x, ∃ j, O.layout.edge x e j = i := by
  filter_upwards [hc] with x hx i hi
  obtain ⟨e,j,hj⟩ := participates _ hx ⟨i,hi⟩
  exact ⟨e,e.property,j,congrArg Subtype.val hj⟩

variable [AddAction Site Ω]

/-- An intrinsically typed *arithmetic-stage* overlay on O. The codomain field has a
fixed embedding in ℝ. Measurability of reads into the countable discrete carriers is given
by singleton fibers, not by an instance on all permutations. No tests on dummy columns. -/
structure RayOverlay (O : OrdinaryModel lattice P) (K : IntermediateField ℚ ℝ)
    (r : ℕ) where
  col : Ω → ℕ → Fin r → K
  hcol : ∀ i w, MeasurableSet {x | col x i = w}
  move : Site → Ω → Matrix.ProjGenLinGroup (Fin r) K
  hmove : ∀ z g, MeasurableSet {x | move z x = g}
  mul : ∀ z h : Site, ∀ᵐ x ∂P, move (z+h) x = move z (h +ᵥ x) * move h x
  -- All old rays move by ONE lift of move z x, with independent projective rescalings.
  carries : ∀ z : Site, ∀ᵐ x ∂P, ∃ M : GL (Fin r) K, Matrix.ProjGenLinGroup.mk M = move z x ∧
    ∀ i ∈ O.layout.line x, ∃ s : Kˣ, col (z +ᵥ x) (O.lineMove.perm z x i) = (s:K) • (M • col x i)
  nz : ∀ᵐ x ∂P, ∀ i ∈ O.layout.line x, col x i ≠ 0
  distinct : ∀ᵐ x ∂P, InjOn (fun i => Submodule.span K {col x i}) (O.layout.line x)
  spans : ∀ᵐ x ∂P, Submodule.span K (col x '' O.layout.line x) = ⊤
  pencils : ∀ᵐ x ∂P, ∀ e ∈ O.layout.event x, ∀ j,
    col x (O.layout.edge x e j) ∈ Submodule.span K {col x (O.layout.edge x e 0), col x (O.layout.edge x e 1)}
  cap : ∀ᵐ x ∂P, ∀ (F : Finset ℕ), ↑F ⊆ O.layout.line x → ∀ a b : Fin r → K,
    (∀ i ∈ F, col x i ∈ Submodule.span K {a,b}) → F.card ≤ 4

/-- A precise *proposed theorem statement*, not asserted as true by this module.
Use after selection of the positive integer-ergodic law. No hypothesis or assertion
about arithmetic objects in the nominal real drawing, a global integral frame or primes. -/
def DescentStatement (O : OrdinaryModel lattice P) : Prop :=
  ErgodicVAdd Site Ω P → (∀ᵐ x ∂P, Connected (O.layout.sample x)) → AEClosed O →
  ∃ (r : ℕ), 0 < r ∧ ∃ K : IntermediateField ℚ ℝ, NumberField K ∧ Nonempty (RayOverlay O K r)

/-- The projective identity at zero need not be a field of the overlay. -/
theorem move_zero {O : OrdinaryModel (Ω := Ω) lattice P} {K : IntermediateField ℚ ℝ} {r : ℕ}
    (A : RayOverlay O K r) : ∀ᵐ x ∂P, A.move 0 x = 1 := by
  filter_upwards [A.mul 0 0] with x hx
  have h : A.move 0 x * 1 = A.move 0 x * A.move 0 x := by simpa using hx
  exact (mul_left_cancel h).symm

end
end Erdos101.ChartClosure29
