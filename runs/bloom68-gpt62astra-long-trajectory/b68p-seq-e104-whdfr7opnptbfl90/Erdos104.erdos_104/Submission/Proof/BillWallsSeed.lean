import Submission.Proof.BillWallsPhysical
import Submission.Proof.PhysicalSeed

/-! # Client on the actual matched, calibrated physical seed field
The pole basis is constructed after fixing the model; the caller need only
price its seed envelope. Neither the mark nor its scalar derivative is
replaced by the intermediate line-place residue. -/
namespace BillWalls.Seed
noncomputable section
open Audit104 Audit104.PhysicalSeed Audit104.MatchedSlice Audit104.SpanWall Audit104.Nonstationary
open Audit104.FollowLocal Audit104.FollowForce HeightCalibrate HeightCalibrate.Physical HeightCalibrate.Reading
open Finset Module
open scoped Classical ComplexConjugate Audit104.MatchedSlice Audit104.JetDeform Audit104.SliceLine
variable {scale : ℝ} {W : Located scale} {B r : ℕ} {A : Parent W.slots B} {o : W.table.sites}
  {δ : Derivation ℚ ℂ ℂ} (Z : Result W A o r δ)

theorem sync (extD : ∀ z, δ z = complexVelocity W.jet.D z) :
    Synced Z.G (used W.slots.slots Z.calibration.keep) (Z.ordinaryJet Z.calibration.keep_sub).pinVel := by
  intro i hi
  have sub : used W.slots.slots Z.calibration.keep ⊆ used W.slots.slots (remaining A) :=
    union_subset_union (union_subset_union (image_mono _ Z.calibration.keep_sub) (image_mono _ Z.calibration.keep_sub))
      (image_mono _ Z.calibration.keep_sub)
  simpa only [Result.ordinaryJet,numericalJet,Z.pin_pos (sub hi)] using (Z.split_first_jet extD).1 i (sub hi)

/-- Specialize the *specified* field polynomial at the model's actual pair of
places. Its one numerical wall works on all surviving pin zeros, independently
of any graph, batch or choice of a finite zero list. Only numerical coefficients
are conjugated when the native hub axis puts endpoints in the minus slot. -/
theorem specialize_axis (extD : ∀ z, δ z = complexVelocity W.jet.D z) (ax : Axis)
    {H : PlanePoly Z.model.field} (hH : H ≠ 0) :
    ∃ h : PlanePoly ℂ, h ≠ 0 ∧ h.totalDegree ≤ H.totalDegree ∧
      ∀ i ∈ used W.slots.slots (remaining A), let x := (ax.chart (Z.G.pin i)).y
        atPoint H x (Z.model.dt x) = 0 → atPoint h (Z.G.pos i) (complexVelocity W.jet.D (Z.G.pos i)) = 0 := by
  let φ : ℂ →+* ℂ := if ax = .direct then starRingEnd ℂ else RingHom.id ℂ
  have twice (z : ℂ) : φ (φ z) = z := by cases ax <;> simp [φ]
  obtain ⟨p,hp,hd,hs⟩ := Z.model.specialize_wall hH
  refine ⟨p.map φ,by simpa only [map_zero] using (MvPolynomial.map_injective φ φ.injective).ne hp,
    (Finset.sup_mono (MvPolynomial.support_map_subset ..)).trans hd,?_⟩
  intro i hi x zero
  let z := Z.G.pos i; let v := complexVelocity W.jet.D z
  have hit : atPoint p (φ z) (φ v) = 0 := by
    apply hs ![x,Z.model.dt x] ![φ z,φ v] _ zero
    obtain ⟨w,hx,hy,rx,ry⟩ := (Z.split_first_jet extD).1 i hi
    rw [← Z.pin_pos hi] at rx ry
    intro j; cases ax <;> fin_cases j
    · exact ⟨(Z.G.pinR i).y,rfl,Z.G.pin_real i⟩
    · exact ⟨w.y,hy,ry⟩
    · exact ⟨(Z.G.pinR i).x,rfl,rfl⟩
    · exact ⟨w.x,hx,rx⟩
  have eq : φ ∘ ![φ z,φ v] = ![z,v] := by funext j; fin_cases j <;> exact twice _
  simpa only [atPoint,MvPolynomial.map_eval,eq,map_zero] using congrArg φ hit

/-- Two applications of the actual composite mark, retaining every common site. -/
theorem at_mark (extD : ∀ z, δ z = complexVelocity W.jet.D z) (hub : Hub) (ax : Axis)
    {S : Finset Z.calibration.keep} {d : ℕ} : let D := Z.calibration.frame (Z.coords.good Z.model)
    Carries (D.nominate hub).T S d (ordinate D ax) (velocity D ax) →
    Carries (D.nominate hub).T S d Z.G.pos (complexVelocity W.jet.D ∘ Z.G.pos) := by
  intro D field
  obtain ⟨p,q,hp,hq,dp,dq,on⟩ := field
  obtain ⟨p',hp',dp',left⟩ := specialize_axis Z extD ax hp
  obtain ⟨q',hq',dq',right⟩ := specialize_axis Z extD ax hq
  have incl : used W.slots.slots Z.calibration.keep ⊆ used W.slots.slots (remaining A) :=
    union_subset_union (union_subset_union (image_mono _ Z.calibration.keep_sub) (image_mono _ Z.calibration.keep_sub))
      (image_mono _ Z.calibration.keep_sub)
  have fit {i : ℂ} (hi : i ∈ (D.nominate hub).T.ends) : i ∈ used W.slots.slots (remaining A) := by
    apply incl; change i ∈ D.pool; simpa only [Frame.nominate_pool] using (D.nominate hub).within (mem_union_right _ hi)
  exact ⟨p',q',hp',hq',dp'.trans dp,dq'.trans dq,fun e he ↦
    ⟨left _ (fit ((D.nominate hub).T.q_end e)) (on e he).1,right _ (fit ((D.nominate hub).T.r_end e)) (on e he).2⟩⟩

abbrev weight (r : ℕ) := Programs.rowCost (coordCost (2*(r-1))) - 1

/-- Price for the particular seed divisor, not a genus or derivative input. -/
def envelope : ℝ := ((arity Z.seeds * weight r : ℕ):ℝ)*((SeedSeparator.seedDiv ℂ Z.model.seed).degree:ℝ)

theorem basis : ∃ b : Basis (Fin (finrank (RatFunc ℂ) Z.model.field)) (RatFunc ℂ) Z.model.field,
    ((basisDiv b).degree:ℝ) ≤ envelope Z := by
  obtain ⟨b,_,le,_⟩ := Z.model.pole_basis Z.coords.degree
  have deg := Finsupp.degree_mono le
  rw [map_nsmul,nsmul_eq_mul] at deg
  exact ⟨b,by unfold envelope; exact_mod_cast deg⟩

/-- Preserve the seed factor `arity² (row-degree - 1)` and the *original*
height cost. The purchased seeds need not be vertices of the long graph. -/
theorem envelope_le : envelope Z ≤ (weight r:ℝ)*(arity Z.seeds:ℝ)^2*(heightCost B*Z.calibration.J) := by
  unfold envelope; push_cast
  exact (mul_le_mul_of_nonneg_left Z.seed_divisor (by positivity)).trans_eq (by ring)

theorem envelope_rate : envelope Z ≤ ((weight r:ℝ)*seedPrice B r^2*heightCost B)*
    (W.table.pins.card:ℝ)^(2*(r:ℝ)⁻¹)*Z.calibration.J := by
  have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (arity Z.seeds)) Z.cost 2
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg W.table.pins.card)] at h
  apply (envelope_le Z).trans
  calc
    _ ≤ (weight r:ℝ)*(seedPrice B r^2*(W.table.pins.card:ℝ)^((r:ℝ)⁻¹*(2:ℕ)))*(heightCost B*Z.calibration.J) := by
      gcongr; exact (mul_pos (cap_pos B) Z.calibration.positive).le
    _ = _ := by push_cast; rw [mul_comm (r:ℝ)⁻¹ 2]; ring

/-- End-to-end field AND physical capture on the same `Result`. This accepts
a seed budget, not a selected basis or a graph with a load hypothesis. -/
theorem capture {P : Prices} {N : ℕ} {f : ℕ → ℝ} (s : AtDensity.{0,0,0} B f P N)
    (hB : 0 < B) (hn : N ≤ W.table.pins.card) (extD : ∀ z, δ z = complexVelocity W.jet.D z)
    (mix : (Z.calibration.frame (Z.coords.good Z.model)).UniformMixed ℂ f) :
    let O := Z.calibration; let g := Z.coords.good Z.model; let jet := Z.ordinaryJet O.keep_sub
    ∃ (r' : Hub) (ax : Axis) (G : Finset O.keep), ∀ k, P.start ≤ k → k ≤ W.table.pins.card → envelope Z ≤ P.seedCoeff*k.sqrt*O.J →
      ∃ S ⊆ G, P.captured*(W.table.pins.card:ℝ)^2 ≤ S.card ∧
        Carries ((O.frame g).nominate r').T S (8*k.sqrt) (ordinate (O.frame g) ax) (velocity (O.frame g) ax) ∧
        ∃ p q : PlanePoly ℂ, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ 8*k.sqrt ∧ q.totalDegree ≤ 8*k.sqrt ∧
          S.image (Z.G.center ∘ Subtype.val) ⊆ StaticPayoff.captured (layout (O.ordinary g) r') jet p q ∧
          S.card ≤ (StaticPayoff.captured (layout (O.ordinary g) r') jet p q).card := by
  let O := Z.calibration; let g := Z.coords.good Z.model
  obtain ⟨r',ax,G,all⟩ := s.field_walls O g hB (by simpa only [Slotted.ambient] using hn) mix
  obtain ⟨b,cheap⟩ := basis Z
  refine ⟨r',ax,G,?_⟩; intro k hk kn small
  obtain ⟨S,sub,large,field⟩ := all hk (by simpa only [Slotted.ambient] using kn) b (cheap.trans small)
  exact ⟨S,sub,by simpa only [Slotted.ambient] using large,field,physical_count (g.mono O.keep_sub) r' (Z.ordinaryJet O.keep_sub) (at_mark Z extD r' ax field)⟩

end
end BillWalls.Seed
