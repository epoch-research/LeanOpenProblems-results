import Submission.E101.Process.Record
import Submission.E101.Stationary.Strip
import Submission.E101.Stationary.CrossGeometry

/-! # Static role marks on an active drawing

The counting kernel has one atom per *name*, not per incident cell. The four
mark spaces need not agree. No measurable selection of representatives on a
conull set is used: `isRep` defines the kernel on the whole sample space.
-/
namespace E101.Process
open MeasureTheory ProbabilityTheory Stationary Set Filter
open scoped Classical ENNReal Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω]
  {μ : Measure Ω} {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ k, MeasurableSpace (A k)]

/-- Marks may carry more than speed. Invariance under a name bit and transport
under a shift are separate conditions. Nothing uses the padding at dead flags. -/
structure StaticMarks (μ : Measure Ω) (X : Ω → Code) (A : Role → Type*) [∀ k, MeasurableSpace (A k)] where
  mark : Ω → Cell → (k : Role) → A k
  measurable_mark : ∀ p k, Measurable fun z => mark z p k
  named : ∀ᵐ z ∂μ, ∀ p q k, (X z).same (p,k) (q,k) = true → mark z p k = mark z q k
  covariant : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p k, (X z).live (g+p) = true →
    mark (g +ᵥ z) p k = mark z (g+p) k
  speed : (k : Role) → A k → ℝ
  measurable_speed : ∀ k, Measurable (speed k)
  speed_bound : ∀ k a, |speed k a| ≤ 1
  speed_eq : ∀ᵐ z ∂μ, ∀ p k, (X z).live p = true → speed k (mark z p k) = (X z).vel (p,k)
  transverse : ∀ i j, i < j → Transverse (speed i) (speed j)

/-- The cells whose slot `k` is the selected representative of its name. -/
abbrev RoleRep (x : Code) (k : Role) := {p : Cell // isRep x (p,k)}

/-- Project the existing enumeration to a single role, without counting
new representatives or merging atoms of identical mark. -/
theorem wireSum_role (x : Code) (k : Role) (f : Cell → ℝ≥0∞) :
    wireSum x (fun i => if i.2 = k then f i.1 else 0) = ∑' p : RoleRep x k, f p := by
  rw [wireSum_eq_tsum, ENNReal.tsum_prod']
  calc _ = ∑' p : Cell, if isRep x (p,k) then f p else 0 := by
         apply tsum_congr; intro p
         rw [← tsum_ite_eq' k (fun j => if isRep x (p,j) then f p else 0)]
         apply tsum_congr; intro j; by_cases e : j = k
         · simp [e]
         · simp [e,Ne.symm e]
       _ = ∑' p, {q : Cell | isRep x (q,k)}.indicator f p := by
         apply tsum_congr; intro p; by_cases h : isRep x (p,k) <;> simp [h]
       _ = _ := (tsum_subtype _ f).symm

variable {B : Type*} [MeasurableSpace B]

/-- Concrete point measure at one role, even on an empty or invalid code. -/
def roleAtoms (x : Code) (k : Role) (m : Cell → B) : Measure (ℝ × B) :=
  Measure.sum fun p : RoleRep x k => Measure.dirac (x.off (p,k), m p)

theorem roleAtoms_apply (x : Code) (k : Role) (m : Cell → B) {s : Set (ℝ × B)} (hs : MeasurableSet s) :
    roleAtoms x k m s = wireSum x (fun i => if i.2 = k then
      (if (x.off i, m i.1) ∈ s then 1 else 0) else 0) := by
  rw [roleAtoms, Measure.sum_apply _ hs]
  calc _ = ∑' p : RoleRep x k, if (x.off (p,k),m p) ∈ s then (1 : ℝ≥0∞) else 0 := by
         apply tsum_congr; intro p; rw [Measure.dirac_apply' _ hs]; rfl
       _ = _ := by
         rw [← wireSum_role x k (fun p => if (x.off (p,k),m p) ∈ s then 1 else 0)]; apply wireSum_congr; rintro ⟨⟨p,j⟩, hj⟩
         by_cases e : j = k <;> simp [e]

theorem roleAtoms_stripMass (x : Code) (k : Role) (m : Cell → B) {w : B → ℝ≥0∞}
    (hw : Measurable w) (a b : ℝ) : stripMass (roleAtoms x k m) w a b =
    wireStrip x (Ico a b) (fun i => if i.2 = k then w (m i.1) else 0) := by
  rw [roleAtoms, stripMass_sum_dirac _ hw, wireStrip]
  calc _ = wireSum x (fun i => if i.2 = k then
           (if x.off (i.1,k) ∈ Ico a b then w (m i.1) else 0) else 0) :=
         (wireSum_role x k (fun p => if x.off (p,k) ∈ Ico a b then w (m p) else 0)).symm
       _ = _ := by
         apply wireSum_congr; rintro ⟨⟨p,j⟩, hj⟩
         by_cases e : j = k <;> simp [e]

namespace StaticMarks
variable (M : StaticMarks μ X A) (D : IsDrawing μ gap X)

/-- The designated mark, before restricting the base measure to live rows. -/
def code (k : Role) (z : Ω) : A k := M.mark z 0 k

@[fun_prop] theorem measurable_code (k : Role) : Measurable (M.code k) := M.measurable_mark 0 k

theorem transverse_of_ne (i j : Role) (h : i ≠ j) : Transverse (M.speed i) (M.speed j) :=
  (lt_or_gt_of_ne h).elim (M.transverse i j) fun lt a b => (M.transverse j i lt b a).symm

include M D in
/-- A.e. names cannot change roles: their speed agrees whereas the entire
speed carriers of distinct roles are disjoint. No additional gap input. -/
theorem ae_role_of_same : ∀ᵐ z ∂μ, ∀ i j : Flag, (X z).same i j = true → i.2 = j.2 := by
  filter_upwards [D.valid,M.speed_eq] with z v hs ⟨p,i⟩ ⟨q,j⟩ h
  obtain ⟨hp,hq,ev,_⟩ := v.same_data h
  have e := (hs p i hp).trans (ev.trans (hs q j hq).symm)
  exact Classical.byContradiction fun ne => M.transverse_of_ne i j ne _ _ e

/-- The actual sample measure, not its expectation or a normalized law. -/
def kernel (k : Role) : Kernel Ω (ℝ × A k) where
  toFun z := roleAtoms (X z) k (fun p => M.mark z p k)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [roleAtoms_apply _ _ _ hs]
    apply measurable_wireSum D.measurable; intro i
    by_cases hi : i.2 = k
    · simp only [if_pos hi]; exact Measurable.ite (hs.preimage
        (((Code.measurable_off i).comp D.measurable).prodMk (M.measurable_mark i.1 k))) measurable_const measurable_const
    · simp only [if_neg hi]; exact measurable_const

theorem kernel_apply (k : Role) (z : Ω) : M.kernel D k z =
    Measure.sum fun p : RoleRep (X z) k => Measure.dirac ((X z).off (p,k),M.mark z p k) := rfl

instance sFinite_kernel_apply (k : Role) (z : Ω) : SFinite (M.kernel D k z) := by
  rw [M.kernel_apply]; infer_instance

theorem stripMass_kernel (k : Role) (z : Ω) {w : A k → ℝ≥0∞} (hw : Measurable w) (a b : ℝ) :
    stripMass (M.kernel D k z) w a b = wireStrip (X z) (Ico a b)
      (fun i => if i.2 = k then w (M.mark z i.1 k) else 0) :=
  roleAtoms_stripMass (X z) k (fun p => M.mark z p k) hw a b

/-- Reselect the old-lab representative after translation, using the name bit
for its mark. First moments are paid for by the *unmarked* drawing budget. -/
theorem isStripKernel (k : Role) : IsStripKernel μ (M.kernel D k) (M.speed k) where
  measurable_speed := M.measurable_speed k
  speed_bound := M.speed_bound k
  map_shift g := by
    filter_upwards [D.equivariant g,D.valid,M.ae_role_of_same D,M.named,M.covariant g,M.speed_eq]
      with z hx v hr hn hc hv
    let H := v.nameLaw
    change roleAtoms (X (g +ᵥ z)) k (fun p => M.mark (g +ᵥ z) p k) =
      (roleAtoms (X z) k (fun p => M.mark z p k)).map (offsetShear (M.speed k) g)
    rw [hx]; ext s hs
    have hm := measurable_offsetShear (M.measurable_speed k) g
    rw [roleAtoms_apply _ _ _ hs, Measure.map_apply hm hs, roleAtoms_apply _ _ _ (hs.preimage hm)]
    apply wireSum_shift H g; intro r
    let t := H.shiftRepEquiv g r
    have bit : (X z).same (Code.moveFlag g r) t = true := H.shiftRepEquiv_same g r
    have e : r.val.2 = t.val.2 := hr (Code.moveFlag g r) t bit
    by_cases ek : r.val.2 = k
    · have et := e.symm.trans ek
      have er : Code.moveFlag g r = (g+r.val.1,k) := Prod.ext rfl ek
      have et' : (t : Flag) = (t.val.1,k) := Prod.ext rfl et
      have bit' := bit; rw [er,et'] at bit'
      have mark := (hc r.val.1 k r.property.1).trans (hn _ _ k bit')
      have speed : M.speed k (M.mark z t.val.1 k) = (X z).vel t := et' ▸ hv _ k t.property.1
      change (if r.val.2 = k then _ else _) = (if t.val.2 = k then _ else _)
      simp only [if_pos ek, if_pos et, H.shiftRepEquiv_off, mem_preimage, offsetShear, mark, speed, t]
    · have et : t.val.2 ≠ k := fun h => ek (e.trans h)
      exact (if_neg ek).trans (if_neg et).symm
  moment a b := by
    let R := max (-a) b + 1
    refine (lintegral_mono (g := fun z => stripCount (X z) R) fun z => ?_).trans_lt (D.moment R)
    change roleAtoms (X z) k (fun p => M.mark z p k) (offsetSlab a b) ≤ _
    rw [roleAtoms_apply _ _ _ (measurableSet_offsetSlab _ _)]
    dsimp only; unfold stripCount wireStrip
    apply wireSum_mono; intro i
    by_cases ek : i.val.2 = k <;> simp only [ek, ite_true, ite_false, zero_le]
    simp only [offsetSlab, mem_preimage, mem_ofPred_eq]
    split_ifs with hin hR hR <;> try simp
    exfalso; apply hR; rw [abs_lt]; dsimp [R]
    constructor <;> linarith [hin.1,hin.2,le_max_left (-a) b,le_max_right (-a) b]

/-- Finite role intensity, keeping both the distribution and its total mass. -/
def rho (k : Role) : Measure (A k) := stripMarkMarginal μ (M.kernel D k)

instance finite_rho (k : Role) : IsFiniteMeasure (M.rho D k) := (M.isStripKernel D k).finite_markMarginal

/-- Unnormalized unit-strip readout of any nonnegative measurable mark test. -/
theorem lintegral_rho (k : Role) {w : A k → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ a, w a ∂M.rho D k) = ∫⁻ z, unitStrip (X z) 0
      (fun i => if i.2 = k then w (M.mark z i.1 k) else 0) ∂μ := by
  simp only [rho,lintegral_stripMarkMarginal _ _ hw, M.stripMass_kernel D k _ hw,unitStrip,Int.cast_zero,zero_add]

/-- The full real-scale L¹ sampler on the drawing's own `wireStrip`. -/
theorem tendsto_wireStrip [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (k : Role)
    {w : A k → ℝ≥0∞} (hw : Measurable w) {B : ℝ≥0∞} (hB : B < ∞) (hb : ∀ a, w a ≤ B) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun R : ℝ => ∫ z, |(wireStrip (X z) (Ico (a*R) (b*R))
      (fun i => if i.2 = k then w (M.mark z i.1 k) else 0)).toReal / R - (b-a)*(∫⁻ y, w y ∂M.rho D k).toReal| ∂μ)
      atTop (𝓝 0) := by
  let C := (M.isStripKernel D k).counts hw hB hb
  have mass c d z : C.mass c d z = wireStrip (X z) (Ico c d) (fun i => if i.2 = k then w (M.mark z i.1 k) else 0) :=
    M.stripMass_kernel D k z hw c d
  simpa only [M.lintegral_rho D k hw,StripCounts.scaled,StripCounts.count,StripCounts.mean_eq_lintegral,mass,
    unitStrip,Int.cast_zero,zero_add] using C.tendsto_scaled D.erg hab

end StaticMarks
end
end E101.Process
