import Submission.OrdinaryRosterAPI29
import Submission.Scratch.PairMatch20
/-!
# OrdinaryModel on the full plane → literal PairAperture cuts and moving-name reads
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Erdos101.PairAperture.Ordinary
open PairAperture SitePalm PairCross FrozenPair
open Ordinary29 (OrdinaryModel)
variable {Ω A B U V : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace A] [MeasurableSpace B]
  {O : OrdinaryModel (AddMonoidHom.id Plane) P} {j l : Fin 4} {m : A → ℝ} {k : B → ℝ}
structure Lane (O : OrdinaryModel (AddMonoidHom.id Plane) P) (j : Fin 4) (m : A → ℝ) where
  lab : Ω → ℕ → A
  meas : ∀ i, Measurable (lab · i)
  slope : ∀ ω i, i ∈ O.layout.line ω → O.layout.slot ω i = j → m (lab ω i) = O.layout.m ω i
  cov : ∀ y ω i, i ∈ O.layout.line ω → O.layout.slot ω i = j → lab (y +ᵥ ω) (O.lineMove.perm y ω i) = lab ω i
abbrev BandTag (a b : ℝ) := Icc a b × unitInterval
def bandSlope (a b : ℝ) : C(BandTag a b,ℝ) := ⟨fun z ↦ z.1.val,continuous_subtype_val.comp continuous_fst⟩
def bandLane (O : OrdinaryModel (AddMonoidHom.id Plane) P) (j : Fin 4) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ ω i, i ∈ O.layout.line ω → O.layout.slot ω i = j → O.layout.m ω i ∈ Icc a b) : Lane O j (bandSlope a b) where
  lab ω i := (projIcc a b hab (O.layout.m ω i),O.layout.u ω i)
  meas i := ((continuous_projIcc.measurable).comp (O.layout.hm i)).prodMk (O.layout.hu i)
  slope ω i hi hj := by change (projIcc a b hab _ : ℝ) = _; rw [projIcc_of_mem hab (h ω i hi hj)]
  cov y ω i hi _ := by rw [O.m_cov y ω i hi,O.u_cov y ω i hi]
theorem band_separated {a b c d : ℝ} (h : b < c) (x : BandTag a b) (y : BandTag c d) :
    bandSlope a b x ≠ bandSlope c d y := (x.1.2.2.trans_lt (h.trans_le y.1.2.1)).ne
variable (L : Lane O j m)
def Lane.names (ω : Ω) (w : ℕ → U) : Names A U :=
  ⟨{i | i ∈ O.layout.line ω ∧ O.layout.slot ω i = j},L.lab ω,O.layout.b ω,w⟩
def slotSlab (O : OrdinaryModel (AddMonoidHom.id Plane) P) (j : Fin 4) (R : ℝ) (ω : Ω) :=
  (O.layout.slab ω R).filter fun i ↦ O.layout.slot ω i = j
theorem slab_names (R : ℝ) (ω : Ω) (w : ℕ → U) : Slab (L.names ω w) R (slotSlab O j R ω) := by
  intro i; simp only [slotSlab,Finset.mem_filter,Ordinary29.Layout.mem_slab]; change (_ ∧ _) ∧ _ ↔ (_ ∧ _) ∧ _; tauto
theorem measurable_slotSlab (R : ℝ) : Measurable (slotSlab O j R) := by
  apply measurable_finset_iff.mpr; intro i; simp only [slotSlab,Finset.mem_filter]
  exact ((measurable_finset_iff.mp (O.layout.measurable_slab R) i).and (measurableSet_eq_fun (O.layout.hslot i) measurable_const).mem)
def Lane.cut (R : ℝ) (ω : Ω) (keep : Finset ℕ) (w : ℕ → U) : Cut U m O.M R where
  src := L.names ω w
  full := slotSlab O j R ω
  keep := slotSlab O j R ω ∩ keep
  slab := slab_names L R ω w
  sub := Finset.inter_subset_left
  bounded i hi := by change |m (L.lab ω i)| ≤ O.M; rw [L.slope ω i hi.1 hi.2]; exact O.bound _ _ hi.1
  view y := L.names (y +ᵥ ω) (fun i ↦ w ((O.lineMove.perm y ω).symm i))
  perm y := O.lineMove.perm y ω
  move y := by
    constructor
    · intro i; change (_ ∈ _ ∧ _ = j) ↔ _ ∈ _ ∧ _ = j
      rw [O.lineMove.live]; exact and_congr_right fun hi ↦ by rw [O.slot_cov y ω i hi]
    · exact fun i hi ↦ L.cov y ω i hi.1 hi.2
    · intro i hi; change O.layout.b (y +ᵥ ω) _ = moved (m (L.lab ω i)) (O.layout.b ω i) y
      rw [L.slope ω i hi.1 hi.2]; exact O.b_cov y ω i hi.1
    · intro i _; exact congrArg w (Equiv.symm_apply_apply _ _)
theorem names_borel [MeasurableSpace U] {w : Ω → ℕ → U} (hw : ∀ i, Measurable (w · i)) :
    BorelNames (fun ω ↦ L.names ω (w ω)) :=
  ⟨fun i ↦ (O.layout.hline _).inter (measurableSet_eq_fun (O.layout.hslot i) measurable_const),L.meas,O.layout.hb,hw⟩
theorem measurable_inverse (i : ℕ) : Measurable (fun z : Plane × Ω ↦ (O.lineMove.perm z.1 z.2).symm i) := by
  apply measurable_to_countable'; intro a
  change MeasurableSet {z : Plane × Ω | (O.lineMove.perm z.1 z.2).symm i = a}
  simp only [Equiv.symm_apply_eq]; exact measurableSet_eq_fun measurable_const (O.lineMove.joint a)
theorem view_borel [MeasurableSpace U] (R : ℝ) (keep : Ω → Finset ℕ) {w : Ω → ℕ → U} (hw : ∀ i, Measurable (w · i)) :
    BorelNames (fun z : Plane × Ω ↦ (L.cut R z.2 (keep z.2) (w z.2)).view z.1) := by
  have hb := names_borel L (w := fun _ _ ↦ ()) (fun _ ↦ measurable_const)
  exact ⟨fun i ↦ (hb.active i).preimage O.joint,fun i ↦ (L.meas i).comp O.joint,fun i ↦ (O.layout.hb i).comp O.joint,
    fun i ↦ (measurable_from_prod_countable_left hw : Measurable (Function.uncurry w)).comp
      (measurable_snd.prodMk (measurable_inverse (O := O) i))⟩
variable (J : Lane O l k)
abbrev unitCount (ω : Ω) := localRead (L.names ω (fun _ ↦ ())) (J.names ω (fun _ ↦ ())) m k (fun _ ↦ (1:ℝ≥0∞))
def base (hmean : (∫⁻ ω, unitCount L J ω ∂P) ≠ ∞) : Base P m k where
  shift y ω := y +ᵥ ω
  meas := O.joint
  preserve := O.preserving
  left ω := L.names ω (fun _ ↦ ())
  right ω := J.names ω (fun _ ↦ ())
  leftBorel := names_borel L fun _ ↦ measurable_const
  rightBorel := names_borel J fun _ ↦ measurable_const
  finite_mean := hmean
def gatedInput {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (D : Set Plane) {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hmean : (∫⁻ ω, unitCount L J ω ∂P) ≠ ∞) (keep : ℕ → Ω → Finset ℕ) (hkeep : ∀ n, Measurable (keep n))
    (w : ℕ → Ω → ℕ → U) (z : ℕ → Ω → ℕ → V) {C : ℝ} (hC : 0 ≤ C)
    (hcap : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n → (slotSlab O j (r n) ω).card / (r n) ≤ C ∧ (slotSlab O l (r n) ω).card / (r n) ≤ C)
    (hbad : ∀ i ∈ ({j,l} : Finset (Fin 4)), ∀ᵐ ω ∂P, Tendsto (fun n ↦ (E n).indicator
      (fun a ↦ ((slotSlab O i (r n) a \ keep n a).card : ℝ)/r n) ω) atTop (𝓝 0)) :
    Input U V (base L J hmean) O.M r D := by
  classical
  let s := fun n ω ↦ L.cut (r n) ω (keep n ω) (w n ω)
  let t := fun n ω ↦ J.cut (r n) ω (keep n ω) (z n ω)
  have hg (i : Fin 4) (n : ℕ) : Measurable (fun ω ↦ (slotSlab O i (r n) ω) ∩ keep n ω) :=
    (measurable_of_countable (fun p : Finset ℕ × Finset ℕ ↦ p.1 ∩ p.2)).comp ((measurable_slotSlab _).prodMk (hkeep n))
  have hc := measurable_charge s t
  have hmeas (n) := hc n (measurable_slotSlab _) (hg j n) (measurable_slotSlab _) (hg l n)
  refine ⟨fun n ↦ ⟨P.restrict (E n),inferInstance⟩,fun _ ↦ Measure.restrict_le_self,s,t,
    fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ ⟨rfl,rfl⟩,hmeas,?_⟩
  apply tendsto_gated_charge s t hE hr hC hcap _ _ hmeas
  · simpa only [s,Lane.cut,Cut.badRate,Finset.sdiff_inter_self_left] using hbad j (by simp)
  · simpa only [t,Lane.cut,Cut.badRate,Finset.sdiff_inter_self_left] using hbad l (by simp)
end Erdos101.PairAperture.Ordinary
