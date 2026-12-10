import Submission.Scratch.FrozenIdent20
import Submission.Scratch.PairOrdinary20
/-!
# A single screen shared by the finite residual and all cross-lane tests
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction
namespace Erdos101.StageScreen20
open PairAperture PairAperture.Ordinary FrozenPair SitePalm PairCross
set_option synthInstance.maxSize 4096
set_option maxRecDepth 12000
abbrev B := Icc (-1 : ℝ) 1
abbrev Z (A V : Type*) := (A × B) × V
abbrev H (A : Fin 4 → Type*) (V : Type*) [∀ j, MeasurableSpace (A j)] [MeasurableSpace V] (c : ℝ≥0) :=
  FrozenIdent.Screen (fun j ↦ Z (A j) V) c
private instance : Nonempty B := ⟨⟨0, by norm_num, by norm_num⟩⟩
variable {A : Fin 4 → Type*} {V : Type*} [∀ j, MeasurableSpace (A j)] [MeasurableSpace V]
  {c : ℝ≥0}
def blank : H A V c := (false, fun _ ↦ ⟨0, by simp⟩)
abbrev success : Set (H A V c) := {h | h.1 = true}
theorem weight_coe {R : ℝ} (hR : 0 < R) : (lineWeight R : ℝ) = R⁻¹ := by
  simp [lineWeight, abs_of_pos (inv_pos.mpr hR), hR.le]
theorem weight_eq {R : ℝ} (hR : 0 < R) : lineWeight R = R.toNNReal⁻¹ := by
  ext; simp [weight_coe hR,hR.le]
def clip (R b : ℝ) : B := projIcc (-1) 1 (by norm_num) (b/R)
theorem coe_clip {R b : ℝ} (hR : 0 < R) (hb : |b| ≤ R) : (clip R b : ℝ) = b/R := by
  exact congrArg Subtype.val (projIcc_of_mem (by norm_num) <|
    show b/R ∈ Icc (-1 : ℝ) 1 from ⟨(le_div_iff₀ hR).mpr (by linarith [(abs_le.mp hb).1]),
      (div_le_iff₀ hR).mpr (by linarith [(abs_le.mp hb).2])⟩)
variable [∀ j, TopologicalSpace (A j)] [∀ j, BorelSpace (A j)] [TopologicalSpace V] [BorelSpace V]
  [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)]
  [CompactSpace V] [MetrizableSpace V] [Nonempty V]
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem success_clopen : IsClopen (success (A:=A) (V:=V) (c:=c)) :=
  (isClopen_discrete ({true} : Set Bool)).preimage continuous_fst
def unary (j : Fin 4) : C(H A V c,FiniteMeasure (Z (A j) V)) :=
  ⟨fun h ↦ (h.2 j).val, Capped.unary.continuous.comp ((continuous_apply j).comp continuous_snd)⟩
def liftRead (j : Fin 4) : C(Z (A j) V,(A j × ℝ) × V) :=
  ⟨fun z ↦ ((z.1.1,(z.1.2:ℝ)),z.2), by fun_prop⟩
def forgetBox (j : Fin 4) : C(A j × B,A j × ℝ) := ⟨fun z ↦ (z.1,(z.2 : ℝ)), by fun_prop⟩
def unmark (j : Fin 4) : C(Z (A j) V,A j × ℝ) := (forgetBox j).comp ContinuousMap.fst
def ambient (j : Fin 4) : C(H A V c,FiniteMeasure ((A j × ℝ) × V)) :=
  ⟨fun h ↦ ((h.2 j).val).map (liftRead j),(FiniteMeasure.continuous_map (liftRead j).continuous).comp (unary j).continuous⟩
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [AddAction Plane Ω]
  {P : ProbabilityMeasure Ω} {O : Ordinary29.OrdinaryModel (AddMonoidHom.id Plane) (P : Measure Ω)}
  {m : ∀ j, C(A j, ℝ)} (L : ∀ j, Lane O j (m j))
abbrev kept (R : ℝ) (x : Ω) (W : Finset ℕ) (j : Fin 4) := slotSlab O j R x ∩ W
theorem kept_card (x : Ω) (R : ℝ) (W : Finset ℕ) (j : Fin 4) :
    (kept (O:=O) R x W j).card ≤ (O.layout.slab x R).card :=
  Finset.card_le_card (Finset.inter_subset_left.trans (Finset.filter_subset ..))
def payload (R : ℝ) (x : Ω) (w : ℕ → V) (j : Fin 4) (i : ℕ) : Z (A j) V :=
  (((L j).lab x i,clip R (O.layout.b x i)),w i)
def atRoot (R : ℝ) (x : Ω) (W : Finset ℕ) (w : ℕ → V) (ok : Bool) (hr : 0 < R) (c : ℝ≥0)
    (hc : ok = true → ((O.layout.slab x R).card : ℝ) ≤ c * R) : H A V c :=
  FrozenIdent.screen ok (kept (O:=O) R x W) (payload L R x w) (lineWeight R) c <| by
    intro hx j
    change (↑((lineWeight R) * _) : ℝ) ≤ c
    rw [NNReal.coe_mul, weight_coe hr, NNReal.coe_natCast, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hr).mpr ((Nat.cast_le.mpr (kept_card x R W j)).trans (hc hx))
omit [∀ j,BorelSpace (A j)] [TopologicalSpace V] [BorelSpace V] [∀ j,CompactSpace (A j)] [∀ j,MetrizableSpace (A j)] [∀ j,Nonempty (A j)] [CompactSpace V] [MetrizableSpace V] [Nonempty V] in
@[simp] theorem atRoot_flag (R : ℝ) (x : Ω) (W : Finset ℕ) (w : ℕ → V) (ok : Bool) (hr : 0 < R) (c : ℝ≥0)
    (hc : ok = true → ((O.layout.slab x R).card : ℝ) ≤ c * R) : (atRoot L R x W w ok hr c hc).1 = ok := rfl
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem atRoot_ok (R : ℝ) (x : Ω) (W : Finset ℕ) (w : ℕ → V) (ok : Bool) (hr : 0 < R) (c : ℝ≥0)
    (hc : ok = true → ((O.layout.slab x R).card : ℝ) ≤ c * R) (hok : ok = true) (j : Fin 4) :
    unary j (atRoot L R x W w ok hr c hc) = pointLaw (kept (O:=O) R x W j) (lineWeight R) (payload L R x w j) := by
  subst ok; rfl
theorem measurable_atRoot {Y : Type*} [MeasurableSpace Y] {x : Y → Ω} (hx : Measurable x) {W : Y → Finset ℕ}
    (hW : Measurable W) {w : Y → ℕ → V} (hw : ∀ i, Measurable fun y ↦ w y i) {ok : Y → Bool}
    (hk : Measurable ok) {R : ℝ} (hr : 0 < R) (c : ℝ≥0)
    (hc : ∀ y, ok y = true → ((O.layout.slab (x y) R).card : ℝ) ≤ c * R) :
    Measurable fun y ↦ atRoot L R (x y) (W y) (w y) (ok y) hr c (hc y) := by
  apply FrozenIdent.measurable_screen _ hk measurable_const
  · intro j
    exact (measurable_of_countable (fun p : Finset ℕ × Finset ℕ ↦ p.1 ∩ p.2)).comp
      (((measurable_slotSlab R).comp hx).prodMk hW)
  · intro j i
    exact (((L j).meas i |>.comp hx).prodMk ((continuous_projIcc.measurable).comp
      (((O.layout.hb i).comp hx).div_const R))).prodMk (hw i)
structure Data (R : ℕ → ℝ) (c : ℝ≥0) where
  keep : ℕ → Ω → Finset ℕ
  meas_keep : ∀ n, Measurable (keep n)
  w : ℕ → Ω → ℕ → V
  v : ℕ → Ω → H A V c
  meas_v : ∀ n, Measurable (v n)
  cap : ∀ n, ∀ᵐ x ∂(P : Measure Ω), (v n x).1 = true → ((O.layout.slab x (R n)).card : ℝ) ≤ c * R n
  lost : ∀ᵐ x ∂(P : Measure Ω), Tendsto (fun n ↦ if (v n x).1 = true then
    (((O.layout.slab x (R n)) \ keep n x).card : ℝ) / R n else 0) atTop (𝓝 0)
  reads : ∀ n, ∀ᵐ x ∂(P : Measure Ω), (v n x).1 = true → ∀ j,
    unary j (v n x) = pointLaw (kept (O:=O) (R n) x (keep n x) j) (lineWeight (R n)) (payload L (R n) x (w n x) j)
namespace Data
variable {L} {R : ℕ → ℝ} (d : Data (V:=V) L R c)
abbrev gate (n : ℕ) : Set Ω := {x | (d.v n x).1 = true}
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem measurable_gate (n : ℕ) : MeasurableSet (d.gate n) :=
  (measurable_fst.comp (d.meas_v n)) (measurableSet_singleton true)
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem full_cap (hr : ∀ n, 0 < R n) (j : Fin 4) (n : ℕ) : ∀ᵐ x ∂(P : Measure Ω), x ∈ d.gate n →
    (slotSlab O j (R n) x).card / R n ≤ (c : ℝ) := (d.cap n).mono fun _x h hx ↦
  (div_le_iff₀ (hr n)).mpr ((Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset ..))).trans (h hx))
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem slot_lost (hr : ∀ n, 0 < R n) : ∀ᵐ x ∂(P : Measure Ω), ∀ j : Fin 4,
    Tendsto (fun n ↦ (d.gate n).indicator (fun y ↦ ((slotSlab O j (R n) y \ d.keep n y).card : ℝ) / R n) x) atTop (𝓝 0) := by
  filter_upwards [d.lost] with x hx j
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
  · exact .of_forall fun n ↦ indicator_nonneg (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (hr n).le) x
  · refine .of_forall fun n ↦ ?_
    by_cases h : (d.v n x).1 = true
    · rw [indicator_of_mem (s:=d.gate n) h,if_pos h]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.sdiff_subset_sdiff (Finset.filter_subset ..) Finset.Subset.rfl))) (hr n).le
    · rw [indicator_of_notMem (s:=d.gate n) h,if_neg h]
abbrev fullLaw (j : Fin 4) (n : ℕ) (x : Ω) : FiniteMeasure (A j × B) :=
  pointLaw (slotSlab O j (R n) x) (R n).toNNReal⁻¹ (fun i ↦ ((L j).lab x i,clip (R n) (O.layout.b x i)))
def Scores {Θ : Type*} (energy : ∀ j, Z (A j) V →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) V →ᵇ ℝ) (n : ℕ) (x : Ω) : Prop :=
  let z := payload L (R n) x (d.w n x)
  (R n)⁻¹ * (∑ j, ∑ i ∈ kept (O:=O) (R n) x (d.keep n x) j, energy j (z j i)) = 1 ∧
    ∀ θ, (R n)⁻¹ * (∑ j, ∑ i ∈ kept (O:=O) (R n) x (d.keep n x) j, test θ j (z j i)) = 0
theorem frozen {Θ : Type*} (hr : ∀ n, 0 < R n) {τ : ProbabilityMeasure (H A V c)}
    (hw : Tendsto (fun n ↦ P.map (d.meas_v n).aemeasurable) atTop (𝓝 τ))
    (target : ∀ j, FiniteMeasure (A j × B))
    (hf : ∀ᵐ x ∂(P : Measure Ω), ∀ j, Tendsto (fun n ↦ fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (energy : ∀ j, Z (A j) V →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) V →ᵇ ℝ)
    (hs : ∀ n, ∀ᵐ x ∂(P : Measure Ω), x ∈ d.gate n → d.Scores energy test n x) :
    ∀ᵐ h ∂(τ : Measure (H A V c)), h.1 = true → (∀ j, (unary j h).map Prod.fst = target j) ∧
      FrozenIdent.total unary energy h = 1 ∧ ∀ θ, FrozenIdent.total unary (test θ) h = 0 := by
  apply FrozenIdent.frozen_gate P d.meas_v hw ContinuousMap.fst unary (fun _ ↦ ContinuousMap.fst) target
    (fun n x j ↦ slotSlab O j (R n) x) (fun n x ↦ kept (O:=O) (R n) x (d.keep n x))
    (lineWeight ∘ R) (fun n x ↦ payload L (R n) x (d.w n x)) energy test
  · filter_upwards [hf] with x hx j
    apply (hx j).congr; intro n
    simp only [fullLaw, Function.comp_apply, weight_eq (hr n)]; rfl
  · filter_upwards [d.slot_lost hr] with x hx j
    apply (hx j).congr; intro n
    simp only [Function.comp_apply, ContinuousMap.fst_apply, kept, Finset.sdiff_inter_self_left, weight_coe (hr n)]
    by_cases he : (d.v n x).1 = true
    · rw [indicator_of_mem (s:=d.gate n) he,if_pos he,div_eq_mul_inv,mul_comm]
    · rw [indicator_of_notMem (s:=d.gate n) he,if_neg he]
  · intro n; filter_upwards [d.reads n,hs n] with x hx hq hh
    exact ⟨fun j ↦ ⟨Finset.inter_subset_left,hx hh j⟩, by simpa only [Scores, Function.comp_apply, weight_coe (hr n)] using hq hh⟩
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem ambient_fst_of_boxed (h : H A V c) (j : Fin 4) (target : FiniteMeasure (A j × B))
    (ht : (unary j h).map Prod.fst = target) :
    (ambient j h).toMeasure.fst = target.toMeasure.map (forgetBox j) := by
  change (((unary j h).toMeasure.map (liftRead j)).map Prod.fst) = _
  rw [Measure.map_map measurable_fst (liftRead j).continuous.measurable, ← ht,
    FiniteMeasure.toMeasure_map, Measure.map_map (forgetBox j).continuous.measurable measurable_fst]
  rfl
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem unmark_of_boxed (h : H A V c) (j : Fin 4) (target : FiniteMeasure (A j × B))
    (ht : (unary j h).map Prod.fst = target) :
    (unary j h).map (unmark j) = target.map (forgetBox j) := by
  apply FiniteMeasure.toMeasure_injective
  rw [← ht]; simp only [FiniteMeasure.toMeasure_map, Measure.map_map (forgetBox j).continuous.measurable measurable_fst]
  rfl
omit [∀ j, CompactSpace (A j)] [∀ j, MetrizableSpace (A j)] [∀ j, Nonempty (A j)] [Nonempty V] in
theorem ambient_reads (hr : ∀ n, 0 < R n) (j : Fin 4) (n : ℕ) : ∀ᵐ x ∂(P : Measure Ω).restrict (d.gate n),
    ambient j (d.v n x) = ((L j).cut (R n) x (d.keep n x) (d.w n x)).retained.scaled (R n) (lineWeight (R n)) := by
  apply (ae_restrict_iff' (d.measurable_gate n)).mpr
  filter_upwards [d.reads n] with x h hx
  change (unary j (d.v n x)).map (liftRead j) = _
  rw [h hx j, map_pointLaw _ _ _ (liftRead j) (liftRead j).continuous.measurable]
  apply FiniteMeasure.toMeasure_injective
  change (lineWeight (R n)) • _ = (lineWeight (R n)) • _
  congr 1; apply Finset.sum_congr rfl; intro i hi
  have hb := ((Ordinary29.Layout.mem_slab O.layout).mp (Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).1).2
  change Measure.dirac ((((L j).lab x i,(clip _ _ : ℝ))),d.w n x i) = Measure.dirac (((L j).lab x i,(R n)⁻¹ * O.layout.b x i),d.w n x i)
  rw [coe_clip (hr n) hb, div_eq_mul_inv,mul_comm]
abbrev pairInput (hr : ∀ n, 0 < R n) (D : Set Plane) (j l : Fin 4)
    (hmean : (∫⁻ x, unitCount (L j) (L l) x ∂(P : Measure Ω)) ≠ ∞) :=
  gatedInput (L j) (L l) hr D d.measurable_gate hmean d.keep d.meas_keep d.w d.w c.coe_nonneg
    (fun n ↦ ((d.full_cap hr j n).and (d.full_cap hr l n)).mono fun _x hx h ↦ ⟨hx.1 h,hx.2 h⟩)
    (fun i _ ↦ (d.slot_lost hr).mono fun _x hx ↦ hx i)
def pairScreen [StandardBorelSpace V] (hr : ∀ n, 0 < R n) {D : Set Plane} (hbd : volume (frontier D) = 0) (j l : Fin 4)
    (sep : ∀ a b, m j a ≠ m l b) (hmean : (∫⁻ x, unitCount (L j) (L l) x ∂(P : Measure Ω)) ≠ ∞)
    {τ : ProbabilityMeasure (H A V c)} (hw : Tendsto (fun n ↦ P.map (d.meas_v n).aemeasurable) atTop (𝓝 τ))
    (ν : ∀ j, Measure (A j)) [∀ j, SFinite (ν j)] (ht : ∀ᵐ h ∂(τ : Measure (H A V c)), h.1 = true → ∀ i,
      (ambient i h).toMeasure.fst = (ν i).prod (volume.restrict (Icc (-1:ℝ) 1))) :
    PairAperture.Screen (H A V c) (d.pairInput hr D j l hmean) sep := by
  let τ' := τ.toFiniteMeasure.restrict success
  have hmarg (i : Fin 4) : ∀ᵐ h ∂(τ' : Measure (H A V c)), (ambient i h).toMeasure.fst =
      (ν i).prod (volume.restrict (Icc (-1:ℝ) 1)) :=
    (ae_restrict_iff' success_clopen.isClosed.measurableSet).mpr (ht.mono fun _h H hh ↦ H hh i)
  exact ⟨d.v,d.meas_v,τ',FrozenIdent.restrict_flag P d.v d.meas_v hw ContinuousMap.fst,
    ambient j, ambient l,d.ambient_reads hr j,d.ambient_reads hr l,
    crossings_null_aperture τ' _ _ _ _ sep (fun _ ↦ ν j) (fun _ ↦ ν l) measurableSet_Icc measurableSet_Icc
      (hmarg j) (hmarg l) isClosed_frontier.measurableSet hbd⟩
theorem pinned {Θ : Type*} (hr : ∀ n, 0 < R n) {τ : ProbabilityMeasure (H A V c)}
    (hw : Tendsto (fun n ↦ P.map (d.meas_v n).aemeasurable) atTop (𝓝 τ))
    (target : ∀ j, FiniteMeasure (A j × B))
    (hf : ∀ᵐ x ∂(P : Measure Ω), ∀ j, Tendsto (fun n ↦ fullLaw (L:=L) (R:=R) j n x) atTop (𝓝 (target j)))
    (ν : ∀ j, FiniteMeasure (A j)) (ht : ∀ j, (target j).toMeasure.map (forgetBox j) =
      (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1)))
    (energy : ∀ j, Z (A j) V →ᵇ ℝ) (test : Θ → ∀ j, Z (A j) V →ᵇ ℝ)
    (hs : ∀ n, ∀ᵐ x ∂(P : Measure Ω), x ∈ d.gate n → d.Scores energy test n x) :
    ∀ᵐ h ∂(τ : Measure (H A V c)), h.1 = true →
      (∀ j, (unary j h).map (unmark j) = (ν j).prod (⟨volume.restrict (Icc (-1:ℝ) 1), inferInstance⟩ : FiniteMeasure ℝ)) ∧
      FrozenIdent.total unary energy h = 1 ∧ (∀ θ, FrozenIdent.total unary (test θ) h = 0) ∧
      (∀ j, (ambient j h).toMeasure.fst = (ν j).toMeasure.prod (volume.restrict (Icc (-1:ℝ) 1))) := by
  filter_upwards [d.frozen hr hw target hf energy test hs] with h H hh
  obtain ⟨hun,hen,hdot⟩ := H hh
  exact ⟨fun j ↦ (unmark_of_boxed h j _ (hun j)).trans (FiniteMeasure.toMeasure_injective (ht j)),
    hen,hdot,fun j ↦ (ambient_fst_of_boxed h j _ (hun j)).trans (ht j)⟩
end Data
end Erdos101.StageScreen20
