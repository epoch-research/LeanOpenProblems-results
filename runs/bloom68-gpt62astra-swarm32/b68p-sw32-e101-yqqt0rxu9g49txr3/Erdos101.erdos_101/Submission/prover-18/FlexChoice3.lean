import Submission.CompactChoice3
import Submission.FlexVolume3
/-! # Measurable determinant charts for bounded scalar flexes on countable labels
-/
noncomputable section
namespace FlexChoice3
open FlexBasis3 FlexVolume3 CompactChoice3 Set MeasureTheory TopologicalSpace
abbrev UnitVal := Set.Icc (-1 : ℝ) 1
abbrev Vec := ℕ → UnitVal
abbrev Tuple (k : ℕ) := Fin k → Vec
abbrev LabelFrame (k : ℕ) := Fin k → ℕ → ℝ
abbrev Pivot (k : ℕ) := Fin k → ℕ
def readVec (v : Vec) : ℕ → ℝ := fun i => v i
def readTuple {k : ℕ} (v : Tuple k) : LabelFrame k := fun j => readVec (v j)
private def zeroVal : UnitVal := ⟨0, by norm_num⟩
private instance : Inhabited UnitVal := ⟨zeroVal⟩
theorem continuous_readTuple (k : ℕ) : Continuous (@readTuple k) :=
  continuous_pi fun j => continuous_pi fun i => continuous_subtype_val.comp
    ((continuous_apply i).comp (continuous_apply j))
structure Problem (X : Type*) [MeasurableSpace X] where
  H : X → Submodule ℝ (ℕ → ℝ)
  r : ℕ → X → Vec → ℝ
  r_meas : ∀ n v, Measurable (fun x => r n x v)
  r_cont : ∀ n x, Continuous (r n x)
  r_test : ∀ x v, readVec v ∈ H x ↔ ∀ n, r n x v = 0
variable {X : Type*} [MeasurableSpace X] (P : Problem X)
namespace Problem
def tests (k : ℕ) (n : ℕ) (x : X) (u : Tuple k) : ℝ := ∑ j, |P.r n x (u j)|
lemma measurable_tests {k : ℕ} (n : ℕ) (u : Tuple k) : Measurable (fun x => P.tests k n x u) :=
  Finset.measurable_sum _ (fun _ _ => (P.r_meas ..).abs)
lemma continuous_tests (k n : ℕ) (x : X) : Continuous (P.tests k n x) :=
  continuous_finsetSum _ (fun j _ => ((P.r_cont n x).comp (continuous_apply j)).abs)
lemma mem_fiber_iff {k : ℕ} {x : X} {u : Tuple k} :
    u ∈ fiber (P.tests k) x ↔ ∀ j, readTuple u j ∈ cubeBall (P.H x) := by
  constructor
  · intro h j
    refine ⟨(P.r_test _ _).2 ?_, fun i => abs_le.2 (u j i).2⟩
    intro n
    exact abs_eq_zero.mp (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (fun a => abs_nonneg (P.r n x (u a)))).mp (h n)) j)
  · intro h n
    apply Finset.sum_eq_zero
    intro j _
    exact abs_eq_zero.mpr ((P.r_test _ _).mp (h j).1 n)
lemma lift_tuple {k : ℕ} {x : X} {f : LabelFrame k} (hf : ∀ j, f j ∈ cubeBall (P.H x)) :
    ∃ u ∈ fiber (P.tests k) x, readTuple u = f := by
  let u : Tuple k := fun j i => ⟨f j i, abs_le.mp ((hf j).2 i)⟩
  exact ⟨u,P.mem_fiber_iff.mpr hf,rfl⟩
lemma fiber_nonempty (k : ℕ) (x : X) : (fiber (P.tests k) x).Nonempty := by
  obtain ⟨u,hu,_⟩ := P.lift_tuple (k := k) (x := x) (f := fun _ => 0)
    (fun _ => ⟨(P.H x).zero_mem, fun _ => by simp⟩)
  exact ⟨u,hu⟩
def peak {k : ℕ} (b : Pivot k) (x : X) :=
  value (P.tests k) (fun _ u => |minor (readTuple u) b|) x
private lemma continuous_objective {k : ℕ} (b : Pivot k) :
    Continuous (fun u : Tuple k => |minor (readTuple u) b|) :=
  (continuous_minor (G := @readTuple k) (B := fun _ => b) fun i j => continuous_subtype_val.comp
    ((continuous_apply (b i)).comp (continuous_apply j))).abs
lemma measurable_peak {k : ℕ} (b : Pivot k) : Measurable (P.peak b) := by
  let := metrizableSpaceMetric (Tuple k)
  exact measurable_value (g := fun _ u => |minor (readTuple u) b|) (fun n u => P.measurable_tests n u) (P.continuous_tests k)
    (fun _ => measurable_const) (fun _ => continuous_objective b)
lemma active_iff_pos {k : ℕ} (b : Pivot k) (x : X) :
    Active (cubeBall (P.H x)) b ↔ 0 < P.peak b x := by
  constructor
  · rintro ⟨f,hf,hn⟩
    obtain ⟨u,hu,rfl⟩ := P.lift_tuple hf
    exact (abs_pos.mpr hn).trans_le (le_value (P.continuous_tests k) (fun _ => continuous_objective b) hu)
  · intro hp
    obtain ⟨u,hu,hv,_⟩ := value_attained (P.continuous_tests k) (fun _ => continuous_objective b) (P.fiber_nonempty k x)
    exact ⟨readTuple u,P.mem_fiber_iff.mp hu,abs_pos.mp (hp.trans_eq hv)⟩
def reaches (k : ℕ) (x : X) := ∃ b : Pivot k, Active (cubeBall (P.H x)) b
def rankSet (k : ℕ) := {x | P.reaches k x ∧ RankLE (cubeBall (P.H x)) k}
lemma measurableSet_reaches (k : ℕ) : MeasurableSet {x | P.reaches k x} := by
  simp only [reaches,ofPred_exists]
  apply MeasurableSet.iUnion
  intro b
  simpa only [P.active_iff_pos] using (measurableSet_lt (g := P.peak b) (f := fun _ => (0:ℝ)) measurable_const (P.measurable_peak b))
lemma rankLE_iff_not {k : ℕ} (x : X) : RankLE (cubeBall (P.H x)) k ↔ ¬ P.reaches (k+1) x := by
  classical
  constructor
  · rintro h ⟨b,f,hf,hn⟩; exact hn (h _ hf _)
  · intro h f hf b; by_contra hn; exact h ⟨b,f,hf,hn⟩
lemma measurableSet_rankSet (k : ℕ) : MeasurableSet (P.rankSet k) := by
  change MeasurableSet {x | P.reaches k x ∧ RankLE (cubeBall (P.H x)) k}
  simp only [P.rankLE_iff_not]
  exact (P.measurableSet_reaches k).inter (P.measurableSet_reaches (k+1)).compl
lemma exists_pivot (k : ℕ) : ∃ p : X → Pivot k, Measurable p ∧
    ∀ x, P.reaches k x → Active (cubeBall (P.H x)) (p x) := by
  classical
  obtain ⟨s,hs⟩ := exists_surjective_nat (Pivot k)
  let Q : X → ℕ → Prop := fun x n => 0 < P.peak (s n) x ∨ ¬P.reaches k x
  have hm (n : ℕ) : MeasurableSet {x | Q x n} :=
    (measurableSet_lt measurable_const (P.measurable_peak (s n))).union (P.measurableSet_reaches k).compl
  have ex x : ∃ n, Q x n := by
    by_cases h : P.reaches k x
    · obtain ⟨b,hb⟩ := h
      obtain ⟨n,rfl⟩ := hs b
      exact ⟨n,Or.inl ((P.active_iff_pos ..).1 hb)⟩
    · exact ⟨0,Or.inr h⟩
  refine ⟨fun x => s (Nat.find (ex x)),(measurable_of_countable s).comp (measurable_find ex hm),fun x hx => ?_⟩
  exact (P.active_iff_pos ..).2 ((Nat.find_spec (ex x)).resolve_right (not_not_intro hx))
lemma measurable_eval_at {Y : Type*} [MeasurableSpace Y] {f : X → ℕ → Y}
    (hf : ∀ i, Measurable (fun x => f x i)) {p : X → ℕ} (hp : Measurable p) :
    Measurable (fun x => f x (p x)) :=
  (measurable_from_prod_countable_left (f := fun z : X × ℕ => f z.1 z.2) hf).comp (measurable_id.prodMk hp)
theorem exists_auerbach (k : ℕ) : ∃ g : X → LabelFrame k, Measurable g ∧
    ∀ x ∈ P.rankSet k, IsAuerbach (cubeBall (P.H x)) (g x) := by
  let := metrizableSpaceMetric (Tuple k)
  obtain ⟨p,hp,hact⟩ := P.exists_pivot k
  let E : X → Tuple k → ℝ := fun x u => |minor (readTuple u) (p x)|
  have hm u : Measurable (fun x => E x u) :=
    (measurable_minor (G := fun _ => readTuple u) (B := p) (fun i j =>
      (measurable_of_countable (readTuple u j)).comp (hp.eval (a := i)))).abs
  have hc x : Continuous (E x) := continuous_objective (p x)
  obtain ⟨s,hs,hsel,_⟩ := exists_measurable_argmax (fun n u => P.measurable_tests n u) (P.continuous_tests k)
    hm hc (fun _ _ => zeroVal)
  refine ⟨fun x => readTuple (s x), (continuous_readTuple k).measurable.comp hs, fun x hx => ?_⟩
  obtain ⟨hf,hmax⟩ := hsel x (P.fiber_nonempty k x)
  have hmax' : AtMax (cubeBall (P.H x)) (readTuple (s x)) (p x) := by
    intro f hg
    obtain ⟨u,hu,rfl⟩ := P.lift_tuple hg
    exact (le_value (P.continuous_tests k) hc hu).trans_eq hmax.symm
  exact isAuerbach_of_atMax hx.2 (P.mem_fiber_iff.mp hf) (minor_ne_zero_of_atMax hmax' (hact _ hx.1)) hmax'
lemma exists_mem_rankSet (x : X) (hf : ∃ k, RankLE (cubeBall (P.H x)) k) : ∃ k, x ∈ P.rankSet k := by
  classical
  refine ⟨Nat.find hf, ?_, Nat.find_spec hf⟩
  rcases he : Nat.find hf with _ | k
  · refine ⟨fun _ => 0, fun _ => 0, fun j => j.elim0, ?_⟩
    simp
  · by_contra hx
    have hlt : k < Nat.find hf := by omega
    exact Nat.find_min hf hlt ((P.rankLE_iff_not x).2 hx)
lemma cube_comp (x y : X) (e : ℕ ≃ ℕ) (he : ∀ w, w ∘ e ∈ P.H y ↔ w ∈ P.H x) (w : ℕ → ℝ) :
    w ∘ e ∈ cubeBall (P.H y) ↔ w ∈ cubeBall (P.H x) := by
  refine ⟨fun h => ⟨(he _).mp h.1,fun i => ?_⟩,fun h => ⟨(he _).mpr h.1,fun i => h.2 (e i)⟩⟩
  simpa using h.2 (e.symm i)
lemma rankSet_congr (k : ℕ) {x y : X} (e : ℕ ≃ ℕ) (he : ∀ w, w ∘ e ∈ P.H y ↔ w ∈ P.H x) :
    y ∈ P.rankSet k ↔ x ∈ P.rankSet k := by
  have hC : cubeBall (P.H y) = relabelClass e (cubeBall (P.H x)) := by
    ext w
    simpa [relabelClass,Function.comp_assoc] using P.cube_comp x y e he (w ∘ e.symm)
  simp only [rankSet, mem_ofPred_eq, reaches, hC, rankLE_relabel_iff, active_relabel_iff]
  constructor
  · rintro ⟨⟨b,hb⟩,hr⟩; exact ⟨⟨_,hb⟩,hr⟩
  · rintro ⟨⟨b,hb⟩,hr⟩; exact ⟨⟨e.symm ∘ b,by simpa [← Function.comp_assoc] using hb⟩,hr⟩
theorem exists_ae_rankSet {G : Type*} [VAdd G X] (μ : Measure X) [NeZero μ] [ErgodicVAdd G X μ]
    (hfinite : ∀ᵐ x ∂μ, ∃ k, RankLE (cubeBall (P.H x)) k)
    (hcov : ∀ t : G, ∀ᵐ x ∂μ, ∃ e : ℕ ≃ ℕ, ∀ w, w ∘ e ∈ P.H (t +ᵥ x) ↔ w ∈ P.H x) :
    ∃ k, ∀ᵐ x ∂μ, x ∈ P.rankSet k := by
  classical
  by_contra hn
  rw [not_exists] at hn
  have hnull (k : ℕ) : ∀ᵐ x ∂μ, x ∉ P.rankSet k := by
    apply Or.resolve_left (Filter.eventuallyConst_set.mp
      (ErgodicVAdd.aeconst_of_forall_preimage_vadd_ae_eq (G := G) (μ := μ) (P.measurableSet_rankSet k) ?_)) (hn k)
    intro t
    filter_upwards [hcov t] with x hx
    obtain ⟨e,he⟩ := hx
    exact propext (P.rankSet_congr k e he)
  have hy := (ae_all_iff.2 hnull).and hfinite
  obtain ⟨x,hbad,hf⟩ := hy.exists
  obtain ⟨k,hk⟩ := P.exists_mem_rankSet x hf
  exact hbad k hk
end Problem
end FlexChoice3
