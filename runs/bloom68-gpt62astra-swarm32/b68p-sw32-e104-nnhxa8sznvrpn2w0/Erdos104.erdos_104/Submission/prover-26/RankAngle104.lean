import Submission.RankParallel104

/-! # Uniform speed and angle selection for the stationary marked array -/
namespace Erdos104.RankParallel
open ParallelDrift Filter MeasureTheory Finset

/-- Euclidean norm in the rank coordinates (as distinct from the prod max norm). -/
noncomputable def speed (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1^2+u.2^2)

def dot (u v : ℝ × ℝ) : ℝ := u.1*v.1 + u.2*v.2

noncomputable def cosAbs (u v : ℝ × ℝ) : ℝ := |dot u v| / (speed u * speed v)

theorem square_speed (u : ℝ × ℝ) : (speed u)^2 = u.1^2+u.2^2 := Real.sq_sqrt (by positivity)

theorem speed_pos_of_det {u v : ℝ × ℝ} (h : det u v ≠ 0) : 0 < speed u ∧ 0 < speed v := by
  have hf (a b : ℝ × ℝ) (h : det a b ≠ 0) : 0 < speed a := by
    apply Real.sqrt_pos.mpr; by_contra! hz
    have h1 : a.1 = 0 := by nlinarith [sq_nonneg a.1, sq_nonneg a.2, sq_eq_zero_iff.mp (show a.1^2=0 by nlinarith [sq_nonneg a.1, sq_nonneg a.2])]
    have h2 : a.2 = 0 := by apply sq_eq_zero_iff.mp; nlinarith [sq_nonneg a.1,sq_nonneg a.2]
    exact h (by simp [det,h1,h2])
  exact ⟨hf _ _ h,hf v u (by intro he; apply h; dsimp [det] at *; nlinarith)⟩

theorem cosAbs_lt_one {u v : ℝ × ℝ} (h : det u v ≠ 0) : cosAbs u v < 1 := by
  obtain ⟨hp,hq⟩ := speed_pos_of_det h
  apply (div_lt_one (mul_pos hp hq)).mpr
  apply lt_of_pow_lt_pow_left₀ (n:=2) (by positivity)
  calc
    |dot u v|^2 = (dot u v)^2 := sq_abs _
    _ < (dot u v)^2 + (det u v)^2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero h)
    _ = (speed u * speed v)^2 := by rw [mul_pow,square_speed,square_speed]; unfold dot det; ring

/-- A symmetric site test with constants common to the whole retained mask. -/
def Cut (N : ℕ) (u : Fin 3 → ℝ × ℝ) : Prop :=
  (∀ i, 1/N ≤ speed (u i) ∧ speed (u i) ≤ N) ∧
  (∀ i j, i ≠ j → cosAbs (u i) (u j) ≤ 1 - 1/N)

theorem cut_mono {u : Fin 3 → ℝ × ℝ} {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (h : Cut M u) : Cut N u := by
  have hp : (0:ℝ) < M := by exact_mod_cast hM
  have hle : (M:ℝ) ≤ N := by exact_mod_cast hMN
  have hm : 1/(N:ℝ) ≤ 1/M := one_div_le_one_div_of_le hp hle
  exact ⟨fun i => ⟨hm.trans (h.1 i).1,((h.1 i).2).trans hle⟩,fun i j hij => (h.2 _ _ hij).trans (by linarith)⟩

private theorem eventual_inv_nat_le {x : ℝ} (hx : 0 < x) : ∀ᶠ n : ℕ in atTop, 1/(n:ℝ) ≤ x :=
  (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hx).mono (fun _ h => h.le)

theorem exists_cut (u : Fin 3 → ℝ × ℝ) (h : ∀ i j, i ≠ j → det (u i) (u j) ≠ 0) :
    ∃ N : ℕ, 2 ≤ N ∧ Cut N u := by
  have hp (i : Fin 3) : 0 < speed (u i) := by
    obtain ⟨j,hj⟩ := exists_ne i
    exact (speed_pos_of_det (h _ _ hj.symm)).1
  have lo i := eventual_inv_nat_le (hp i)
  have hi (i : Fin 3) : ∀ᶠ n : ℕ in atTop, speed (u i) ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have co (i j : Fin 3) : ∀ᶠ n : ℕ in atTop, i ≠ j → cosAbs (u i) (u j) ≤ 1 - 1/n := by
    by_cases hij : i = j
    · simp [hij]
    have hp' := cosAbs_lt_one (h _ _ hij)
    exact (eventual_inv_nat_le (sub_pos.mpr hp')).mono (fun n hn _ => by linarith)
  have hc : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → cosAbs (u i) (u j) ≤ 1-1/n :=
    eventually_all.mpr fun i => eventually_all.mpr (co i)
  apply Filter.Eventually.exists (f := atTop)
  filter_upwards [eventually_ge_atTop 2,eventually_all.mpr lo,eventually_all.mpr hi,hc] with n hn hnl hnh hnc
  exact ⟨hn, fun i => ⟨hnl i,hnh i⟩,hnc⟩

theorem measurable_cut {Ω : Type*} [MeasurableSpace Ω] {u : Ω → Fin 3 → ℝ × ℝ}
    (h : ∀ i, Measurable (fun ω => u ω i)) (N : ℕ) : MeasurableSet {ω | Cut N (u ω)} := by
  have hs i : Measurable (fun ω => speed (u ω i)) := by unfold speed; fun_prop
  have hc i j : Measurable (fun ω => cosAbs (u ω i) (u ω j)) := by unfold cosAbs dot; fun_prop
  simp only [Cut,Set.ofPred_and,Set.ofPred_forall]
  refine (MeasurableSet.iInter fun i => (measurableSet_le measurable_const (hs i)).inter
    (measurableSet_le (hs i) measurable_const)).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => measurableSet_le (hc i j) measurable_const)

/-- Positive origin activity plus the stationary-array transversality conclusion gives
a *single uniform* cutoff of positive mass, simultaneously for all three strands. -/
theorem uniform_cut {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a : Set Ω)
    (u : Ω → Fin 3 → ℝ × ℝ) (ha : 0 < μ a)
    (h : ∀ i j, i ≠ j → μ {ω | ω ∈ a ∧ det (u ω i) (u ω j) = 0} = 0) :
    ∃ N : ℕ, 2 ≤ N ∧ 0 < μ {ω | ω ∈ a ∧ Cut N (u ω)} := by
  classical
  let F := ⋃ (i : Fin 3) (j : Fin 3) (_ : i ≠ j), {ω | ω ∈ a ∧ det (u ω i) (u ω j) = 0}
  have hF : μ F = 0 := measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null (h i j)
  let B (N : ℕ) := {ω | ω ∈ a ∧ Cut N (u ω)}
  have sub : a ⊆ F ∪ ⋃ N : ℕ, B (N+2) := by
    intro ω hω
    by_cases hf : ω ∈ F
    · exact Or.inl hf
    · have hd (i j : Fin 3) (hij : i ≠ j) : det (u ω i) (u ω j) ≠ 0 := by
        intro he
        apply hf
        exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hij,hω,he⟩⟩⟩
      obtain ⟨N,hN,hc⟩ := exists_cut (u ω) hd
      refine Or.inr (Set.mem_iUnion.mpr ⟨N-2,hω,?_⟩)
      simpa [Nat.sub_add_cancel hN] using hc
  have hbig : μ (⋃ N : ℕ, B (N+2)) ≠ 0 := fun hh => ha.ne' (measure_mono_null sub (measure_union_null hF hh))
  obtain ⟨N,hp⟩ := exists_measure_pos_of_not_measure_iUnion_null hbig
  exact ⟨N+2,by omega,hp⟩

/-- Interpret a velocity in a genuine Euclidean rank plane, as needed by radial projections. -/
noncomputable def toPlane (w : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1,w.2]

@[simp] theorem norm_toPlane (u : ℝ × ℝ) : ‖toPlane u‖ = speed u := by
  simp [toPlane, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, speed]

@[simp] theorem inner_toPlane (u v : ℝ × ℝ) : inner ℝ (toPlane u) (toPlane v) = dot u v := by
  simp [toPlane, PiLp.inner_apply, Fin.sum_univ_two, dot, mul_comm]

theorem direction_toPlane (u v : ℝ × ℝ) :
    |inner ℝ (‖toPlane u‖⁻¹ • toPlane u) (‖toPlane v‖⁻¹ • toPlane v)| = cosAbs u v := by
  simp only [real_inner_smul_left,real_inner_smul_right,inner_toPlane,abs_mul,abs_inv,
    norm_toPlane,cosAbs,div_eq_inv_mul, abs_of_nonneg (show 0 ≤ speed u from Real.sqrt_nonneg _), abs_of_nonneg (show 0 ≤ speed v from Real.sqrt_nonneg _)]
  ring

@[simp] theorem norm_complex (u : ℝ × ℝ) : ‖(⟨u.1,u.2⟩ : ℂ)‖ = speed u := by
  simp [Complex.norm_def,Complex.normSq_apply,speed,pow_two]

/-- In a stationary rank-site model with true successor strands, intersect the three
strict transversality conditions and select one positive-mass symmetric site mask. -/
theorem uniform_cut_of_sample {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Ω → Sample ι) (hobs : Observable D) (T : Cell → Ω → Ω)
    (hT : ∀ p, MeasurePreserving (T p) μ μ) (hshift : ∀ p, ∀ᵐ ω ∂μ, SameFrame (D (T p ω)) (D ω) p)
    {co : ℕ} (hvalid : ∀ᵐ ω ∂μ, (D ω).Valid co)
    (hdrift : ∀ᵐ ω ∂μ, (D ω).active 0 → ∀ i, Drifts ((D ω).future 0 i) 0 ((D ω).vel 0 i))
    (ha : 0 < μ {ω | (D ω).active 0}) :
    ∃ N : ℕ, 2 ≤ N ∧ 0 < μ {ω | (D ω).active 0 ∧ Cut N ((D ω).vel 0)} :=
  uniform_cut μ {ω | (D ω).active 0} (fun ω => (D ω).vel 0) ha (fun _ _ => det_null μ D hobs T hT hshift hvalid hdrift)

end Erdos104.RankParallel
