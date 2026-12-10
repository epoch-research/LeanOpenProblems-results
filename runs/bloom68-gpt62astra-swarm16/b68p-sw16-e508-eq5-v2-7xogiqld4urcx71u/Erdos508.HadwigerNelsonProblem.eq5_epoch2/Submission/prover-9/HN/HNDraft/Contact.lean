import Submission.HN.HNDraft.MeasCycle
import Submission.HN11.ExactGood

/-! Positivity, connectivity and support of the physical contact graph. -/
noncomputable section
namespace HNPhysical
open MeasureTheory Filter Set Metric HNProfile HNGrid HNFlat
open scoped Topology

lemma rad_eq_slice (f : ℂ → ℝ) (t r : ℝ) : rad f t r = HN11.slice f t r := by
  simp only [rad,point,cis,HN11.slice,HN11.cis,mul_comm Complex.I]

lemma score_eq_score₁₁ {f : ℂ → ℝ} (hf : BddDisk f) (g : ℂ → ℝ) (t : ℝ) :
    score f g t = HN11.score f g t := by simp only [score_full hf,rad_eq_slice,HN11.score]

lemma mass_pos_iff (p : Partition) (i : Fin 5) : 0 < partitionData.m p i ↔ 0 < HN11.rawMass (p.f i) := by
  change 0 < _ / Real.pi ↔ 0 < (∫ z, p.f i z ∂Bμ)
  simp [div_pos_iff_of_pos_right Real.pi_pos]

private lemma chain_of_walk (p : Partition) {a b : {i // 0 < HN11.rawMass (p.f i)}}
    (w : (HN11.goodOnActive p.f).Walk a b) :
    ∃ l, Chain (partitionData.good ang p).Adj a.val l b.val ∧ ∀ k ∈ a.val::l, 0 < partitionData.m p k := by
  induction w with
  | @nil a => exact ⟨[], rfl, by simpa using (mass_pos_iff p a.val).mpr a.property⟩
  | @cons a b c h _ ih =>
    obtain ⟨l,h1,h2⟩ := ih
    refine ⟨b.val::l,⟨⟨fun e ↦ h.1 (Subtype.ext e),?_⟩,h1⟩,?_⟩
    · change ∀ᵐ t ∂ang, 0 < score (p.f a.val) (p.f b.val) t
      simp only [score_eq_score₁₁ (p.bdd a.val)]
      exact h.2
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (mass_pos_iff p a.val).mpr a.property
      · exact h2 _ hk

/-- For every true disk partition, the positive-mass colors are connected by
pairs whose unnormalized Radon score is strictly positive for a.e. normal. -/
theorem positiveConnected : partitionData.PositiveConnected ang := by
  intro p i j hi hj
  let a := (⟨i,(mass_pos_iff p i).mp hi⟩ : {k // 0 < HN11.rawMass (p.f k)})
  let b := (⟨j,(mass_pos_iff p j).mp hj⟩ : {k // 0 < HN11.rawMass (p.f k)})
  obtain ⟨w⟩ := HN11.goodOnActive_preconnected p.f
    (fun k ↦ ⟨(p.bdd k).meas, (p.bdd k).range, (p.bdd k).zero⟩) p.total a b
  exact chain_of_walk p w

lemma score_zero_of_mass {p : Partition} {i j : Fin 5} (h : ¬ 0 < partitionData.m p i) :
    score (p.f i) (p.f j) =ᵐ[ang] 0 := by
  have hfi := p.bdd i; have hfj := p.bdd j
  have h0 := le_antisymm (le_of_not_gt (mt (mass_pos_iff p i).mpr h))
    (integral_nonneg (μ := Bμ) fun z ↦ (hfi.range z).1)
  have hi : p.f i =ᵐ[Bμ] 0 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun z ↦ (hfi.range z).1) (memLp_one_iff_integrable.mp (hfi.unitMass.memLp 1))).mp h0
  have hp : ∀ᵐ v ∂Bμ.prod Bμ, p.f i v.1 = 0 := Measure.quasiMeasurePreserving_fst.ae hi
  apply (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t ↦ integral_nonneg
    (μ := Jμ) fun s ↦ mul_nonneg (hfi.rad_nonneg t s) (hfj.rad_nonneg t s)) (score_int hfi hfj)).mp
  have he := (integral_prod _ (rprod_int hfi hfj)).symm.trans (bilinear_real hfi hfj)
  apply he.trans
  apply integral_eq_zero_of_ae
  filter_upwards [hp] with v hv; simp [hv]

@[simp] lemma ang_real_univ : ang.real univ = 2 * Real.pi := by
  rw [measureReal_def,ang,Measure.restrict_apply_univ,angles,Real.volume_Ioo,ENNReal.toReal_ofReal]
  · ring
  · linarith [Real.pi_pos]

/-- Each endpoint of a robust graph edge is physically represented if the
error does not exceed one full turn. -/
theorem robust_mass_pos {p : Partition} {t err : ℝ} (ht : 0 ≤ t) (he : err ≤ 2*Real.pi) {i j : Fin 5}
    (h : (partitionData.robust ang p t err).Adj i j) : 0 < partitionData.m p i ∧ 0 < partitionData.m p j := by
  suffices ∀ k l, (partitionData.robust ang p t err).Adj k l → 0 < partitionData.m p k from
    ⟨this i j h, this j i h.symm⟩
  intro k l hkl
  by_contra hn
  have hs : {s | score (p.f k) (p.f l) s ≤ t} =ᵐ[ang] univ := by
    filter_upwards [score_zero_of_mass (j := l) hn] with s hs
    exact propext ⟨fun _ ↦ mem_univ s,fun _ ↦ (show score (p.f k) (p.f l) s ≤ t by simpa only [hs,Pi.zero_apply] using ht)⟩
  have heq := congrArg ENNReal.toReal hs.measure_eq
  have hbad := hkl.2
  change ang.real {s | score (p.f k) (p.f l) s ≤ t} < err at hbad
  change ang.real _ = ang.real univ at heq
  rw [heq,ang_real_univ] at hbad
  exact he.not_gt hbad

/-- A cyclic disk tangent, for prescribed Borel representatives of a single
coloring. Clamping the error to one period guarantees the two endpoint masses
are positive even when the client's requested angular error is large. -/
structure ContactRoot {c : ℂ → Fin 5} (R : Regions c) (err : ℝ) where
  t : ℝ
  q : Partition
  r : ℕ → ℝ
  a : ℕ → ℂ
  x : ℂ
  t_pos : 0 < t
  r_pos : ∀ n, 0 < r n
  r_zero : Tendsto r atTop (𝓝[>] 0)
  a_in : ∀ n, a n ∈ HNMesh.Q
  a_lim : Tendsto a atTop (𝓝 x)
  x_in : x ∈ HNMesh.Q
  diskTests : ∀ i, Tests Bμ (fun n ↦ field (R.S i) (r n) (a n)) (q.f i)
  cyclic : ¬(partitionData.robust ang q t (min err (2*Real.pi))).IsAcyclic

namespace ContactRoot
variable {c : ℂ → Fin 5} {R : Regions c} {err : ℝ} (D : ContactRoot R err)

abbrev graph := partitionData.robust ang D.q D.t (min err (2*Real.pi))

lemma bad_normals {i j : Fin 5} (h : D.graph.Adj i j) : ang.real {s | score (D.q.f i) (D.q.f j) s ≤ D.t} < err :=
  h.2.trans_le (min_le_left ..)

lemma mass_pos {i j : Fin 5} (h : D.graph.Adj i j) : 0 < partitionData.m D.q i :=
  (robust_mass_pos D.t_pos.le (min_le_right ..) h).1

lemma classTests (i : Fin 5) : Tests Bμ (fun n ↦ field (c ⁻¹' {i}) (D.r n) (D.a n)) (D.q.f i) := by
  intro w hw
  exact ((D.diskTests i) w hw).congr fun n ↦ integral_congr_ae
    ((field_ae_eq (R.aeClass i) (D.r_pos n).ne' (D.a n)).mul (ae_eq_refl w))

lemma mem_support_of_mass {i : Fin 5} (hm : 0 < partitionData.m D.q i) :
    D.x ∈ (volume.restrict (R.S i)).support := by
  apply Metric.nhds_basis_ball.mem_measureSupport.mpr
  intro ε hε
  have h := D.diskTests i (fun _ ↦ 1) (integrable_const (1:ℝ))
  simp only [mul_one] at h
  have hfit : Tendsto (fun n ↦ D.r n + dist (D.a n) D.x) atTop (𝓝 0) := by
    simpa using ((tendsto_nhds_of_tendsto_nhdsWithin D.r_zero).add (D.a_lim.dist (tendsto_const_nhds (x := D.x))))
  obtain ⟨n,hn,hf⟩ := ((h.eventually_const_lt ((mass_pos_iff ..).mp hm)).and
    (hfit.eventually_lt_const hε)).exists
  have hh : 0 < HNWidth.mass (R.S i) (D.a n) (D.r n) := by
    rw [←field_mass (R.meas i) _ (D.r_pos n)]
    exact div_pos hn Real.pi_pos
  have hsub : R.S i ∩ closedBall (D.a n) (D.r n) ⊆ ball D.x ε ∩ R.S i := by
    intro z hz
    exact ⟨(dist_triangle z (D.a n) D.x).trans_lt ((add_le_add (show dist z (D.a n) ≤ D.r n from hz.2) (le_refl _)).trans_lt hf),hz.1⟩
  rw [Measure.restrict_apply isOpen_ball.measurableSet]
  by_contra! hzero
  have h' := measure_mono_null hsub (nonpos_iff_eq_zero.mp hzero)
  simp [HNWidth.mass,measureReal_def,h'] at hh

lemma mem_support {i j : Fin 5} (h : D.graph.Adj i j) :
    D.x ∈ (volume.restrict (R.S i)).support := D.mem_support_of_mass (D.mass_pos h)

lemma mem_class_support {i j : Fin 5} (h : D.graph.Adj i j) :
    D.x ∈ (volume.restrict (c ⁻¹' {i})).support :=
  Measure.support_mono (Measure.restrict_mono_set volume (R.sub i)) (D.mem_support h)

end ContactRoot

/-- No external connectivity, convergence, or shape assumptions. The coloring
need only be Lebesgue measurable, with properness at all physical edges. -/
theorem measurable_contact {c : ℂ → Fin 5} (R : Regions c)
    (hi : ∀ x y, ‖x-y‖ = 1 → c x ≠ c y) {err : ℝ} (he : 0 < err) : Nonempty (ContactRoot R err) := by
  obtain ⟨t,ht,r,a,x,hx,q,hr,hr₀,ha,hal,hw,hc⟩ := physical_cycle positiveConnected R.S R.meas
    (R.indep hi) R.total (lt_min he (by positivity : 0 < 2*Real.pi))
  exact ⟨⟨t,q,r,a,x,ht,hr,hr₀,ha,hal,hx,hw,hc⟩⟩

end HNPhysical
