import Submission.Factors
import Submission.Sites

/-!
# Simultaneous choice of the circle parameters

Use the filter of solutions of the finitely many constraints near `(0, b₀)`,
where `b₀ i = √(1 - (a i)²)`. The intermediate value theorem in each coordinate
shows that this filter is nontrivial.
-/

noncomputable section
namespace Erdos97.Construction
open Complex Filter Topology
open scoped ComplexConjugate

lemma constraint_zero (a b : ℝ) : constraint 0 a b = 1 - a^2 - b^2 := by
  simp [constraint, auxX, auxU, auxV, auxH, auxP, twist, offset, mul_re, mul_im]
  ring

lemma continuous_constraint {E : Type*} [TopologicalSpace E] {t a b : E → ℝ}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous fun u => constraint (t u) (a u) (b u) := by
  have hU : Continuous fun u => auxU (t u) := by unfold auxU; fun_prop
  have hB : Continuous fun u => auxB (t u) := by
    unfold auxB
    fun_prop (disch := exact fun _ => auxU_ne _)
  have hO : Continuous fun u => offset (t u) := by unfold offset; fun_prop
  have hX : Continuous fun u => auxX (t u) (a u) (b u) := by unfold auxX; fun_prop
  have hT : Continuous fun u => twist (t u) := by unfold twist; fun_prop
  have hH : Continuous fun u => auxH (t u) (a u) (b u) := by unfold auxH twist; fun_prop
  have hV : Continuous fun u => auxV (t u) (a u) (b u) := by unfold auxV; fun_prop
  unfold constraint auxP
  fun_prop

def root (a : ℝ) : ℝ := Real.sqrt (1 - a^2)

lemma sq_lt_one {a : ℝ} (ha : 0 < a ∧ a < 1) : a^2 < 1 := by
  nlinarith [ha.1, ha.2]

lemma root_sq {a : ℝ} (ha : 0 < a ∧ a < 1) : (root a)^2 = 1 - a^2 :=
  Real.sq_sqrt (sub_nonneg.mpr (sq_lt_one ha).le)

lemma root_inj {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (he : root a = root b) : a = b := by
  have hs := root_sq ha
  rw [he, root_sq hb] at hs
  nlinarith [ha.1, hb.1]

/-- For any neighborhood of the positive root we can solve the equation in that
neighborhood for all sufficiently small `t`. -/
lemma eventually_solvable {a : ℝ} (ha : 0 < a ∧ a < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ b : ℝ, constraint t a b = 0 ∧ dist (root a) b < ε := by
  have hr : 0 < root a := Real.sqrt_pos_of_pos (sub_pos.mpr (sq_lt_one ha))
  let δ := min ε (root a) / 2
  have hd : 0 < δ := half_pos (lt_min hε hr)
  have hdε : δ < ε := lt_of_lt_of_le (half_lt_self (lt_min hε hr)) (min_le_left _ _)
  have hdr : δ < root a := lt_of_lt_of_le (half_lt_self (lt_min hε hr)) (min_le_right _ _)
  have hc (b : ℝ) : Continuous fun t => constraint t a b :=
    continuous_constraint continuous_id continuous_const continuous_const
  have hl : 0 < constraint 0 a (root a - δ) := by
    rw [constraint_zero, ← root_sq ha]
    nlinarith
  have hu : constraint 0 a (root a + δ) < 0 := by
    rw [constraint_zero, ← root_sq ha]
    nlinarith
  filter_upwards [((hc _).tendsto 0).eventually_const_lt hl,
    ((hc _).tendsto 0).eventually_lt_const hu] with t ht ht'
  have hct : Continuous fun b => constraint t a b :=
    continuous_constraint continuous_const continuous_const continuous_id
  obtain ⟨b, ⟨hlb, hbu⟩, hb⟩ := intermediate_value_Icc' (by linarith : root a - δ ≤ root a + δ)
    hct.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ht'.le, ht.le⟩)
  exact ⟨b, hb, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩

abbrev Param := ℝ × (Index → ℝ)

def paramLimit (a : Index → ℝ) : Param := (0, fun i => root (a i))

def solutionSet (a : Index → ℝ) : Set Param :=
  {u | u.1 ≠ 0 ∧ ∀ i, constraint u.1 (a i) (u.2 i) = 0}

def paramFilter (a : Index → ℝ) : Filter Param := 𝓝[solutionSet a] (paramLimit a)

theorem paramFilter_neBot {a : Index → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) :
    (paramFilter a).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ∃ b : ℝ, constraint t (a i) b = 0 ∧ dist (root (a i)) b < ε :=
    eventually_all.mpr fun i => eventually_solvable (ha i) hε
  have hh : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      (∀ i, ∃ b : ℝ, constraint t (a i) b = 0 ∧ dist (root (a i)) b < ε) ∧
      t ≠ 0 ∧ dist 0 t < ε := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with t ht ht' hd
    exact ⟨ht, ht', by rw [dist_comm]; exact hd⟩
  obtain ⟨t, htb, ht, hd⟩ := hh.exists
  choose b hb hεb using htb
  refine ⟨(t, b), ⟨ht, hb⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hd, (dist_pi_lt_iff hε).mpr hεb⟩

lemma eventually_solution (a : Index → ℝ) :
    ∀ᶠ u in paramFilter a, u.1 ≠ 0 ∧ ∀ i, constraint u.1 (a i) (u.2 i) = 0 :=
  self_mem_nhdsWithin

lemma eventually_ne_zero (a : Index → ℝ) : ∀ᶠ u in paramFilter a, u.1 ≠ 0 :=
  (eventually_solution a).mono fun _ h => h.1

lemma param_tendsto (a : Index → ℝ) : Tendsto id (paramFilter a) (𝓝 (paramLimit a)) :=
  tendsto_id.mono_right nhdsWithin_le_nhds

lemma tendsto_t (a : Index → ℝ) : Tendsto (fun u => u.1) (paramFilter a) (𝓝 (0 : ℝ)) :=
  (param_tendsto a).fst_nhds

lemma tendsto_b (a : Index → ℝ) (i : Index) :
    Tendsto (fun u => u.2 i) (paramFilter a) (𝓝 (root (a i))) :=
  tendsto_pi_nhds.mp (param_tendsto a).snd_nhds i

end Erdos97.Construction
