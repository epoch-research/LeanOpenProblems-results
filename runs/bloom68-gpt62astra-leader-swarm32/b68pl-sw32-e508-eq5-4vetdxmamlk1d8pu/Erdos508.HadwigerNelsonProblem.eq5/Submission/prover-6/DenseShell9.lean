import Submission.QuadShell9
import Submission.CircleDust
import Submission.Honest6
import Submission.NoFive31
import Submission.Mix27
import Submission.BinaryCenters26
import Submission.Phase34

/-! # Closed-shell classification supplies local finiteness of honest-cycle roots. -/
noncomputable section
open Set Filter Topology SimpleGraph
namespace HN.HonestLF

variable {U : Fin 5 → Set ℂ} {c : ℂ → Fin 5}

lemma denseExclusion (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hcU : ∀ i z, z ∈ U i → c z = i) (hcl : ∀ z, z ∈ closure (U (c z))) (p : ℂ) :
    Exclusion (fun i => closure (U i)) p := by
  intro i j hij u
  exact honest_exclusion U c hc hcU hcl hij.1 (x:=p) (y:=p+u) (by simp [Circle.norm_coe]) hij.2

lemma denseTraceSimple (hO : ∀ i, IsOpen (U i))
    (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) (hcU : ∀ i z, z ∈ U i → c z = i)
    (hcl : ∀ z, z ∈ closure (U (c z))) (p : ℂ) :
    SimpleShell (fun i => closure (U i)) p := by
  have hb := @binary_locally_constant _ c (fun x y h => hc x y (by simpa only [Complex.dist_eq] using h))
  exact (generic_sphere_avoids_tripleLocus (isTotallyDisconnected_tripleLocus U hO c hc hcU hcl (tripleDust_binary c hb)) p).2

lemma denseNoUnit (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) (hcU : ∀ i z, z ∈ U i → c z = i)
    (i : Fin 5) {a b : ℂ} (ha : a ∈ U i) (hb : b ∈ U i) : ‖a-b‖ ≠ 1 :=
  fun h => hc a b h ((hcU i a ha).trans (hcU i b hb).symm)

lemma denseTransverse (hO : ∀ i, IsOpen (U i)) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hcU : ∀ i z, z ∈ U i → c z = i) (p : ℂ) : Transverse (fun i => closure (U i)) p := by
  intro i u v hu hv he
  have hdist : ‖(v:ℂ)-u‖=1 := by rwa [norm_sub_rev]
  apply Erdos508.ShellTrans.no_transverse_same (hO i) (fun ha hb h => denseNoUnit hc hcU i ha hb (by simpa only [Complex.dist_eq] using h))
    (p:=p) (a:=(v:ℂ)) (b:=(u:ℂ)) hdist (Erdos508.ShellTrans.det_ne_zero_of_chord hdist u.norm_coe (by rw [v.norm_coe]; norm_num) (by rw [v.norm_coe]; norm_num)) hv
  have h : Tendsto (fun t : ℝ => Circle.exp t * u) (𝓝 0) (𝓝 u) := by
    have hh : Tendsto (fun t : ℝ => Circle.exp t * u) (𝓝 0) (𝓝 (Circle.exp 0 * u)) :=
      (Circle.exp.continuous.tendsto 0).mul tendsto_const_nhds
    simpa only [Circle.exp_zero,one_mul] using hh
  filter_upwards [h.eventually (mem_interior_iff_mem_nhds.mp hu)] with t ht
  simpa only [Trace, mem_ofPred_eq, Circle.coe_mul, Circle.coe_exp, Erdos508.ShellTrans.rot_eq_exp] using ht

lemma denseMixedGaps (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) (hcU : ∀ i z, z ∈ U i → c z = i)
    {p : ℂ} {e : Fin 5} (he : p ∉ closure (U e)) : MixedGaps (fun i => closure (U i)) p e := by
  intro X Y hX hY hneX hneY hcover
  have hind (i : Fin 5) : ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≠ 1 := fun _ hx _ hy => denseNoUnit hc hcU i hx hy
  have hsum := mixed_arc_sums_in_support U hO hD hind (p:=p) e hX hY hcover
  have hrev : ∀ v ∈ Y, ∀ u ∈ X, p+(v:ℂ)+u∈closure (U e) := by
    intro v hv u hu; simpa only [add_right_comm] using hsum u hu v hv
  exact ⟨mixed_arc_no_chord (hO e) (hind e) hsum hY hneY, mixed_arc_no_chord (hO e) (hind e) hrev hX hneX,
    mixed_arc_no_antipode isClosed_closure he hsum⟩

lemma densePhase : PhaseObstruction := Phase34.phase_impossible hex hex_six

/-- Honest-cycle labels in a dense open 5-hue model force a common-spare binary closed shell. -/
theorem binary_of_cyclic (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) (hcU : ∀ i z, z ∈ U i → c z = i)
    (hcl : ∀ z, z ∈ closure (U (c z))) {p : ℂ} (hcy : ¬ (graph (fun i => closure (U i)) p).IsAcyclic) :
    ∃ a b : Fin 5, a ≠ b ∧ Binary (fun i => closure (U i)) p a b := by
  have avoid (i : Fin 5) {a b : ℂ} (ha : a ∈ U i) (hb : b ∈ U i) (h : dist a b = 1) : False :=
    denseNoUnit hc hcU i ha hb (by simpa only [Complex.dist_eq] using h)
  have hn := no_five U hO hD (fun i => @avoid i) p
  push Not at hn
  obtain ⟨e,he⟩ := hn
  rcases cycle_dichotomy _ e (fun _ h => he (adj_mem (fun _ => isClosed_closure) h)) hcy with h|h
  all_goals obtain ⟨t⟩ := h
  · exact triangle_binary (fun _ => isClosed_closure) (denseExclusion hc hcU hcl p) (denseTraceSimple hO hc hcU hcl p) t
  · exact quad_binary (fun _ => isClosed_closure) t he (denseExclusion hc hcU hcl p)
      (denseTransverse hO hc hcU p) (denseMixedGaps hO hD hc hcU he) densePhase

/-- In every bounded part of the plane only finitely many roots have a cycle in their
honest (limiting exactly-two-color contact) graph. -/
theorem dense_cyclic_finite (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i)) (hD : Dense (⋃ i, U i))
    (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y) (hcU : ∀ i z, z ∈ U i → c z = i)
    (hcl : ∀ z, z ∈ closure (U (c z))) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    (K ∩ {p | ¬ (graph (fun i => closure (U i)) p).IsAcyclic}).Finite := by
  let S (ij : Fin 5 × Fin 5) := K ∩ {p : ℂ | ∀ θ : ℝ, p+(Circle.exp θ : ℂ) ∈ closure (U ij.1) ∪ closure (U ij.2)}
  have hs (ij : Fin 5 × Fin 5) : (S ij).Finite :=
    finite_binary_centers (hO ij.1) (hO ij.2) (fun ha hb => denseNoUnit hc hcU ij.1 ha hb)
      (fun ha hb => denseNoUnit hc hcU ij.2 ha hb) hK
  apply (Set.finite_iUnion hs).subset
  rintro p ⟨hp,hcy⟩
  obtain ⟨a,b,-,hb⟩ := binary_of_cyclic hO hD hc hcU hcl hcy
  exact mem_iUnion.mpr ⟨(a,b),hp,fun θ => hb (Circle.exp θ)⟩

end HN.HonestLF
