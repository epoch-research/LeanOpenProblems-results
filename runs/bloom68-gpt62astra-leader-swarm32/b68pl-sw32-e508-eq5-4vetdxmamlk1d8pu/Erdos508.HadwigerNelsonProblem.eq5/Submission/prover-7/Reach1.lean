import Submission.Marks1
/-! # Locally nonsingular angle maps with dense orbits for the binary trace -/
namespace HN.AngleShell1
open MeasureTheory Metric Set Topology Filter Real Complex

/-- Type of interval-local reachability used by the density argument. -/
def LocalReach (G : ℝ → ℝ) := ∀ x₀ : ℝ, ∃ ε>0, ∀ a∈ball x₀ ε, ∀ b∈ball x₀ ε,
  ∀ η>0, ∃ f : ℝ → ℝ,
    |f a-b| < η ∧
    (∀ s∈ball x₀ ε, ∀ r∈ball x₀ ε, |s-r|≤2*|f s-f r| ∧ |f s-f r|≤2*|s-r|) ∧
    (∀ᵐ s : ℝ ∂volume, s∈ball x₀ ε → G s=G (f s))

/-- Any good center in the interior of the closure of the good centers has locally
bi-Lipschitz, approximately transitive maps preserving its measurable shell mark. -/
theorem reach_shell {Good : ℂ → Prop} {g : ℂ → ℝ} (hn : EdgeNeg Good g)
    {p : ℂ} (hp : GoodAt Good p) (hdense : closure {q | GoodAt Good q} ∈ 𝓝 p) :
    LocalReach (fun s => g (p + e s)) := by
  intro x₀
  obtain ⟨ε,hε,δ,hδ,hδ₁,H⟩ := cross_AE hn p x₀ hp
  obtain ⟨rd,hrd,hdb⟩ := Metric.mem_nhds_iff.mp hdense
  let h := min rd δ
  have hh : 0 < h := lt_min hrd hδ
  obtain ⟨ρ,hρ,hC⟩ := Metric.continuousAt_iff.mp (e_smooth.continuous.continuousAt (x:=x₀)) (h/2) (by positivity)
  let E := min ε (min (π/2) ρ)
  have hE : 0<E := lt_min hε (lt_min (by positivity) hρ)
  have hEe : E≤ε := min_le_left _ _
  have hEπ : E≤π/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hEρ : E≤ρ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨E,hE,?_⟩
  intro a ha b hb η hη
  have hba : |b-a|<π := by
    have hh' := dist_triangle b x₀ a
    rw [dist_comm x₀ a] at hh'; rw [← Real.dist_eq]
    linarith [mem_ball.mp ha,mem_ball.mp hb]
  let t₀ := e a-e b
  have h0 : ‖t₀‖ < h := by
    change ‖e a-e b‖ < h; rw [← dist_eq_norm]
    have hh' := dist_triangle (e a) (e x₀) (e b)
    rw [dist_comm (e x₀) (e b)] at hh'
    linarith [hC ((mem_ball.mp ha).trans_le hEρ),hC ((mem_ball.mp hb).trans_le hEρ)]
  have ha0 : ‖t₀‖<δ := h0.trans_le (min_le_right _ _)
  have hpt₀ : p+t₀∈closure {q | GoodAt Good q} :=
    hdb (by simpa [dist_eq_norm] using h0.trans_le (min_le_left rd δ))
  let φ (q : ℂ) := V (q-p) a - (2*π/3)
  have hφ : ContinuousAt φ (p+t₀) := by
    apply ContinuousAt.sub _ continuousAt_const
    change ContinuousAt ((fun z : ℂ × ℝ => V z.1 z.2) ∘ (fun q : ℂ => (q-p,a))) (p+t₀)
    apply (V_continuousAt (t:=t₀) (ha0.trans_le hδ₁) a).comp_of_eq
    · exact (continuousAt_id.sub continuousAt_const).prodMk continuousAt_const
    · simp
  have Hφ : φ (p+t₀)=b := by simp [φ,t₀,V_hit hba]
  have hh1 : ∀ᶠ q in 𝓝 (p+t₀), dist (φ q) b < η := Hφ ▸ hφ.tendsto (ball_mem_nhds _ hη)
  have hh2 : ∀ᶠ q : ℂ in 𝓝 (p+t₀), ‖q-p‖<δ :=
    (show ContinuousAt (fun q : ℂ => ‖q-p‖) (p+t₀) by fun_prop).eventually_lt continuousAt_const (by simpa using ha0)
  obtain ⟨q,hq,hq1,hq2⟩ := ((mem_closure_iff_frequently.mp hpt₀).and_eventually (hh1.and hh2)).exists
  let t := q-p
  obtain ⟨hV,hG⟩ := H t hq2 (by simpa [t] using hq)
  let f (s : ℝ) := V t s - 2*π/3
  have hf : ∀ s∈ball x₀ E, ∀ r∈ball x₀ E, |s-r|≤2*|f s-f r| ∧ |f s-f r|≤2*|s-r| := by
    intro s hs r hr
    simpa only [f, sub_sub_sub_cancel_right] using hV s (ball_subset_ball hEe hs) r (ball_subset_ball hEe hr)
  refine ⟨f,by simpa only [Real.dist_eq] using hq1,hf,?_⟩
  have hP := ae_comp_on (fun s hs r hr => (hf s hs r hr).1) (shell_period hn hp)
  filter_upwards [hG,hP] with s hg hp' hs
  have hh' := hp' hs
  change g (p+e (f s)) = g (p+e (f s+2*π/3)) at hh'
  simp only [f,sub_add_cancel] at hh'
  exact (hg (ball_subset_ball hEe hs)).trans hh'.symm

end HN.AngleShell1
