import Submission.HN.HNTemp.PacketDefs7

/-! # The geometric center field of `StrictPacket`

`packet_center_of_ray` needs just a signed direction and frequent positive radii.
`packet_center` constructs these from full open angular supports and transverse sums
in `closure D`. `packet_center_in_frame` takes circle supports in an arbitrary frame;
`packet_center_oppositeSums` specializes it to the actual framed two-sum domain.
The angular hypotheses concern full supports, not the capped sets used for arc tuning.
-/
namespace Erdos508.Contact
open Set Filter
open scoped Topology
noncomputable section

/-- The strict real-part tests selecting the three outer and three inner arcs. -/
def CenterSigns (j : Fin 6) (ξ : ℂ) : Prop := ∀ k : Fin 6,
  if front j k then 0 < (star (q k) * ξ).re else (star (q k) * ξ).re < 0

private theorem q_mul_star (k : Fin 6) : q k * star (q k) = 1 := by
  simpa only [Complex.star_def, q_normSq, Complex.ofReal_one] using Complex.mul_conj (q k)

private theorem center_cross_tests {s cut : ℕ → ℝ} (sc : Scales s cut) (k : Fin 6)
    {L r : ℝ} {ξ : ℂ} {Z : ℝ → ℝ → ℂ}
    (htests : ∃ u ∈ Ioo (-L) 0, ∃ v ∈ Ioo (-L) 0, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      F ((r : ℂ) * (star (q k) * ξ)) (Z x u) < 0 ∧
      0 < F ((r : ℂ) * (star (q k) * ξ)) (Z x v)) :
    ∀ᶠ n in atTop, cross ((r : ℂ) * ξ) (-L) (cut n) (fun t => q k * Z (s n) t) := by
  obtain ⟨u, hu, v, hv, hF⟩ := htests
  have hrot : (r : ℂ) * ξ = q k * ((r : ℂ) * (star (q k) * ξ)) := by
    calc
      _ = (q k * star (q k)) * ((r : ℂ) * ξ) := by rw [q_mul_star, one_mul]
      _ = _ := by ring
  filter_upwards [sc.tendsto_s.eventually hF, sc.tendsto_cut.eventually (eventually_gt_nhds hu.2),
    sc.tendsto_cut.eventually (eventually_gt_nhds hv.2)] with n ⟨hn, hp⟩ hun hvn
  refine ⟨u, ⟨hu.1, hun⟩, v, ⟨hv.1, hvn⟩, ?_, ?_⟩
  · rwa [← F_lt_zero_iff_dist_lt_one, hrot, F_q]
  · rwa [← F_pos_iff_one_lt_dist, hrot, F_q]

/-- The same radius and point work for all six arcs; only *frequent* small positive
radii landing in the closed support are needed. The arc tests may depend on the radius. -/
theorem packet_center_of_ray {D : Set ℂ} {L : ℝ} (hL : 0 < L)
    {s cut : ℕ → ℝ} (sc : Scales s cut) {j : Fin 6} {ξ : ℂ} (hξ : CenterSigns j ξ)
    (hray : ∃ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) * ξ ∈ closure D) :
    ∃ p ∈ closure D, ∀ k : Fin 6, ∀ᶠ n in atTop,
      cross p (-L) (cut n) (if front j k then rotO s n k else rotI s n k) := by
  have hall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ k : Fin 6, ∀ᶠ n in atTop,
      cross ((r : ℂ) * ξ) (-L) (cut n) (if front j k then rotO s n k else rotI s n k) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : front j k
    · simp only [if_pos hk]
      exact (visible_O hL (by simpa only [if_pos hk] using hξ k)).mono fun _ h =>
        center_cross_tests sc k h
    · simp only [if_neg hk]
      exact (visible_I hL (by simpa only [if_neg hk] using hξ k)).mono fun _ h =>
        center_cross_tests sc k h
  obtain ⟨r, hr, h⟩ := (hray.and_eventually hall).exists
  exact ⟨(r : ℂ) * ξ, hr, h⟩

private theorem q_add_center (k l : Fin 6) : q (k + l) = q k * q l := by
  unfold q
  rw [Fin.val_add, ← pow_add, ← pow_eq_pow_mod _ R_pow_six]

private theorem q_re_table (i : Fin 6) :
    if i = 1 ∨ i = 0 ∨ i = 5 then 0 < (q i).re else (q i).re < 0 := by
  have hRS : R * S = 1 := by simpa [q, S] using q_mul_star 1
  have hSR : S * R = 1 := by rwa [mul_comm]
  have hRR : R * R = -S := by linear_combination R * R_add_S - hRS + R_add_S
  fin_cases i <;> norm_num [q, pow_succ, hRR, hSR, neg_mul] <;>
    norm_num [R, S, Complex.star_def] <;> decide

/-- The neighboring three hexagon vertices have positive projection at `q j`. -/
theorem centerSigns_q (j : Fin 6) : CenterSigns j (q j) := by
  intro k
  have hf : front j k ↔ j - k = 1 ∨ j - k = 0 ∨ j - k = 5 := by decide +revert
  have hrel : star (q k) * q j = q (j - k) := by
    calc
      _ = star (q k) * (q (j - k) * q k) := by rw [← q_add_center, sub_add_cancel]
      _ = (q k * star (q k)) * q (j - k) := by ring
      _ = _ := by rw [q_mul_star, one_mul]
  rw [hrel, if_congr hf rfl rfl]
  exact q_re_table _

private theorem signs_near_q (j : Fin 6) : ∀ᶠ ξ in 𝓝 (q j), CenterSigns j ξ := by
  unfold CenterSigns
  apply eventually_all.mpr
  intro k
  have hc : ContinuousAt (fun ξ : ℂ => (star (q k) * ξ).re) (q j) := by fun_prop
  by_cases h : front j k
  · simp only [if_pos h]
    exact hc.eventually (eventually_gt_nhds (by simpa only [if_pos h] using centerSigns_q j k))
  · simp only [if_neg h]
    exact hc.eventually (eventually_lt_nhds (by simpa only [if_neg h] using centerSigns_q j k))

/-- Transverse opposite-sign sums in the normalized frame land in `B`. The sets
`P, M` are real angle sets; this makes sense for `B = D` or `B = closure D`. -/
def SumVisible (B : Set ℂ) (P M : Set ℝ) : Prop := ∀ a ∈ P, ∀ b ∈ M,
  E a ≠ E b → E a ≠ -E b → E a + E b ∈ B

theorem SumVisible.mono {B B' : Set ℂ} {P M : Set ℝ} (H : SumVisible B P M) (h : B ⊆ B') :
    SumVisible B' P M := fun a ha b hb hn ho => h (H a ha b hb hn ho)

private theorem SumVisible.swap {B : Set ℂ} {P M : Set ℝ} (H : SumVisible B P M) :
    SumVisible B M P := by
  intro a ha b hb hn ho
  simpa only [add_comm] using H b hb a ha hn.symm (fun h => ho (by rw [h, neg_neg]))

private theorem perturbed_sum (a b d : ℝ) (hab : E b = -E a) :
    E (a - d) + E (b + d) = ((2 * Real.sin d : ℝ) : ℂ) * E (a - Real.pi / 2) := by
  have hc : Real.cos b = -Real.cos a := congrArg Complex.re hab
  have hs : Real.sin b = -Real.sin a := congrArg Complex.im hab
  apply Complex.ext <;>
    simp [E, Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin,
      Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, hc, hs] <;> ring

/-- Near an open pair of antipodes, every sufficiently short positive tangent-ray
point is a transverse sum. `d = arcsin (r / 2)` gives the exact prescribed radius. -/
private theorem SumVisible.short_ray {B : Set ℂ} {P M : Set ℝ} (H : SumVisible B P M)
    (hP : IsOpen P) (hM : IsOpen M) {a b : ℝ} (ha : a ∈ P) (hb : b ∈ M)
    (hab : E b = -E a) : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) * E (a - Real.pi / 2) ∈ B := by
  let d := fun r : ℝ => Real.arcsin (r / 2)
  have hd : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt d 0 := by dsimp [d]; fun_prop
    simpa [d] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun r => a - d r) (𝓝[>] 0) (𝓝 a) := by simpa using tendsto_const_nhds.sub hd
  have h₂ : Tendsto (fun r => b + d r) (𝓝[>] 0) (𝓝 b) := by simpa using tendsto_const_nhds.add hd
  filter_upwards [h₁.eventually (hP.mem_nhds ha), h₂.eventually (hM.mem_nhds hb),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with r ha' hb' hr
  have heq : E (a - d r) + E (b + d r) = (r : ℂ) * E (a - Real.pi / 2) := by
    have hsin : Real.sin (d r) = r / 2 := Real.sin_arcsin (by linarith [hr.1]) (by linarith [hr.2])
    rw [perturbed_sum a b _ hab, hsin, show 2 * (r / 2) = r by ring]
  have hnorm : ‖E (a - d r) + E (b + d r)‖ = r := by
    rw [heq, norm_mul, E_eq_cis, HNRibbon.norm_cis, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
  rw [← heq]
  apply H _ ha' _ hb'
  · intro h
    rw [h, ← two_mul, norm_mul, E_eq_cis, HNRibbon.norm_cis, mul_one] at hnorm
    norm_num at hnorm
    linarith [hr.2]
  · intro h
    rw [h, neg_add_cancel, norm_zero] at hnorm
    linarith [hr.1]

/-- At a supported top angle `a`, the tangent direction `E (a - π/2)` sees a
whole short ray. For `a ∈ M` take the other lift `a-π ∈ P`: no periodicity is needed. -/
theorem SumVisible.ray_of_mem {B : Set ℂ} {P M : Set ℝ} (H : SumVisible B P M)
    (hP : IsOpen P) (hM : IsOpen M) (hswap : ∀ a, a ∈ P ↔ a + Real.pi ∈ M)
    {a : ℝ} (ha : a ∈ P ∪ M) : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) * E (a - Real.pi / 2) ∈ B := by
  rcases ha with ha | ha
  · exact H.short_ray hP hM ha ((hswap a).mp ha) (by apply Complex.ext <;> simp [E])
  · exact H.swap.short_ray hM hP ha ((hswap (a - Real.pi)).mpr (by simpa using ha))
      (by apply Complex.ext <;> simp [E])

private theorem E_eq_circle (t : ℝ) : E t = (Circle.exp t : ℂ) := E_eq_cis t

private theorem E_phase_q (j : Fin 6) : E ((j.val : ℝ) * (Real.pi / 3)) = q j := by
  rw [E_eq_circle, Circle.exp_natCast_mul, Circle.coe_pow, q, R_eq_cis]
  rfl

/-- Arbitrarily small angular perturbations of each vertex give both the strict
six-way sign test and a whole short positive ray of transverse sums in `B`. -/
theorem SumVisible.center_directions {B : Set ℂ} {P M : Set ℝ} (H : SumVisible B P M)
    (hP : IsOpen P) (hM : IsOpen M) (hdense : Dense (P ∪ M))
    (hswap : ∀ a, a ∈ P ↔ a + Real.pi ∈ M) (j : Fin 6) :
    ∃ᶠ γ : ℝ in 𝓝[>] 0, CenterSigns j (q j * E γ) ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) * (q j * E γ) ∈ B := by
  let θ := (j.val : ℝ) * (Real.pi / 3)
  let a₀ := θ + Real.pi / 2
  have hf : ∃ᶠ γ : ℝ in 𝓝[>] 0, a₀ + γ ∈ P ∪ M := by
    apply (nhdsGT_basis (0 : ℝ)).frequently_iff.mpr
    intro ε hε
    obtain ⟨γ, hγ, hmem⟩ := (hdense.preimage (isOpenMap_add_left a₀)).inter_open_nonempty
      (Ioo 0 ε) isOpen_Ioo (nonempty_Ioo.mpr hε)
    exact ⟨γ, hγ, hmem⟩
  have hc : Tendsto (fun γ : ℝ => q j * E γ) (𝓝[>] 0) (𝓝 (q j)) := by
    have hc : ContinuousAt (fun γ : ℝ => q j * E γ) 0 := by fun_prop
    simpa only [E_zero, mul_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  apply (hf.and_eventually (hc.eventually (signs_near_q j))).mono
  rintro γ ⟨hγ, hξ⟩
  refine ⟨hξ, ?_⟩
  have he : E (a₀ + γ - Real.pi / 2) = q j * E γ := by
    calc
      _ = E (θ + γ) := by congr 1; dsimp [a₀]; ring
      _ = E θ * E γ := by simp only [E_eq_cis, HNRibbon.cis_add]
      _ = _ := by rw [show E θ = q j from E_phase_q j]
  simpa only [he] using H.ray_of_mem hP hM hswap hγ

/-- The literal `StrictPacket.center` field from normalized angular supports. If
the transverse sums are in `D` itself, pass `H.mono subset_closure`. Neither disjointness
nor periodicity of the angle sets is required. -/
theorem packet_center {D : Set ℂ} {L : ℝ} (hL : 0 < L) {s cut : ℕ → ℝ} (sc : Scales s cut)
    {P M : Set ℝ} (hP : IsOpen P) (hM : IsOpen M) (hdense : Dense (P ∪ M))
    (hswap : ∀ a, a ∈ P ↔ a + Real.pi ∈ M) (H : SumVisible (closure D) P M) (j : Fin 6) :
    ∃ p ∈ closure D, ∀ k : Fin 6, ∀ᶠ n in atTop,
      cross p (-L) (cut n) (if front j k then rotO s n k else rotI s n k) := by
  obtain ⟨γ, hξ, hr⟩ := (H.center_directions hP hM hdense hswap j).exists
  exact packet_center_of_ray hL sc hξ hr.frequently

/-- Circle-support interface in frame `b`. The `hsum` inputs match
`HNRibbon.sum_mem_inFrame` (bundle the last two into `Transverse`). Thus for the actual
framed opposite-sum domain the only weakening needed is `subset_closure`. -/
theorem packet_center_in_frame {D : Set ℂ} {L : ℝ} (hL : 0 < L)
    {s cut : ℕ → ℝ} (sc : Scales s cut) (b : Circle) {U V : Set Circle}
    (hU : IsOpen U) (hV : IsOpen V) (hdense : Dense (U ∪ V))
    (hneg : ∀ z : Circle, z ∈ U ↔ -z ∈ V)
    (hsum : ∀ {u v : Circle}, b * u ∈ U → b * v ∈ V → u ≠ v →
      (u : ℂ) ≠ -(v : ℂ) → (u : ℂ) + v ∈ closure D) (j : Fin 6) :
    ∃ p ∈ closure D, ∀ k : Fin 6, ∀ᶠ n in atTop,
      cross p (-L) (cut n) (if front j k then rotO s n k else rotI s n k) := by
  let f := fun a : ℝ => b * Circle.exp a
  have hc : Continuous f := continuous_const.mul Circle.exp.continuous
  have ho : IsOpenMap f := (isOpenMap_mul_left b).comp isLocalHomeomorph_circleExp.isOpenMap
  refine packet_center hL sc (hU.preimage hc) (hV.preimage hc) (hdense.preimage ho) ?_ ?_ j
  · intro a
    have hπ : Circle.exp Real.pi = -1 := Circle.ext Complex.exp_pi_mul_I
    simpa only [Set.mem_preimage, f, Circle.exp_add, hπ, mul_neg, mul_one] using hneg (f a)
  · intro a ha c hc' hn hop
    simp only [E_eq_circle] at hn hop ⊢
    exact hsum ha hc' (fun h => hn (congrArg ((↑) : Circle → ℂ) h)) hop

/-- No visibility assumption is needed for the actual sign-sum domain. The displayed
`D` is definitionally `HNRibbon.inFrame b (HNRibbon.oppositeSums U V)`; writing it
out keeps this module independent of `RibbonDomain` and the analytic ribbon charts. -/
theorem packet_center_oppositeSums {L : ℝ} (hL : 0 < L) {s cut : ℕ → ℝ} (sc : Scales s cut)
    (b : Circle) {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) (hdense : Dense (U ∪ V))
    (hneg : ∀ z : Circle, z ∈ U ↔ -z ∈ V) (j : Fin 6) :
    let D := (fun z : ℂ => (b : ℂ) * z) ⁻¹' {z | ∃ u ∈ U, ∃ v ∈ V,
      u ≠ v ∧ (u : ℂ) ≠ -(v : ℂ) ∧ (u : ℂ) + v = z}
    ∃ p ∈ closure D, ∀ k : Fin 6, ∀ᶠ n in atTop,
      cross p (-L) (cut n) (if front j k then rotO s n k else rotI s n k) := by
  intro D
  apply packet_center_in_frame hL sc b hU hV hdense hneg _ j
  intro u v hu hv hne hop
  apply subset_closure
  refine ⟨b * u, hu, b * v, hv, fun h => hne (mul_left_cancel h), fun h => hop ?_, (mul_add ..).symm⟩
  apply mul_left_cancel₀ b.coe_ne_zero
  simpa only [Circle.coe_mul, mul_neg] using h

#print axioms packet_center_of_ray
#print axioms centerSigns_q
#print axioms SumVisible.mono
#print axioms SumVisible.ray_of_mem
#print axioms SumVisible.center_directions
#print axioms packet_center
#print axioms packet_center_in_frame
#print axioms packet_center_oppositeSums

end
end Erdos508.Contact
