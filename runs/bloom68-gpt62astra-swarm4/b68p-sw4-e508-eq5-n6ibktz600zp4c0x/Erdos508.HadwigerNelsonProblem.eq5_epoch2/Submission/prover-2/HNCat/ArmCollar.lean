import Submission.HNCat.SeamCore

/-!
# Binary collars from the three pair arms

A limiting direction of secants suffices; the arms need not be arcs and need
not have tangents. Each arm loses only the two rim directions perpendicular
to its chosen secant limit.
-/

namespace HNCat

open Set Filter
open scoped Topology RealInnerProductSpace

/-- Take the secants from `o` along a sequence in the punctured arm, then pass
    to a convergent subsequence on the unit circle. -/
private theorem exists_secant_limit {C : Set ℂ} {o : ℂ} (hc : IsPreconnected C)
    (ho : o ∈ C) (hnt : C.Nontrivial) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ p : ℕ → ℂ, (∀ n, p n ∈ C ∧ p n ≠ o) ∧
      Tendsto p atTop (𝓝 o) ∧
      Tendsto (fun n => NormedSpace.normalize (p n - o)) atTop (𝓝 v) := by
  have ha := hc.preperfect_of_nontrivial hnt o ho
  obtain ⟨q, hq, hqo⟩ := mem_closure_iff_seq_limit.mp
    (accPt_principal_iff_clusterPt.mp ha).mem_closure
  let w (n : ℕ) := NormedSpace.normalize (q n - o)
  have hw (n : ℕ) : w n ∈ Metric.sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (sub_ne_zero.mpr (hq n).2))
  obtain ⟨v, hv, σ, hσ, hlim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hw
  exact ⟨v, mem_sphere_zero_iff_norm.mp hv, q ∘ σ, fun n => ⟨(hq (σ n)).1, (hq (σ n)).2⟩,
    hqo.comp hσ.tendsto_atTop, hlim⟩

/-- The signed square-distance defect factors as the length of the secant
    times a quantity which has a nonzero limit away from the perpendiculars. -/
private theorem dist_sq_defect (p o : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    dist p (o + u) ^ 2 - 1 =
      ‖p - o‖ * (‖p - o‖ - 2 * ⟪NormedSpace.normalize (p - o), u⟫) := by
  have hi (w : ℂ) : ⟪w, u⟫ = ‖w‖ * ⟪NormedSpace.normalize w, u⟫ := by
    rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize]
  rw [dist_eq_norm, ← sub_sub, norm_sub_sq_real, hi (p - o), hu]
  ring

/-- A strictly signed dot product produces a point of the arm on the
    corresponding strict side of the circle centered at `o + u`. -/
private theorem exists_signed_witnesses {C : Set ℂ} {o : ℂ} (hc : IsPreconnected C)
    (ho : o ∈ C) (hnt : C.Nontrivial) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ u : ℂ, ‖u‖ = 1 →
      (0 < ⟪v, u⟫ → ∃ p ∈ C, dist p (o + u) < 1) ∧
      (⟪v, u⟫ < 0 → ∃ p ∈ C, 1 < dist p (o + u)) := by
  obtain ⟨v, hv, p, hp, hpo, hpv⟩ := exists_secant_limit hc ho hnt
  refine ⟨v, hv, ?_⟩
  intro u hu
  have hr : Tendsto (fun n => ‖p n - o‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hpo.sub (tendsto_const_nhds (x := o))).norm
  have hdot : Tendsto (fun n => 2 * ⟪NormedSpace.normalize (p n - o), u⟫)
      atTop (𝓝 (2 * ⟪v, u⟫)) := tendsto_const_nhds.mul (hpv.inner tendsto_const_nhds)
  have hpos (n : ℕ) : 0 < ‖p n - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hp n).2)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (hr.eventually_lt hdot (by linarith)).exists
    refine ⟨p n, (hp n).1, (sq_lt_one_iff₀ dist_nonneg).mp ?_⟩
    linarith only [dist_sq_defect (p n) o hu, mul_neg_of_pos_of_neg (hpos n) (sub_neg.mpr hn)]
  · intro h
    obtain ⟨n, hn⟩ := (hdot.eventually_lt hr (by linarith)).exists
    refine ⟨p n, (hp n).1, (one_lt_sq_iff₀ dist_nonneg).mp ?_⟩
    linarith only [dist_sq_defect (p n) o hu, mul_pos (hpos n) (sub_pos.mpr hn)]

private def ExcludesPair (M : OpenModel) (o u : ℂ) (d : Bool) (i j : Digit) : Prop :=
  ∀ᶠ x in 𝓝 (o + u), x ∈ Side o d → M.col x ≠ i ∧ M.col x ≠ j

/-- The strict inequality at the witness persists in a neighborhood of the rim
    point. On the opposite side about `o`, the two points of the arm straddle. -/
private theorem exists_arm_exclusion {M : OpenModel} {o : ℂ} {i j : Digit}
    (cross : StrictCrossing M) (arm : PairArm M o i j) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ u : ℂ, ‖u‖ = 1 → ⟪v, u⟫ ≠ 0 →
      ∃ d : Bool, ExcludesPair M o u d i j := by
  obtain ⟨C, hc, ho, hsub, hnt⟩ := arm
  obtain ⟨v, hv, hw⟩ := exists_signed_witnesses hc ho hnt
  have excl {a b x : ℂ} (ha : a ∈ C) (hb : b ∈ C) (hlt : dist a x < 1) (hgt : 1 < dist b x) :
      M.col x ≠ i ∧ M.col x ≠ j := by
    have hx : x ∈ supp M (M.col x) := M.in_support x
    exact ⟨fun e => cross hc (hsub.trans inter_subset_left) ha hb hlt hgt (e ▸ hx),
      fun e => cross hc (hsub.trans inter_subset_right) ha hb hlt hgt (e ▸ hx)⟩
  refine ⟨v, hv, ?_⟩
  intro u hu h
  rcases lt_or_gt_of_ne h with hneg | hpos
  · obtain ⟨p, hp, hd⟩ := (hw u hu).2 hneg
    have he : ∀ᶠ x in 𝓝 (o + u), 1 < dist p x :=
      (isOpen_lt continuous_const (continuous_const.dist continuous_id)).mem_nhds hd
    refine ⟨false, he.mono ?_⟩
    intro x hpx hx
    exact excl ho hp (by rw [dist_comm]; exact hx) hpx
  · obtain ⟨p, hp, hd⟩ := (hw u hu).1 hpos
    have he : ∀ᶠ x in 𝓝 (o + u), dist p x < 1 :=
      (isOpen_lt (continuous_const.dist continuous_id) continuous_const).mem_nhds hd
    refine ⟨true, he.mono ?_⟩
    intro x hpx hx
    exact excl hp ho hpx (by rw [dist_comm]; exact hx)

open Complex (I)
open scoped ComplexConjugate

/-- The purely imaginary unit `u * conj v` is either `I` or `-I`. -/
private theorem unit_perpendicular_iff {v u : ℂ} (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    ⟪v, u⟫ = 0 ↔ u = I * v ∨ u = -(I * v) := by
  have hvc : v * conj v = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
  have hcv : conj v * v = 1 := by rwa [mul_comm]
  constructor
  · intro h
    let w := u * conj v
    have hr : w.re = 0 := h
    have hn : ‖w‖ = 1 := by simp [w, hu, hv]
    have hi := eq_or_eq_neg_of_abs_eq ((Complex.abs_im_eq_norm.mpr hr).trans hn)
    have hw : w * v = u := by simp only [w, mul_assoc, hcv, mul_one]
    rcases hi with h₁ | h₁
    · have he : w = I := Complex.ext hr h₁
      exact Or.inl (hw.symm.trans (congrArg (· * v) he))
    · have he : w = -I := Complex.ext (by simpa using hr) (by simpa using h₁)
      exact Or.inr (by rw [← hw, he, neg_mul])
  · have hI : ⟪v, I * v⟫ = 0 := by rw [Complex.inner, mul_assoc, hvc, mul_one, Complex.I_re]
    rintro (rfl | rfl)
    · exact hI
    · rw [inner_neg_right, hI, neg_zero]

/-- Two of the three arm collars have the same side. Any two distinct edges of
    the triangle of *slots* cover all three slots. -/
private theorem majority_excludes {M : OpenModel} {o u : ℂ} {i j k : Digit} {a b c : Bool}
    (A : ExcludesPair M o u a i j) (B : ExcludesPair M o u b j k)
    (C : ExcludesPair M o u c k i) :
    ∃ d : Bool, ∀ᶠ x in 𝓝 (o + u), x ∈ Side o d →
      M.col x ≠ i ∧ M.col x ≠ j ∧ M.col x ≠ k := by
  have h : a = b ∨ b = c ∨ c = a := by cases a <;> cases b <;> cases c <;> decide
  rcases h with h | h | h
  · subst b
    refine ⟨a, ?_⟩
    filter_upwards [A, B] with x ha hb hx
    exact ⟨(ha hx).1, (ha hx).2, (hb hx).2⟩
  · subst c
    refine ⟨b, ?_⟩
    filter_upwards [B, C] with x hb hc hx
    exact ⟨(hc hx).2, (hb hx).1, (hb hx).2⟩
  · subst c
    refine ⟨a, ?_⟩
    filter_upwards [A, C] with x ha hc hx
    exact ⟨(ha hx).1, (ha hx).2, (hc hx).1⟩

/-- Off at most three antipodal pairs of rim directions, some open one-sided
    collar uses only the two spare digits. The exceptional set is independent
    of the angle; the neighborhood and the choice of side need not be. -/
theorem exists_binary_collars {M : OpenModel} {o : ℂ} {i j k l m : Digit}
    (cross : StrictCrossing M) (P : TriangleSpares i j k l m)
    (A : PairArm M o i j) (B : PairArm M o j k) (C : PairArm M o k i) :
    ∃ E : Finset ℂ, E.card ≤ 6 ∧ (∀ z : ℂ, z ∈ E ↔ -z ∈ E) ∧
      ∀ t : ℝ, circleMap 0 1 t ∉ E → BinaryCollar M o l m t := by
  classical
  obtain ⟨v₁, hv₁, H₁⟩ := exists_arm_exclusion cross A
  obtain ⟨v₂, hv₂, H₂⟩ := exists_arm_exclusion cross B
  obtain ⟨v₃, hv₃, H₃⟩ := exists_arm_exclusion cross C
  let E : Finset ℂ := {I * v₁, -(I * v₁), I * v₂, -(I * v₂), I * v₃, -(I * v₃)}
  refine ⟨E, Finset.card_le_six, ?_, ?_⟩
  · intro z
    simp only [E, Finset.mem_insert, Finset.mem_singleton, neg_eq_iff_eq_neg, neg_neg]
    tauto
  · intro t ht
    let u := circleMap 0 1 t
    have hu : ‖u‖ = 1 := by simp [u]
    have good : ⟪v₁, u⟫ ≠ 0 ∧ ⟪v₂, u⟫ ≠ 0 ∧ ⟪v₃, u⟫ ≠ 0 := by
      simpa only [ne_eq, unit_perpendicular_iff hv₁ hu, unit_perpendicular_iff hv₂ hu,
        unit_perpendicular_iff hv₃ hu, E, Finset.mem_insert, Finset.mem_singleton, not_or,
        and_assoc] using ht
    obtain ⟨d₁, h₁⟩ := H₁ u hu good.1
    obtain ⟨d₂, h₂⟩ := H₂ u hu good.2.1
    obtain ⟨d₃, h₃⟩ := H₃ u hu good.2.2
    obtain ⟨d, hd⟩ := majority_excludes h₁ h₂ h₃
    obtain ⟨U, hU, hopen, hcen⟩ := eventually_nhds_iff.mp hd
    refine ⟨U, d, hopen, ?_, ?_⟩
    · simpa [u, circleMap] using hcen
    · rintro x ⟨hx, hs⟩
      rw [← P.compl_eq]
      simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hU x hx hs

end HNCat
