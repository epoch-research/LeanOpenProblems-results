import Mathlib

/-! Local circle-sum geometry for the quadruple-junction phase obstruction. -/
noncomputable section
open Set Filter Topology
namespace HN

/-- Minkowski sum of two sets of unit directions, as points of the plane. -/
def arcSum (X Y : Set Circle) : Set ℂ :=
  Set.image2 (fun (x y : Circle) => (x : ℂ) + (y : ℂ)) X Y

private def splitK (s : ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) + ↑(s * Real.sqrt (1 / Complex.normSq z - 1 / 4)) * Complex.I

private def splitP (s : ℝ) (z : ℂ) : ℂ := z * splitK s z

private theorem split_cts (s : ℝ) {z : ℂ} (h : z ≠ 0) : ContinuousAt (splitP s) z := by
  have hv : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr h).ne'
  unfold splitP splitK
  fun_prop (disch := assumption)

private theorem split_sum (s : ℝ) (z : ℂ) : splitP s z + splitP (-s) z = z := by
  unfold splitP splitK
  push_cast
  ring

private theorem split_norm {s : ℝ} (hs : s ^ 2 = 1) {z : ℂ}
    (h0 : 0 < Complex.normSq z) (h4 : Complex.normSq z < 4) : ‖splitP s z‖ = 1 := by
  set d := Complex.normSq z with hd
  have hr : 0 ≤ 1 / d - 1 / 4 := by rw [sub_nonneg, le_div_iff₀ h0]; linarith
  have ht := Real.sq_sqrt hr
  have ht' : (s * √(1 / d - 1 / 4)) ^ 2 = 1 / d - 1 / 4 := by rw [mul_pow, hs, one_mul, ht]
  have hK : Complex.normSq (splitK s z) = 1 / d := by
    unfold splitK
    rw [Complex.normSq_apply]
    norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, ← hd]
    simp only [one_div] at ht'
    nlinarith only [ht']
  have hn : Complex.normSq (splitP s z) = 1 := by
    rw [splitP, Complex.normSq_mul, hK, ← hd, mul_one_div_cancel h0.ne']
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (splitP s z)]

/-- Unit-vector addition maps a pair of relative open arcs to a neighborhood at any
noncollinear pair; the local inverse consists of the two continuous unit summands. -/
theorem arcSum_mem_interior {X Y : Set Circle} (hX : IsOpen X) (hY : IsOpen Y)
    {u v : Circle} (hu : u ∈ X) (hv : v ∈ Y) (hd : u ≠ v) (ha : u ≠ -v) :
    (u : ℂ) + v ∈ interior (arcSum X Y) := by
  change IsOpen[TopologicalSpace.induced ((↑) : Circle → ℂ) inferInstance] X at hX
  change IsOpen[TopologicalSpace.induced ((↑) : Circle → ℂ) inferInstance] Y at hY
  obtain ⟨A, hA, hAX⟩ := isOpen_induced_iff.mp hX
  obtain ⟨B, hB, hBY⟩ := isOpen_induced_iff.mp hY
  set z : ℂ := (u : ℂ) + v with hz
  have hne : z ≠ 0 := by
    intro h; apply ha; apply Circle.ext; change (u:ℂ) = -(v:ℂ); rw [hz] at h; linear_combination h
  have h0 : 0 < Complex.normSq z := Complex.normSq_pos.mpr hne
  have hd' : 0 < Complex.normSq ((u:ℂ) - v) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun h => hd (Circle.ext h)))
  rw [Complex.normSq_sub, Circle.normSq_coe, Circle.normSq_coe] at hd'
  have h4 : Complex.normSq z < 4 := by
    rw [hz, Complex.normSq_add, Circle.normSq_coe, Circle.normSq_coe]; linarith
  let w := (u : ℂ) / z
  have hq : w * z = (u:ℂ) := div_mul_cancel₀ _ hne
  have hq' : (1 - w) * z = (v:ℂ) := by rw [sub_mul, one_mul, hq, hz]; ring
  have hnw : Complex.normSq w = 1 / Complex.normSq z := by
    change Complex.normSq ((u:ℂ) / z) = _; simp
  have hnw' : Complex.normSq (1 - w) = Complex.normSq w := by
    have h := congrArg Complex.normSq hq'
    rw [Complex.normSq_mul, Circle.normSq_coe] at h
    rw [hnw, eq_div_iff h0.ne']; exact h
  rw [Complex.normSq_apply, Complex.normSq_apply] at hnw'
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_sub] at hnw'
  have hrw : w.re = 1 / 2 := by nlinarith
  have hiw : w.im ^ 2 = 1 / Complex.normSq z - 1 / 4 := by
    rw [Complex.normSq_apply, hrw] at hnw; nlinarith
  have habs : √(1 / Complex.normSq z - 1 / 4) = |w.im| := by rw [← hiw, Real.sqrt_sq_eq_abs]
  obtain ⟨s, hs, ht⟩ : ∃ s : ℝ, s^2=1 ∧ s*√(1 / Complex.normSq z - 1 / 4)=w.im := by
    by_cases hp : 0 ≤ w.im
    · exact ⟨1, by norm_num, by rw [habs, abs_of_nonneg hp, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [habs, abs_of_neg (lt_of_not_ge hp)]; ring⟩
  have hu0 : splitP s z = (u:ℂ) := by
    rw [splitP, splitK, ht, mul_comm, ← hq]
    congr 1
    rw [← Complex.re_add_im w]
    norm_num [hrw]
  have hv0 : splitP (-s) z = (v:ℂ) := by have := split_sum s z; rw [hu0, hz] at this; linear_combination this
  apply mem_interior_iff_mem_nhds.mpr
  have huA : (u:ℂ) ∈ A := by change u ∈ ((↑):Circle→ℂ) ⁻¹' A; rwa [hAX]
  have hvB : (v:ℂ) ∈ B := by change v ∈ ((↑):Circle→ℂ) ⁻¹' B; rwa [hBY]
  have hA' := (split_cts s hne).eventually (hA.mem_nhds (hu0 ▸ huA))
  have hB' := (split_cts (-s) hne).eventually (hB.mem_nhds (hv0 ▸ hvB))
  have hc := Complex.continuous_normSq.continuousAt (x := z)
  filter_upwards [hA', hB', hc.eventually (lt_mem_nhds h0), hc.eventually (gt_mem_nhds h4)] with z' hzA hzB hz0 hz4
  let u' : Circle := ⟨splitP s z', mem_sphere_zero_iff_norm.mpr (split_norm hs hz0 hz4)⟩
  let v' : Circle := ⟨splitP (-s) z', mem_sphere_zero_iff_norm.mpr (split_norm (s := -s) (by nlinarith) hz0 hz4)⟩
  exact ⟨u', hAX ▸ hzA, v', hBY ▸ hzB, split_sum s z'⟩

/-- Closure of an open independent hue avoids unit distance from the open hue. -/
theorem open_avoids_unit_closure {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≠ 1) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ closure U) :
    ‖x-y‖ ≠ 1 := by
  have hN : ∀ᶠ w : ℂ in 𝓝 y, x + (w-y) ∈ U := by
    have hc : ContinuousAt (fun w : ℂ => x + (w-y)) y := by fun_prop
    apply hc.tendsto.eventually
    simpa using hU.mem_nhds hx
  obtain ⟨z, hz, hzu⟩ := mem_closure_iff_nhds.mp hy {w | x + (w-y) ∈ U} hN
  have hh := h _ hz _ hzu
  rwa [show x + (z - y) - z = x-y by ring] at hh

/-- Any nonempty relatively open subset of the circle contains infinitely many points. -/
theorem infinite_of_isOpen_circle {X : Set Circle} (hX : IsOpen X) (hne : X.Nonempty) :
    X.Infinite := by
  intro hfin
  obtain ⟨u, -, hu⟩ := exists_isOpen_singleton_of_isOpen_finite hfin hne hX
  have hall : ({u} : Set Circle) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hu⟩ (singleton_nonempty _)
  have hu' : -u ∈ ({u} : Set Circle) := hall ▸ mem_univ _
  exact Circle.neg_ne_self u hu'

private theorem mem_closure_sdiff_fin {Y : Set Circle} (hY : IsOpen Y)
    {y : Circle} (hy : y ∈ Y) (D : Set Circle) (hD : D.Finite) : y ∈ closure (Y \ D) := by
  rw [mem_closure_iff_nhds]
  intro V hV
  have hne : (interior V ∩ Y).Nonempty := ⟨y, mem_interior_iff_mem_nhds.mpr hV, hy⟩
  obtain ⟨w, hw, hw'⟩ := (infinite_of_isOpen_circle (isOpen_interior.inter hY) hne).exists_notMem_finite hD
  exact ⟨w, interior_subset hw.1, hw.2, hw'⟩

/-- Open mixed arcs whose supports jointly block all but one hue have all sums in the
closed support of the remaining hue, including tangent and antipodal sums. -/
theorem mixed_arc_sums_in_support {ι : Type*} (U : ι → Set ℂ)
    (hopen : ∀ i, IsOpen (U i)) (hdense : Dense (⋃ i, U i))
    (hind : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≠ 1) {p : ℂ} (e : ι)
    {X Y : Set Circle} (hX : IsOpen X) (hY : IsOpen Y)
    (hcover : ∀ i, i ≠ e → (∀ u ∈ X, p+(u:ℂ) ∈ closure (U i)) ∨
                            (∀ v ∈ Y, p+(v:ℂ) ∈ closure (U i))) :
    ∀ u ∈ X, ∀ v ∈ Y, p + (u:ℂ) + v ∈ closure (U e) := by
  let O := {z : ℂ | z-p ∈ interior (arcSum X Y)}
  have ho : IsOpen O := isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hO : O ⊆ closure (U e) := by
    intro z hz; apply mem_closure_iff_nhds.mpr; intro V hV
    obtain ⟨t, ht, htO, htV⟩ := hdense.inter_nhds_nonempty (inter_mem (ho.mem_nhds hz) hV)
    obtain ⟨i, hti⟩ := mem_iUnion.mp ht
    suffices i = e by subst i; exact ⟨t, htV, hti⟩
    by_contra hie
    obtain ⟨a, ha, b, hb, heq⟩ := interior_subset (show t-p ∈ interior (arcSum X Y) from htO)
    change (a:ℂ) + b = t-p at heq
    rcases hcover i hie with h|h
    · apply open_avoids_unit_closure (hopen i) (hind i) hti (h a ha)
      rw [show t-(p+(a:ℂ)) = (b:ℂ) by linear_combination -heq, Circle.norm_coe]
    · apply open_avoids_unit_closure (hopen i) (hind i) hti (h b hb)
      rw [show t-(p+(b:ℂ)) = (a:ℂ) by linear_combination -heq, Circle.norm_coe]
  intro u hu v hv
  let Z : Set Circle := (fun w : Circle => p + (u:ℂ) + w) ⁻¹' closure (U e)
  have hcl : IsClosed Z := isClosed_closure.preimage (continuous_const.add continuous_subtype_val)
  change v ∈ Z
  apply closure_minimal (s := Y \ {u,-u}) _ hcl
    (mem_closure_sdiff_fin hY hv _ ((finite_singleton _).insert _))
  rintro w ⟨hw, hneq⟩
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hneq
  apply hO
  change p+(u:ℂ)+(w:ℂ)-p ∈ interior (arcSum X Y)
  rw [show p+(u:ℂ)+(w:ℂ)-p=(u:ℂ)+(w:ℂ) by ring]
  apply arcSum_mem_interior hX hY hu hw (Ne.symm hneq.1)
  intro he; apply hneq.2
  rw [he, neg_neg]

/-- Continuity extends a mixed-sum inclusion to closed angular supports, irrespective
of tangencies. -/
theorem closure_mixed_arc_sums {p : ℂ} {F : Set ℂ} (hF : IsClosed F)
    {X Y : Set Circle} (h : ∀ u ∈ X, ∀ v ∈ Y, p + (u:ℂ) + v ∈ F) :
    ∀ u ∈ closure X, ∀ v ∈ closure Y, p + (u:ℂ) + v ∈ F := by
  intro u hu v hv
  apply closure_minimal (t := (fun b : Circle => p + (u:ℂ) + b) ⁻¹' F) _
      (hF.preimage (continuous_const.add continuous_subtype_val)) hv
  intro b hb
  apply closure_minimal (t := (fun a : Circle => p + (a:ℂ) + b) ⁻¹' F) _
      (hF.preimage ((continuous_const.add continuous_subtype_val).add continuous_const)) hu
  exact fun a ha => h a ha b hb

/-- If two congruent translated open arcs lie in the closed support of an open
independent hue, their translation vector cannot be a unit. -/
theorem arcs_no_unit_translate {U : Set ℂ} (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≠ 1) {z₁ z₂ : ℂ} {Y : Set Circle}
    (hY : IsOpen Y) (hne : Y.Nonempty)
    (h₁ : ∀ b ∈ Y, z₁ + (b:ℂ) ∈ closure U) (h₂ : ∀ b ∈ Y, z₂ + (b:ℂ) ∈ closure U) :
    ‖z₁-z₂‖ ≠ 1 := by
  intro hd
  let d : Circle := ⟨z₁-z₂,mem_sphere_zero_iff_norm.mpr hd⟩
  obtain ⟨b, hb, hbd⟩ := (infinite_of_isOpen_circle hY hne).exists_notMem_finite
      (t := {d,-d}) ((finite_singleton _).insert _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hbd
  have hsum := arcSum_mem_interior hY isOpen_univ hb (mem_univ d) hbd.1 hbd.2
  let O := {t : ℂ | t-z₂ ∈ interior (arcSum Y univ)}
  have hopen : IsOpen O := isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hmem : z₁+(b:ℂ) ∈ O := by
    change z₁+(b:ℂ)-z₂ ∈ interior (arcSum Y univ)
    rwa [show z₁+(b:ℂ)-z₂=(b:ℂ)+d by dsimp [d]; ring]
  obtain ⟨t, htO, htu⟩ := mem_closure_iff_nhds.mp (h₁ b hb) O (hopen.mem_nhds hmem)
  obtain ⟨b', hb', d', -, hbd'⟩ := interior_subset (show t-z₂ ∈ interior (arcSum Y univ) from htO)
  change (b':ℂ) + d' = t-z₂ at hbd'
  apply open_avoids_unit_closure hU hind htu (h₂ b' hb')
  rw [show t - (z₂ + (b':ℂ)) = (d':ℂ) by linear_combination -hbd', Circle.norm_coe]

/-- Strict separation required by the C4 phase graph: neither closed `X` nor closed
`Y` can contain a unit chord when the other type has an open arc. -/
theorem mixed_arc_no_chord {p : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hind : ∀ x ∈ U, ∀ y ∈ U, ‖x-y‖ ≠ 1) {X Y : Set Circle}
    (hXY : ∀ u ∈ X, ∀ v ∈ Y, p + (u:ℂ) + v ∈ closure U)
    (hY : IsOpen Y) (hne : Y.Nonempty) :
    ∀ a ∈ closure X, ∀ b ∈ closure X, ‖(a:ℂ)-b‖ ≠ 1 := by
  intro a ha b hb
  have hXY' := closure_mixed_arc_sums isClosed_closure hXY
  have h := arcs_no_unit_translate hU hind (z₁ := p+(a:ℂ)) (z₂ := p+(b:ℂ)) hY hne
      (fun t ht => hXY' a ha t (subset_closure ht)) (fun t ht => hXY' b hb t (subset_closure ht))
  rwa [add_sub_add_left_eq_sub] at h

/-- Strict antipodal separation between the two types at a four-hue vertex. -/
theorem mixed_arc_no_antipode {p : ℂ} {F : Set ℂ} (hF : IsClosed F)
    (hp : p ∉ F) {X Y : Set Circle} (h : ∀ u ∈ X, ∀ v ∈ Y, p + (u:ℂ) + v ∈ F) :
    ∀ u ∈ closure X, -u ∉ closure Y := by
  intro u hu hneg
  have hz := closure_mixed_arc_sums hF h u hu (-u) hneg
  apply hp
  simpa only [Circle.coe_neg, add_neg_cancel_right] using hz

end HN
