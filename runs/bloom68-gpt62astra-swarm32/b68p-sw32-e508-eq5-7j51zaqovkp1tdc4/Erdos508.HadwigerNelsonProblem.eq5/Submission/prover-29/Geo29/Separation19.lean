/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Original files: TauCeti.Analysis.Complex.PlaneSeparation,
TauCeti.Analysis.Complex.ContinuousLog.Basic, TauCeti.Topology.ConnectedComponents.
Adapted and restricted to the bounded-component separation implication.
-/
import Mathlib

namespace Separation19
open Set Metric Bornology Complex
open scoped Real


variable {X : Type*} [TopologicalSpace X] {g g' : X → ℂ} {S T : Set X}

def HasContinuousLogOn (g : X → ℂ) (S : Set X) : Prop :=
  ∃ h : X → ℂ, ContinuousOn h S ∧ EqOn (fun x => Complex.exp (h x)) g S

/-- The defining property of `TauCeti.HasContinuousLogOn`, with the equality spelled out
pointwise. -/
theorem hasContinuousLogOn_iff :
    HasContinuousLogOn g S ↔
      ∃ h : X → ℂ, ContinuousOn h S ∧ ∀ x ∈ S, Complex.exp (h x) = g x :=
  ⟨fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he hx⟩, fun ⟨h, hc, he⟩ => ⟨h, hc, fun _ hx => he _ hx⟩⟩

/-- A function with a continuous logarithm has no zero, the exponential having none. -/
theorem HasContinuousLogOn.ne_zero (h : HasContinuousLogOn g S) {x : X} (hx : x ∈ S) : g x ≠ 0 := by
  obtain ⟨u, -, hu⟩ := h
  rw [← hu hx]
  exact Complex.exp_ne_zero _


theorem HasContinuousLogOn.mono (h : HasContinuousLogOn g S) (hTS : T ⊆ S) :
    HasContinuousLogOn g T :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc.mono hTS, hu.mono hTS⟩

/-- Having a continuous logarithm depends only on the values on the set. -/
theorem HasContinuousLogOn.congr (h : HasContinuousLogOn g S) (hg : EqOn g g' S) :
    HasContinuousLogOn g' S :=
  let ⟨u, hc, hu⟩ := h
  ⟨u, hc, hu.trans hg⟩


theorem HasContinuousLogOn.mul (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x * g' x) S := by
  obtain ⟨u, hc, hu⟩ := h
  obtain ⟨u', hc', hu'⟩ := h'
  exact ⟨fun x => u x + u' x, hc.add hc', fun x hx => by
    simp only [Complex.exp_add, hu hx, hu' hx]⟩

/-- **Logarithms negate under inversion.** -/
theorem HasContinuousLogOn.inv (h : HasContinuousLogOn g S) :
    HasContinuousLogOn (fun x => (g x)⁻¹) S := by
  obtain ⟨u, hc, hu⟩ := h
  exact ⟨fun x => -u x, hc.neg, fun x hx => by simp only [Complex.exp_neg, hu hx]⟩

/-- **Logarithms subtract under division.** -/
theorem HasContinuousLogOn.div (h : HasContinuousLogOn g S) (h' : HasContinuousLogOn g' S) :
    HasContinuousLogOn (fun x => g x / g' x) S :=
  (h.mul h'.inv).congr fun x _ => (div_eq_mul_inv (g x) (g' x)).symm

theorem hasContinuousLogOn_of_mapsTo_slitPlane (hg : ContinuousOn g S)
    (hS : ∀ x ∈ S, g x ∈ Complex.slitPlane) : HasContinuousLogOn g S :=
  ⟨fun x => Complex.log (g x), hg.clog hS, fun _ hx =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hS _ hx))⟩

theorem eq_of_isPreconnected_of_forall_exp_eq_one {P : Set ℂ} (hP : IsPreconnected P)
    (h : ∀ w ∈ P, Complex.exp w = 1) {w₁ w₂ : ℂ} (h₁ : w₁ ∈ P) (h₂ : w₂ ∈ P) : w₁ = w₂ := by
  -- the fibre of `1` is discrete: two of its points differ by an integer multiple of `2 * π * I`,
  -- so the ball of radius `π` about one of them meets it only there
  have hdisc : IsDiscrete (Complex.exp ⁻¹' {1}) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun y hy => ⟨ball y π, isOpen_ball, ?_⟩
    have hy1 : Complex.exp y = 1 := Set.mem_singleton_iff.mp hy
    refine subset_antisymm (fun z hz => ?_) ?_
    · have hz1 : Complex.exp z = 1 := hz.2
      have hsub : Complex.exp (z - y) = 1 := by rw [Complex.exp_sub, hz1, hy1, div_one]
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsub
      have hlt : ‖z - y‖ < π := by
        rw [← dist_eq_norm]
        exact mem_ball.mp hz.1
      have him : |(z - y).im| ≤ ‖z - y‖ := Complex.abs_im_le_norm _
      have hval : (z - y).im = 2 * π * n := by
        rw [hn]
        simp [mul_comm]
      have hn0 : n = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
          exact_mod_cast Int.one_le_abs (by exact_mod_cast hne)
        rw [hval, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at him
        nlinarith [Real.pi_pos]
      have hzy : z - y = 0 := by rw [hn, hn0]; simp
      simpa [sub_eq_zero] using hzy
    · rintro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨mem_ball_self Real.pi_pos, hy⟩
  exact hP.constant_of_mapsTo hdisc continuousOn_id (fun w hw => h w hw) h₁ h₂


variable {K : Set ℂ} {a b w w' : ℂ}

theorem hasContinuousLogOn_sub_div_sub_of_norm_lt (h : ∀ z ∈ K, ‖w - w'‖ < ‖z - w'‖) :
    HasContinuousLogOn (fun z => (z - w) / (z - w')) K := by
  have hne : ∀ z ∈ K, z - w' ≠ 0 := by
    intro z hz h0
    have := h z hz
    rw [h0, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  refine hasContinuousLogOn_of_mapsTo_slitPlane
    ((continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) hne)
    fun z hz => ?_
  have hz' : z - w' ≠ 0 := hne z hz
  have hpos : 0 < ‖z - w'‖ := norm_pos_iff.mpr hz'
  have hrw : (z - w) / (z - w') = 1 + (w' - w) / (z - w') := by
    field_simp
    ring
  rw [hrw]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rw [norm_div, div_lt_one hpos, norm_sub_rev]
  exact h z hz


theorem frontier_connectedComponentIn_subset_compl [LocallyConnectedSpace X] {F : Set X}
    (hF : IsOpen F) (x : X) : frontier (connectedComponentIn F x) ⊆ Fᶜ := by
  intro y hy hyF
  have hC : IsOpen (connectedComponentIn F x) := hF.connectedComponentIn
  obtain ⟨z, hzy, hzx⟩ :=
    mem_closure_iff.mp hy.1 _ hF.connectedComponentIn (mem_connectedComponentIn hyF)
  have hyC : y ∈ connectedComponentIn F x := by
    rw [connectedComponentIn_eq hzx, ← connectedComponentIn_eq hzy]
    exact mem_connectedComponentIn hyF
  exact hy.2 (by rwa [hC.interior_eq])


theorem not_hasContinuousLogOn_sub_sphere {r : ℝ} (hr : 0 ≤ r) (a : ℂ) :
    ¬ HasContinuousLogOn (fun z => z - a) (sphere a r) := by
  rcases hr.eq_or_lt with rfl | hr
  · intro hlog
    exact (hlog.ne_zero (by simp : a ∈ sphere a 0)) (sub_self a)
  rw [hasContinuousLogOn_iff]
  rintro ⟨h, hcont, heq⟩
  set γ : ℝ → ℂ := circleMap a r with hγdef
  have hγsub : ∀ t, γ t - a = circleMap 0 r t := fun t => by
    rw [hγdef, circleMap_sub_center]
  have hγmem : ∀ t, γ t ∈ sphere a r := fun t => by
    simpa only [hγdef] using circleMap_mem_sphere a hr.le t
  have hγc : Continuous γ := by
    simpa only [hγdef] using continuous_circleMap a r
  set k : ℝ → ℂ := fun t => h (γ t) - t * Complex.I - Real.log r with hkdef
  have hkc : Continuous k := by
    have hhγ : Continuous fun t : ℝ => h (γ t) := hcont.comp_continuous hγc hγmem
    exact (hhγ.sub (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  have hexpr : Complex.exp ((Real.log r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have hk1 : ∀ t, Complex.exp (k t) = 1 := fun t => by
    rw [hkdef]
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [Complex.exp_sub, Complex.exp_sub, heq _ (hγmem t), hγsub, circleMap_zero, hexpr]
    field_simp
  have hpre : IsPreconnected (range k) := isPreconnected_range hkc
  have hconst : k 0 = k (2 * π) :=
    eq_of_isPreconnected_of_forall_exp_eq_one hpre (by rintro w ⟨t, rfl⟩; exact hk1 t)
      (mem_range_self 0) (mem_range_self (2 * π))
  have hγ2 : γ (2 * π) = γ 0 := by
    simpa [hγdef] using periodic_circleMap a r 0
  rw [hkdef] at hconst
  simp only [hγ2, Complex.ofReal_zero, zero_mul, sub_zero] at hconst
  have hzero : ((2 * π : ℝ) : ℂ) * Complex.I = 0 := by linear_combination hconst
  rcases mul_eq_zero.mp hzero with hπ | hI
  · exact (by positivity : (0 : ℝ) < 2 * π).ne' (by exact_mod_cast hπ)
  · exact Complex.I_ne_zero hI

/-! ## Borsuk's separation theorem -/


private theorem not_hasContinuousLogOn_of_isBounded_connectedComponentIn (hK : IsClosed K)
    (ha : a ∉ K) (hb : b ∉ K) (hab : b ∉ connectedComponentIn Kᶜ a)
    (hVb : IsBounded (connectedComponentIn Kᶜ a)) :
    ¬ HasContinuousLogOn (fun z => (z - a) / (z - b)) K := by
  classical
  rw [hasContinuousLogOn_iff]
  rintro ⟨h, hcont, heq⟩
  set V := connectedComponentIn Kᶜ a with hVdef
  have haV : a ∈ V := mem_connectedComponentIn ha
  have hfr : frontier V ⊆ K := by
    simpa [hVdef] using frontier_connectedComponentIn_subset_compl (X := ℂ) hK.isOpen_compl a
  have hclV : closure V ⊆ V ∪ K := by
    rw [closure_eq_self_union_frontier]
    exact union_subset_union_right _ hfr
  have hbcl : b ∉ closure V := fun hmem => (hclV hmem).elim hab hb
  -- extend the logarithm to the whole plane and exponentiate it
  obtain ⟨H, hH⟩ :=
    ContinuousMap.exists_restrict_eq (Y := ℂ) hK ⟨K.domRestrict h, hcont.domRestrict⟩
  have hHK : ∀ z ∈ K, H z = h z := fun z hz => by
    simpa using DFunLike.congr_fun hH ⟨z, hz⟩
  set G : ℂ → ℂ := fun z => Complex.exp (H z) with hGdef
  have hGK : ∀ z ∈ K, G z = (z - a) / (z - b) := fun z hz => by
    simp only [hGdef]
    rw [hHK z hz]
    exact heq z hz
  -- the two sides of `closure V` glue into a zero-free continuous function
  set Φ : ℂ → ℂ := (closure V).piecewise (fun z => G z * (z - b)) (fun z => z - a) with hΦdef
  have hglue : ∀ z ∈ frontier (closure V), G z * (z - b) = z - a := fun z hz => by
    have hzK : z ∈ K := hfr (frontier_closure_subset hz)
    have hzb : z - b ≠ 0 := sub_ne_zero.mpr fun hzeq => hb (hzeq ▸ hzK)
    rw [hGK z hzK, div_mul_cancel₀ _ hzb]
  have hΦc : Continuous Φ := by
    have h₁ : Continuous fun z : ℂ => G z * (z - b) := by
      have : Continuous G := Complex.continuous_exp.comp H.continuous
      fun_prop
    exact h₁.piecewise hglue (by fun_prop)
  have hΦ0 : ∀ z, Φ z ≠ 0 := by
    intro z
    by_cases hz : z ∈ closure V
    · rw [hΦdef, piecewise_eq_of_mem _ _ _ hz]
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (sub_ne_zero.mpr fun hzeq => hbcl (hzeq ▸ hz))
    · rw [hΦdef, piecewise_eq_of_notMem _ _ _ hz]
      refine sub_ne_zero.mpr fun hzeq => hz ?_
      rw [hzeq]
      exact subset_closure haV
  -- a large circle about `a` misses `closure V`, and there `Φ` is the map to the centre
  obtain ⟨R, hR, hRsub⟩ := hVb.closure.subset_ball_lt 0 a
  have hsphere : EqOn Φ (fun z => z - a) (sphere a R) := by
    intro z hz
    have hzcl : z ∉ closure V := fun hmem => by
      have h₁ : dist z a < R := mem_ball.mp (hRsub hmem)
      have h₂ : dist z a = R := mem_sphere.mp hz
      exact absurd h₂ h₁.ne
    rw [hΦdef, piecewise_eq_of_notMem _ _ _ hzcl]
  have hΦlog : HasContinuousLogOn Φ univ := by
    have hUc : IsSimplyConnected (univ : Set ℂ) :=
      (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨h, hcont, heq⟩ := Complex.exists_continuousOn_eqOn_exp_comp hUc isOpen_univ
      hΦc.continuousOn (by rintro ⟨z, -, hz⟩; exact hΦ0 z hz)
    exact hasContinuousLogOn_iff.mpr
      ⟨h, hcont, fun z hz => by simpa only [Function.comp_apply] using heq hz⟩
  exact not_hasContinuousLogOn_sub_sphere hR.le a
    ((hΦlog.mono (subset_univ _)).congr hsphere)

end Separation19

namespace Separation19
open Set Metric Bornology Complex TopologicalSpace

/-- Existence of a continuous logarithm for any zero-free map on a compact totally disconnected space. -/
theorem log_on_profinite {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y] {f : Y → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ h : Y → ℂ, Continuous h ∧ ∀ x, Complex.exp (h x) = f x := by
  classical
  let U : Y → Opens Y := fun x => ⟨f ⁻¹' ball (f x) ‖f x‖, isOpen_ball.preimage hf⟩
  have hU : IsOpenCover U := .of_sets (fun i => (U i).isOpen) (by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨x,mem_ball_self (norm_pos_iff.mpr (h0 x))⟩)
  obtain ⟨n,D,hD,hcov,hdis⟩ := hU.exists_finite_nonempty_disjoint_clopen_cover
  choose k hk using fun i => (hD i).2
  have ex (x : Y) : ∃ i, x ∈ D i := mem_iUnion.mp (hcov (mem_univ x))
  choose j hj using ex
  have hj' {x : Y} {i : Fin n} (h : x ∈ D i) : j x = i := by
    by_contra bad
    exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hdis bad)) (hj x) h
  let h (x : Y) := Complex.log (f x / f (k (j x))) + Complex.log (f (k (j x)))
  have hslit (i : Fin n) {x : Y} (hx : x ∈ D i) : f x / f (k i) ∈ slitPlane := by
    have hdist : ‖f x - f (k i)‖ < ‖f (k i)‖ := by simpa only [dist_eq_norm] using (mem_ball.mp (hk i hx) : dist (f x) (f (k i)) < _)
    have e : f x / f (k i) = 1 + (f x - f (k i)) / f (k i) := by field_simp [h0]; ring
    rw [e]
    exact mem_slitPlane_of_norm_lt_one (by rw [norm_div]; exact (div_lt_one (norm_pos_iff.mpr (h0 _))).mpr hdist)
  refine ⟨h, continuous_iff_continuousAt.mpr fun x => ?_,fun x => ?_⟩
  · let i := j x
    have hc : ContinuousAt (fun z => Complex.log (f z / f (k i)) + Complex.log (f (k i))) x :=
      ((hf.continuousAt.div_const _).clog (hslit i (hj x))).add continuousAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [(D i).isOpen.mem_nhds (hj x)] with z hz
    simp [h,hj' hz]
  · dsimp [h]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (h0 x) (h0 _)), Complex.exp_log (h0 _), div_mul_cancel₀ _ (h0 _)]

end Separation19

namespace Separation19
open Set Metric Bornology Complex TopologicalSpace

/-- Disjoint closed sets admit independent choices of logarithm. -/
theorem HasContinuousLogOn.union_disjoint_closed {Y : Type*} [TopologicalSpace Y] {A B : Set Y}
    {f : Y → ℂ} (ha : HasContinuousLogOn f A) (hb : HasContinuousLogOn f B)
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) : HasContinuousLogOn f (A ∪ B) := by
  classical
  obtain ⟨a,ca,ea⟩ := ha
  obtain ⟨b,cb,eb⟩ := hb
  let h := A.piecewise a b
  have eqA : EqOn h a A := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have eqB : EqOn h b B := fun y hy => piecewise_eq_of_notMem _ _ _ (Set.disjoint_right.mp hd hy)
  exact ⟨h,(ca.congr eqA).union_of_isClosed (cb.congr eqB) hA hB,fun y hy =>
    hy.elim (fun h => by simp only [eqA h, ea h]) (fun h => by simp only [eqB h, eb h])⟩

/-- Any pair of points of a ball outside a closed totally disconnected set lies in
one connected component of the ball minus that set. -/
theorem mem_component_ball_sdiff {c a b : ℂ} {R : ℝ} {T : Set ℂ}
    (hT : IsClosed T) (hdisc : IsTotallyDisconnected T)
    (ha : a ∈ ball c R \ T) (hb : b ∈ ball c R \ T) :
    b ∈ connectedComponentIn (ball c R \ T) a := by
  classical
  set r := max (dist a c) (dist b c)
  have hr : r < R := max_lt (mem_ball.mp ha.1) (mem_ball.mp hb.1)
  set L := closedBall c R ∩ T with hLdef
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right hT
  let : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let : TotallyDisconnectedSpace L := totallyDisconnectedSpace_subtype_iff.mpr
    (fun S hs hh => hdisc S (hs.trans inter_subset_right) hh)
  let Z := (Subtype.val : L → ℂ) ⁻¹' closedBall c r
  let U := (Subtype.val : L → ℂ) ⁻¹' ball c R
  have hZ : IsClosed Z := isClosed_closedBall.preimage continuous_subtype_val
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtype_val
  obtain ⟨C,hC,hZC,hCU⟩ := exists_clopen_of_closed_subset_open hZ hU
    (Set.preimage_mono (closedBall_subset_ball hr))
  let A : Set ℂ := Subtype.val '' C
  let B : Set ℂ := sphere c R ∪ Subtype.val '' (Cᶜ : Set L)
  let K := B ∪ A
  have hA : IsClosed A := (hC.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hB : IsClosed B := isClosed_sphere.union (hC.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hAB : Disjoint B A := by
    apply Set.disjoint_right.mpr
    rintro _ ⟨z,hz,rfl⟩ (h | ⟨b,hb,eq⟩)
    · exact (mem_ball.mp (hCU hz)).ne (mem_sphere.mp h)
    · exact hb (Subtype.val_injective eq ▸ hz)
  have hK : K = sphere c R ∪ L := by
    ext x
    constructor
    · rintro ((hx | ⟨z,hz,rfl⟩) | ⟨z,hz,rfl⟩)
      · exact Or.inl hx
      all_goals exact Or.inr z.property
    · rintro (hx | hx)
      · exact Or.inl (Or.inl hx)
      · let z : L := ⟨x,hx⟩
        by_cases hz : z ∈ C
        · exact Or.inr ⟨z,hz,rfl⟩
        · exact Or.inl (Or.inr ⟨z,hz,rfl⟩)
  have hka : a ∉ K := by rw [hK]; rintro (h|h); exact (mem_ball.mp ha.1).ne (mem_sphere.mp h); exact ha.2 h.2
  have hkb : b ∉ K := by rw [hK]; rintro (h|h); exact (mem_ball.mp hb.1).ne (mem_sphere.mp h); exact hb.2 h.2
  have hKA : A ⊆ K := subset_union_right
  have hKB : B ⊆ K := subset_union_left
  let f (z : ℂ) := (z - a)/(z - b)
  have far {z} (hz : z ∈ B) : r < dist z c := by
    rcases hz with h | ⟨y,hy,rfl⟩
    · simpa only [mem_sphere.mp h] using hr
    · exact lt_of_not_ge (fun h => hy (hZC (mem_closedBall.mpr h)))
  have farA : ∀ z ∈ B, ‖a - c‖ < ‖z - c‖ := fun z hz => by simpa only [dist_eq_norm] using (le_max_left (dist a c) (dist b c)).trans_lt (far hz)
  have farB : ∀ z ∈ B, ‖b - c‖ < ‖z - c‖ := fun z hz => by simpa only [dist_eq_norm] using (le_max_right (dist a c) (dist b c)).trans_lt (far hz)
  have hlogB : HasContinuousLogOn f B := by
    apply ((hasContinuousLogOn_sub_div_sub_of_norm_lt farA).div (hasContinuousLogOn_sub_div_sub_of_norm_lt farB)).congr
    intro z hz
    have hzc : z - c ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) (farA z hz)).ne'
    dsimp [f]; field_simp
  have hlogA : HasContinuousLogOn f A := by
    let : CompactSpace A := isCompact_iff_compactSpace.mp (hC.isClosed.isCompact.image continuous_subtype_val)
    let : TotallyDisconnectedSpace A := totallyDisconnectedSpace_subtype_iff.mpr
      (fun S hs hh => hdisc S (hs.trans fun _ ⟨z,hz,e⟩ => e ▸ z.property.2) hh)
    have hna (z : A) : z.val - a ≠ 0 := sub_ne_zero.mpr fun e => hka (e ▸ hKA z.property)
    have hnb (z : A) : z.val - b ≠ 0 := sub_ne_zero.mpr fun e => hkb (e ▸ hKA z.property)
    obtain ⟨h,hc,he⟩ := log_on_profinite (f := fun z : A => f z)
      ((continuous_subtype_val.sub continuous_const).div (continuous_subtype_val.sub continuous_const) hnb)
      (fun z => div_ne_zero (hna z) (hnb z))
    let H (z : ℂ) := if hz : z ∈ A then h ⟨z,hz⟩ else 0
    exact ⟨H, continuousOn_iff_continuous_domRestrict.mpr (hc.congr (by intro z; simp [Set.domRestrict,H])), fun z hz => by simpa [H,hz] using he ⟨z,hz⟩⟩
  have hlogK : HasContinuousLogOn f K := hlogB.union_disjoint_closed hlogA hB hA hAB
  let G := connectedComponentIn Kᶜ a
  have hg : IsPreconnected G := isPreconnected_connectedComponentIn
  have hGa : a ∈ G := mem_connectedComponentIn hka
  have hGB : G ⊆ ball c R := by
    intro z hz
    by_contra! he
    obtain ⟨y,hy,hyr⟩ := hg.intermediate_value hGa hz (f := fun x => dist x c)
      (continuous_id.dist continuous_const).continuousOn
      (show R ∈ Icc (dist a c) (dist z c) from ⟨(mem_ball.mp ha.1).le, not_lt.mp he⟩)
    exact connectedComponentIn_subset Kᶜ a hy (hK ▸ Or.inl (mem_sphere.mpr hyr))
  have hGb : b ∈ G := by
    by_contra he
    exact not_hasContinuousLogOn_of_isBounded_connectedComponentIn (hB.union hA) hka hkb he
      (isBounded_ball.subset hGB) hlogK
  apply hg.subset_connectedComponentIn hGa _ hGb
  intro x hx
  refine ⟨hGB hx, fun ht => ?_⟩
  exact connectedComponentIn_subset Kᶜ a hx (hK ▸ Or.inr ⟨ball_subset_closedBall (hGB hx), ht⟩)

theorem ball_sdiff_preconnected {T : Set ℂ} (hT : IsClosed T) (hdisc : IsTotallyDisconnected T)
    (c : ℂ) (R : ℝ) : IsPreconnected (ball c R \ T) := by
  rcases (ball c R \ T).eq_empty_or_nonempty with h | ⟨a,ha⟩
  · rw [h]; exact isPreconnected_empty
  · have eq : connectedComponentIn (ball c R \ T) a = ball c R \ T :=
      Set.Subset.antisymm (connectedComponentIn_subset _ _) fun _ hb => mem_component_ball_sdiff hT hdisc ha hb
    exact eq ▸ isPreconnected_connectedComponentIn

end Separation19
