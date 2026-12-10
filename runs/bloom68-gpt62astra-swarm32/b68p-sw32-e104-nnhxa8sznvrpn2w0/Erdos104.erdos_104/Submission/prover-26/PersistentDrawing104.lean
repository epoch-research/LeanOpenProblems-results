import Submission.DrawingRowsJoin29

/-! # Actual fixed primary rows from a two-sided true circle clock

Within a row we use the primary's one minimizing representative component. Physical
unit centers themselves name the marks. The unique token in this row bearing a given
center therefore determines both sibling labels in a way independent of the radius.
The per-row richness bound comes from bilateral frequency at just one index on that
component, with its own startup radius. -/

noncomputable section
namespace Erdos104.RadiusGeom.Clocks
open Finset RealLens Filter Asymptotics

variable {C V K : Type*} {a : ℝ} {G : Clocks C a} [Field K]
variable (D : G.Drawing V K) (hb : G.FiniteBalls)

/-- Actual retained times of the chosen representative whose site is in the window. -/
noncomputable def Drawing.rowTimes (v : V) (R : ℝ) : Finset (C×ℤ) := by
  classical exact (G.ballTimes hb R).filter fun s => s.1 = D.rep hb v ∧ G.mark s.1 s.2

lemma Drawing.mem_rowTimes {v : V} {R : ℝ} {s : C×ℤ} :
    s ∈ D.rowTimes hb v R ↔ s.1 = D.rep hb v ∧ G.mark s.1 s.2 ∧ ‖G.X s.1 s.2‖ ≤ R := by
  classical simp only [Drawing.rowTimes, mem_filter, mem_ballTimes]; tauto

/-- The mark name is an actual center, not one copy per root or per clock. -/
noncomputable def Drawing.rowSites (v : V) (R : ℝ) : Finset (Pt K) := by
  classical exact (D.rowTimes hb v R).image D.q

/-- Window-independent time of a named physical center on a fixed pin's representative.
Outside such centers we use an arbitrary time value, never inspected on an active row. -/
noncomputable def Drawing.timeOf (v : V) (z : Pt K) : ℤ := by
  classical exact if h : ∃ t, G.mark (D.rep hb v) t ∧ D.q (D.rep hb v,t)=z then h.choose else 0

noncomputable def Drawing.tokenOf (v : V) (z : Pt K) : C×ℤ := (D.rep hb v,D.timeOf hb v z)

lemma Drawing.tokenOf_q {v : V} {s : C×ℤ} (hs : s.1 = D.rep hb v) (hm : G.mark s.1 s.2) :
    D.tokenOf hb v (D.q s) = s := by
  rcases s with ⟨j,t⟩; dsimp at hs; subst j
  classical
  have he : ∃ t', G.mark (D.rep hb v) t' ∧ D.q (D.rep hb v,t')=D.q (D.rep hb v,t) := ⟨t,hm,rfl⟩
  have ht : he.choose = t := D.qinj _ (x₁:=he.choose) (x₂:=t) he.choose_spec.1 hm he.choose_spec.2
  simp only [Drawing.tokenOf, Drawing.timeOf, dif_pos he, ht]

lemma Drawing.site_spec {v : V} {R : ℝ} {z : Pt K} (hz : z ∈ D.rowSites hb v R) :
    let t := D.tokenOf hb v z
    t.1 = D.rep hb v ∧ G.mark t.1 t.2 ∧ ‖G.X t.1 t.2‖ ≤ R ∧ D.q t = z := by
  classical
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
  obtain ⟨hc,hm,hR⟩ := (D.mem_rowTimes hb).mp hu
  dsimp only; rw [D.tokenOf_q hb hc hm]; exact ⟨hc,hm,hR,rfl⟩

/-- The true pupils of a named retained star in the row. -/
noncomputable def Drawing.rowB (v : V) (z : Pt K) := D.id (D.left (D.tokenOf hb v z)).1
noncomputable def Drawing.rowC (v : V) (z : Pt K) := D.id (D.right (D.tokenOf hb v z)).1

lemma Drawing.row_incidences {v : V} {R : ℝ} {z : Pt K} (hz : z ∈ D.rowSites hb v R) :
    Inc z (D.p v) ∧ Inc z (D.p (D.rowB hb v z)) ∧ Inc z (D.p (D.rowC hb v z)) := by
  obtain ⟨hc,hm,_,hq⟩ := D.site_spec hb hz
  have hroot := (congrArg D.id hc).trans (D.rep_id hb v)
  have h₀ := D.occ _ hm
  have h₁ := D.locc _ hm
  have h₂ := D.rocc _ hm
  rw [hq,hroot] at h₀; rw [hq] at h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

lemma Drawing.row_ends_in_ball {v : V} {R : ℝ} {z : Pt K} (hz : z ∈ D.rowSites hb v R) :
    D.rowB hb v z ∈ D.trueBall hb R ∧ D.rowC hb v z ∈ D.trueBall hb R := by
  let t := D.tokenOf hb v z
  obtain ⟨_,hm,hR,_⟩ := D.site_spec hb hz
  have H (s : C×ℤ) (hs : s ∈ G.sib t.1 t.2) : D.id s.1 ∈ D.trueBall hb R := by
    apply (D.mem_trueBall ..).mpr
    exact (D.rep_min hb _).trans <| (G.is_min s.1 s.2).trans <| (G.sib_pos _ _ hm s hs) ▸ hR
  exact ⟨H _ (D.left_mem _ hm),H _ (D.right_mem _ hm)⟩

/-- Movement of the two distinguished spokes in the actual ordered field. The
rank-process realization has this when every nonzero rational polynomial in each
marked squared distance was forbidden eventually. -/
def Drawing.Moving [CharZero K] : Prop := ∀ s, G.mark s.1 s.2 →
    Transcendental ℚ (distSq (D.p (D.id s.1)) (D.p (D.id (D.left s).1))) ∧
    Transcendental ℚ (distSq (D.p (D.id s.1)) (D.p (D.id (D.right s).1)))

lemma Drawing.row_moves [CharZero K] (h : D.Moving) {v : V} {R : ℝ} {z : Pt K}
    (hz : z ∈ D.rowSites hb v R) : Transcendental ℚ (distSq (D.p v) (D.p (D.rowB hb v z))) ∧
      Transcendental ℚ (distSq (D.p v) (D.p (D.rowC hb v z))) := by
  obtain ⟨hc,hm,_,_⟩ := D.site_spec hb hz
  have H := h _ hm
  rw [(congrArg D.id hc).trans (D.rep_id hb v)] at H
  exact H

private lemma ne_of_move [CharZero K] {v w : V} (h : Transcendental ℚ (distSq (D.p v) (D.p w))) : v ≠ w := by
  rintro rfl
  apply h; simpa [distSq] using (isAlgebraic_zero : IsAlgebraic ℚ (0:K))

variable [LinearOrder K] [IsStrictOrderedRing K]

private lemma cap_common_site {p p' : Pt K} {F : Finset (Pt K)} (hne : p ≠ p')
    (H : ∀ z ∈ F, Inc z p ∧ Inc z p') : F.card ≤ 2 := by
  by_contra! h; obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
  exact hne (eq_of_three hxy hxz hyz (H x hx).1 (H y hy).1 (H z hz).1
    (H x hx).2 (H y hy).2 (H z hz).2)

/-- All the fixed rows and both partner roles on the geometric sequence of true
windows, with actual centers as the site type. -/
noncomputable def Drawing.windows (b : Budget a) (hmove : D.Moving) : CofullPins.Windows V (Pt K) ℕ where
  window n := D.trueBall hb (ratio b ^ n)
  sites v n := D.rowSites hb v (ratio b ^ n)
  b := D.rowB hb
  c := D.rowC hb
  L := 2
  b_mem _ _ _ hz := (D.row_ends_in_ball hb hz).1
  c_mem _ _ _ hz := (D.row_ends_in_ball hb hz).2
  b_cap v n w := by
    classical
    let F := (D.rowSites hb v (ratio b ^ n)).filter fun z => D.rowB hb v z = w
    by_cases hf : F.Nonempty
    · obtain ⟨z,hz⟩ := hf
      have ⟨hr,hw⟩ := mem_filter.mp hz
      exact cap_common_site (D.pinj.ne (hw ▸ ne_of_move D (D.row_moves hb hmove hr).1))
        (fun z hz => ⟨(D.row_incidences hb (mem_filter.mp hz).1).1,
          (mem_filter.mp hz).2 ▸ (D.row_incidences hb (mem_filter.mp hz).1).2.1⟩)
    · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hf)).le.trans (by decide)
  c_cap v n w := by
    classical
    let F := (D.rowSites hb v (ratio b ^ n)).filter fun z => D.rowC hb v z = w
    by_cases hf : F.Nonempty
    · obtain ⟨z,hz⟩ := hf
      have ⟨hr,hw⟩ := mem_filter.mp hz
      exact cap_common_site (D.pinj.ne (hw ▸ ne_of_move D (D.row_moves hb hmove hr).2))
        (fun z hz => ⟨(D.row_incidences hb (mem_filter.mp hz).1).1,
          (mem_filter.mp hz).2 ▸ (D.row_incidences hb (mem_filter.mp hz).1).2.2⟩)
    · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hf)).le.trans (by decide)

lemma Drawing.planarWindows (b : Budget a) (hmove : D.Moving) :
    CofullPins.Planar (D.windows hb b hmove) Set.univ D.p (fun e => e) :=
  D.planar_of_row_geometry _ _ _ (fun _ _ _ _ _ _ _ _ _ _ h => h)
    (fun _ _ _ _ hz => D.distinct _ (D.site_spec hb hz).2.1)
    (fun _ _ _ _ hz => D.row_incidences hb hz) (fun _ _ _ _ hz => D.row_moves hb hmove hz)

/-- Every retained trajectory has a regular original time for every tracking
accuracy, with the *same* speed and frequency cutoffs but arbitrary startup time. -/
def Recurrent (G : Clocks C a) (w0 η : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∀ c : C, ∃ k L, G.Regular c k w0 η e L

/-- A single fixed clock supplies linearly many retained primary incidences in all
large central windows, with a constant independent of which fixed clock is used.
The radius past which this occurs is allowed to depend on the clock. -/
theorem times_persistent (G : Clocks C a) {w0 η : ℝ} (hw : 0 < w0) (hη : 0 < η)
    (hη' : η ≤ 1) (hrec : G.Recurrent w0 η) (c : C) :
    ∀ᶠ R : ℝ in atTop, ∃ T : Finset ℤ, (η/8)*R ≤ T.card ∧
      ∀ t ∈ T, G.mark c t ∧ ‖G.X c t‖ ≤ R := by
  let e := (η/16)/(4/w0+4)
  have he : 0 < e := by dsimp [e]; positivity
  have hsmall : e*(4/w0+4) ≤ η*(1/4)/4 := by
    dsimp [e]; rw [div_mul_cancel₀ _ (by positivity)]; nlinarith
  obtain ⟨k,L,hk⟩ := hrec e he c
  obtain ⟨d,fr,hwd,hd,hfr,hX,hfreq⟩ := hk
  filter_upwards [eventually_ge_atTop (8:ℝ),eventually_ge_atTop L,
    eventually_ge_atTop (2*(‖G.X c k‖+1))] with R hR hL hx
  obtain ⟨_,_,_,T,hcap,hT⟩ := ShadowClock104.exists_shadow_and_many_marks hX hfreq (G.is_unit c)
    hw hwd hd (t:=0) (by simp; linarith) he.le hη.le hη' hfr (by linarith) hL
    (show (1:ℝ)/4 ≤ 1 by norm_num) (by linarith) hsmall
  refine ⟨T,by linarith,?_⟩
  intro t ht
  obtain ⟨hm,_,hp,_⟩ := hT t ht
  simp only [zero_smul,add_zero] at hp
  have H := norm_sub_le_norm_sub_add_norm_sub (G.X c t) (G.X c k) (0:Plane)
  simp only [sub_zero] at H
  exact ⟨hm,by linarith⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma Drawing.rowSites_persistent {w0 η : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1)
    (hrec : G.Recurrent w0 η) (v : V) :
    ∀ᶠ R : ℝ in atTop, (η/8)*R ≤ (D.rowSites hb v R).card := by
  classical
  filter_upwards [G.times_persistent hw hη hη' hrec (D.rep hb v)] with R hr
  rcases hr with ⟨T,hcard,hT⟩
  apply hcard.trans; apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun t => D.q (D.rep hb v,t))
  · intro t ht
    exact mem_image.mpr ⟨_,(D.mem_rowTimes hb).mpr ⟨rfl,hT t ht⟩,rfl⟩
  · intro t ht t' ht'
    exact D.qinj (D.rep hb v) (x₁:=t) (x₂:=t') (hT t ht).1 (hT t' ht').1

/-- From one stationary sample meeting the two deterministic clock properties to
actual, infinitely many fixed pins over one finitely generated subfield of the
original ordered hyperreal realization. The extra remaining geometric input is the
finite static estimate on real twinned circle marks. -/
theorem Drawing.exists_fixed_pin_diagram [Nonempty V] (D : G.Drawing V Hyperreal) (b : Budget a)
    (hmove : D.Moving) {w0 η B : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1)
    (hrec : G.Recurrent w0 η) (herr : G.ErrorControl b w0 η)
    (growth : ∀ᶠ R : ℝ in atTop, ((G.ballStrands hb R).card:ℝ) ≤ B*R)
    (static : TwinTransfer.RealStatic) :
    let S (n : ℕ) := D.trueBall hb (ratio b^n)
    ∃ n₀ : ℕ, let F := ShellSeed.seedField D.p (S n₀)
      ((fun n => ((ShellSeed.off F D.p (S n)).card:ℝ)) =o[atTop] (fun n : ℕ => ratio b^n)) ∧
      Nonempty (CofullPins.Diagram F (Pt Hyperreal) ℕ atTop) := by
  classical
  let W := D.windows hb b hmove
  have hlim := tendsto_pow_atTop_atTop_of_one_lt (ratio_gt_one b)
  apply D.extract_based_rows_of_cofull hb b W (fun _ => rfl) Set.univ Set.univ_nonempty
    (fun _ => Set.subset_univ _) (fun e => e) (D.planarWindows hb b hmove) (B:=B)
    (show 0 < η/8 by positivity) _ _ (D.cofull_of_real_static hb b hw hη hη' herr growth static)
  · filter_upwards [hlim.eventually growth] with n hn
    exact (Nat.cast_le.mpr (D.trueBall_card_le_ballStrands hb _)).trans hn
  · intro v _; exact hlim.eventually (D.rowSites_persistent hb hw hη hη' hrec v)

end Erdos104.RadiusGeom.Clocks
