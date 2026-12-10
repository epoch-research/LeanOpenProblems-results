import Submission.HN.HNTemp.RibbonWings

/-! # The binary two-sum domain in a rotated ribbon frame

`oppositeSums U V` excludes coincidences and antipodes. `inFrame b E` pulls the
plane domain back by multiplication by `b`. The unrestricted sign coordinates
`angles b U` are useful for global gap alternatives; `rawAngles b U η` additionally
restricts to the transverse chart `|t| < η` required for `Admits`.
-/

noncomputable section
open Complex Real Filter Set
open scoped Topology
namespace HNRibbon

/-- Ordered opposite-sign sums, with the two parallel degeneracies removed. -/
def oppositeSums (U V : Set Circle) : Set ℂ :=
  {z | ∃ u ∈ U, ∃ v ∈ V, u ≠ v ∧ (u : ℂ) ≠ -(v : ℂ) ∧ (u : ℂ) + v = z}

/-- Pull a set in the plane back to the unit frame based at `b`. -/
def inFrame (b : Circle) (E : Set ℂ) : Set ℂ := (fun z : ℂ => (b : ℂ) * z) ⁻¹' E

@[simp] lemma mem_inFrame {b : Circle} {E : Set ℂ} {z : ℂ} :
    z ∈ inFrame b E ↔ (b : ℂ) * z ∈ E := Iff.rfl

lemma isOpen_inFrame (b : Circle) {E : Set ℂ} (hE : IsOpen E) : IsOpen (inFrame b E) :=
  hE.preimage (continuous_const.mul continuous_id)

lemma inFrame_mul (b c : Circle) (E : Set ℂ) : inFrame (b*c) E = inFrame c (inFrame b E) := by
  ext; simp only [mem_inFrame, Circle.coe_mul, mul_assoc]

/-- The direction of angular offset `t` from `b`. -/
def phase (b : Circle) (t : ℝ) : Circle := b * Circle.exp t

@[simp] lemma phase_zero (b : Circle) : phase b 0 = b := by simp [phase]
lemma coe_exp_eq_cis (t : ℝ) : (Circle.exp t : ℂ) = cis t := rfl
lemma coe_phase (b : Circle) (t : ℝ) : (phase b t : ℂ) = (b : ℂ) * cis t := rfl

@[fun_prop] lemma continuous_phase (b : Circle) : Continuous (phase b) :=
  continuous_const.mul Circle.exp.continuous

lemma isOpenMap_phase (b : Circle) : IsOpenMap (phase b) :=
  (isOpenMap_mul_left b).comp isLocalHomeomorph_circleExp.isOpenMap

/-- The full (periodic) real coordinates of a sign. -/
def angles (b : Circle) (U : Set Circle) : Set ℝ := phase b ⁻¹' U

@[simp] lemma mem_angles {b : Circle} {U : Set Circle} {t : ℝ} :
    t ∈ angles b U ↔ b * Circle.exp t ∈ U := Iff.rfl

lemma isOpen_angles (b : Circle) {U : Set Circle} (hU : IsOpen U) : IsOpen (angles b U) :=
  hU.preimage (continuous_phase b)

lemma disjoint_angles (b : Circle) {U V : Set Circle} (hd : Disjoint U V) :
    Disjoint (angles b U) (angles b V) := hd.preimage _

lemma dense_angles_union (b : Circle) {U V : Set Circle} (hd : Dense (U ∪ V)) :
    Dense (angles b U ∪ angles b V) := hd.preimage (isOpenMap_phase b)

lemma closure_angles (b : Circle) (U : Set Circle) : closure (angles b U) = angles b (closure U) :=
  ((isOpenMap_phase b).preimage_closure_eq_closure_preimage (continuous_phase b) U).symm

/-- In particular the *global* boundary hypothesis of a line gap theorem survives
passage to the unrestricted angular coordinates. -/
lemma boundary_angles (b : Circle) {U V : Set Circle}
    (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V) :
    (angles b U ∪ angles b V)ᶜ ⊆ closure (angles b U) ∩ closure (angles b V) := by
  rw [closure_angles, closure_angles]
  exact fun _ ht => hK ht

/-- Clip the angular sign to the common transverse window around this frame. -/
def rawAngles (b : Circle) (U : Set Circle) (η : ℝ) : Set ℝ := angles b U ∩ {t | |t| < η}

lemma mem_rawAngles {b : Circle} {U : Set Circle} {η t : ℝ} :
    t ∈ rawAngles b U η ↔ b * Circle.exp t ∈ U ∧ |t| < η := Iff.rfl

lemma isOpen_rawAngles (b : Circle) {U : Set Circle} (hU : IsOpen U) (η : ℝ) :
    IsOpen (rawAngles b U η) := (isOpen_angles b hU).inter (isOpen_lt continuous_abs continuous_const)

lemma disjoint_rawAngles (b : Circle) {U V : Set Circle} (hd : Disjoint U V) (η : ℝ) :
    Disjoint (rawAngles b U η) (rawAngles b V η) :=
  (disjoint_angles b hd).mono inter_subset_left inter_subset_left

lemma mem_closure_rawAngles {b : Circle} {U : Set Circle} {η t : ℝ} (ht : |t| < η) :
    t ∈ closure (rawAngles b U η) ↔ b * Circle.exp t ∈ closure U := by
  change _ ↔ t ∈ angles b (closure U)
  rw [← closure_angles]
  exact ⟨fun hc => closure_mono (inter_subset_left (s := angles b U) (t := {t | |t| < η})) hc,
    fun hc => (isOpen_lt continuous_abs continuous_const).closure_inter ⟨hc, ht⟩⟩

lemma boundary_rawAngles (b : Circle) {U V : Set Circle} {η t : ℝ}
    (hK : (U ∪ V)ᶜ ⊆ closure U ∩ closure V) (ht : |t| < η)
    (h : t ∉ rawAngles b U η ∪ rawAngles b V η) :
    t ∈ closure (rawAngles b U η) ∩ closure (rawAngles b V η) := by
  have hk : b * Circle.exp t ∈ (U ∪ V)ᶜ :=
    fun hs => h (hs.elim (fun hu => Or.inl ⟨hu,ht⟩) (fun hv => Or.inr ⟨hv,ht⟩))
  exact ⟨(mem_closure_rawAngles ht).2 (hK hk).1, (mem_closure_rawAngles ht).2 (hK hk).2⟩

/-- A wide pure side in the circle yields the wide-side hypothesis for the
ribbon theorems, with no endpoint included. -/
lemma wide_rawAngles {b : Circle} {U : Set Circle} {L : ℝ} (η : ℝ)
    (hleft : ∀ t ∈ Ioo (-L) 0, b * Circle.exp t ∈ U) :
    Ioo (-(min L η)) 0 ⊆ rawAngles b U η := by
  intro t ht
  have h₁ := min_le_left L η
  have h₂ := min_le_right L η
  obtain ⟨hlo, hhi⟩ := ht
  exact mem_rawAngles.mpr ⟨hleft t ⟨by linarith,hhi⟩, by rw [abs_of_neg hhi]; linarith⟩

/-- For two unit directions, nonparallel means neither equal nor antipodal. -/
def Transverse (u v : Circle) : Prop := u ≠ v ∧ (u : ℂ) ≠ -(v : ℂ)

lemma Transverse.symm {u v : Circle} (h : Transverse u v) : Transverse v u :=
  ⟨h.1.symm, fun e => h.2 (by rw [e, neg_neg])⟩

lemma Transverse.mul_left {u v : Circle} (h : Transverse u v) (b : Circle) :
    Transverse (b*u) (b*v) := by
  refine ⟨fun he => h.1 (mul_left_cancel he), fun he => h.2 ?_⟩
  apply mul_left_cancel₀ b.coe_ne_zero
  simpa only [Circle.coe_mul, mul_neg] using he

lemma Transverse.neg_right {u v : Circle} (h : Transverse u v) : Transverse u (-v) := by
  refine ⟨fun e => h.2 (congrArg ((↑) : Circle → ℂ) e), fun e => h.1 (Circle.ext ?_)⟩
  simpa only [Circle.coe_neg, neg_neg] using e

lemma isOpen_transverse : IsOpen {p : Circle × Circle | Transverse p.1 p.2} :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    (isOpen_ne_fun (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd).neg)

/-- Each ordered transverse decomposition persists on an open angular rectangle. -/
lemma Transverse.eventually_phase {u v : Circle} (h : Transverse u v) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 0, Transverse (phase u p.1) (phase v p.2) := by
  have hc := ((continuous_phase u).comp continuous_fst).prodMk
    ((continuous_phase v).comp continuous_snd)
  exact hc.continuousAt.eventually (isOpen_transverse.mem_nhds (by simpa using h))

lemma transverse_one_exp_iff (β : ℝ) : Transverse 1 (Circle.exp β) ↔ Real.sin β ≠ 0 := by
  constructor
  · intro h hs
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
    · apply h.1
      apply Circle.ext
      apply Complex.ext <;> simp only [Circle.coe_one, coe_exp_eq_cis, Complex.one_re,
        Complex.one_im, cis_re, cis_im, hc, hs]
    · apply h.2
      apply Complex.ext <;> simp only [Circle.coe_one, coe_exp_eq_cis, Complex.one_re,
        Complex.one_im, Complex.neg_re, Complex.neg_im, cis_re, cis_im, hc, hs, neg_neg, neg_zero]
  · intro hs
    constructor
    · intro e
      have he := congrArg (fun z : Circle => (z : ℂ).im) e
      apply hs
      simpa only [Circle.coe_one, coe_exp_eq_cis, Complex.one_im, cis_im] using he.symm
    · intro e
      have he := congrArg Complex.im e
      simp only [Circle.coe_one, coe_exp_eq_cis, Complex.one_im, Complex.neg_im, cis_im] at he
      exact hs (by linarith)

lemma sixty.neg {β : ℝ} (h : sixty β) : sixty (-β) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (neg_neg _)

private lemma transverse_branches {β : ℝ} (h : sixty β) :
    Transverse (Circle.exp β) (Circle.exp (-β)) := by
  constructor
  · intro e
    have he := congrArg (fun z : Circle => (z : ℂ).im) e
    simp only [coe_exp_eq_cis, cis_im, Real.sin_neg] at he
    exact sin_ne_of_sixty h (by linarith)
  · intro e
    have he := congrArg Complex.re e
    simp only [coe_exp_eq_cis, Complex.neg_re, cis_re, Real.cos_neg] at he
    rcases h with rfl | rfl <;> norm_num [Real.cos_pi_div_three] at he

/-- All three ordered pairs of summands are transverse throughout the window,
in *both* orientations. This geometric condition is independent of the signs and frame. -/
def RibbonWindow (η : ℝ) : Prop := ∀ β, sixty β → ∀ t s : ℝ, |t| < η → |s| < η →
  Transverse (Circle.exp (β+t)) (Circle.exp (-β+s)) ∧
  Transverse (Circle.exp t) (-Circle.exp (β+s)) ∧
  Transverse (Circle.exp t) (Circle.exp (-β+s))

private lemma eventually_ribbon_pairs {β : ℝ} (h : sixty β) : ∀ᶠ p : ℝ × ℝ in 𝓝 0,
    Transverse (Circle.exp (β+p.1)) (Circle.exp (-β+p.2)) ∧
    Transverse (Circle.exp p.1) (-Circle.exp (β+p.2)) ∧
    Transverse (Circle.exp p.1) (Circle.exp (-β+p.2)) := by
  have h₁ := (transverse_branches h).eventually_phase
  have h₂ := ((transverse_one_exp_iff β).2 (sin_ne_of_sixty h)).neg_right.eventually_phase
  have h₃ := ((transverse_one_exp_iff (-β)).2 (sin_ne_of_sixty h.neg)).eventually_phase
  simpa only [Circle.exp_add, phase, neg_mul, one_mul] using h₁.and (h₂.and h₃)

lemma exists_ribbonWindow : ∃ η > (0 : ℝ), RibbonWindow η := by
  have hpos := eventually_ribbon_pairs (β := π/3) (Or.inl rfl)
  have hneg := eventually_ribbon_pairs (β := -(π/3)) (Or.inr rfl)
  obtain ⟨η,hη,H⟩ := eventually_square (hpos.and hneg)
  refine ⟨η,hη,fun β hβ t s ht hs => ?_⟩
  rcases hβ with rfl | rfl
  · exact (H t s ht hs).1
  · exact (H t s ht hs).2

lemma RibbonWindow.mono {η η' : ℝ} (H : RibbonWindow η) (h : η' ≤ η) : RibbonWindow η' :=
  fun β hβ t s ht hs => H β hβ t s (ht.trans_le h) (hs.trans_le h)

/-- The rotation by one sixth of a turn. -/
def rot60 : Circle := Circle.exp (π/3)

lemma rot60_cube : rot60 ^ 3 = -1 := by
  rw [rot60, ← Circle.exp_natCast_mul, show (↑(3 : ℕ) : ℝ) * (π/3) = π by ring]
  apply Circle.ext
  exact Complex.exp_pi_mul_I

/-- `r` interchanges the two signs exactly. -/
structure Swaps (r : Circle) (U V : Set Circle) : Prop where
  left (z : Circle) : r*z ∈ U ↔ z ∈ V
  right (z : Circle) : r*z ∈ V ↔ z ∈ U

lemma Swaps.symm {r : Circle} {U V : Set Circle} (h : Swaps r U V) : Swaps r V U :=
  ⟨h.right, h.left⟩

lemma Swaps.inv {r : Circle} {U V : Set Circle} (h : Swaps r U V) : Swaps r⁻¹ U V :=
  ⟨fun z => by simpa using (h.right (r⁻¹*z)).symm,
   fun z => by simpa using (h.left (r⁻¹*z)).symm⟩

lemma Swaps.cube {r : Circle} {U V : Set Circle} (h : Swaps r U V) : Swaps (r^3) U V := by
  have he (z : Circle) : r^3 * z = r*(r*(r*z)) := by simp only [pow_succ', pow_zero, mul_one, mul_assoc]
  exact ⟨fun z => (he z) ▸ (h.left _).trans ((h.right _).trans (h.left _)),
    fun z => (he z) ▸ (h.right _).trans ((h.left _).trans (h.right _))⟩

lemma Swaps.neg_one {U V : Set Circle} (h : Swaps rot60 U V) : Swaps (-1) U V :=
  rot60_cube ▸ h.cube

lemma Swaps.of_sixty {U V : Set Circle} (h : Swaps rot60 U V) {β : ℝ} (hb : sixty β) :
    Swaps (Circle.exp β) U V := by
  rcases hb with rfl | rfl
  · exact h
  · rw [Circle.exp_neg]; exact h.inv

lemma phase_add (b : Circle) (θ t : ℝ) : phase b (θ+t) = Circle.exp θ * phase b t := by
  simp [phase, mul_left_comm]

lemma sum_mem_inFrame {b u v : Circle} {U V : Set Circle} (hu : b*u ∈ U) (hv : b*v ∈ V)
    (ht : Transverse u v) : (u : ℂ) + v ∈ inFrame b (oppositeSums U V) :=
  ⟨b*u, hu, b*v, hv, (ht.mul_left b).1, (ht.mul_left b).2, (mul_add ..).symm⟩

lemma sum_mem_inFrame_rev {b u v : Circle} {U V : Set Circle} (hu : b*u ∈ V) (hv : b*v ∈ U)
    (ht : Transverse u v) : (u : ℂ) + v ∈ inFrame b (oppositeSums U V) := by
  rw [add_comm]; exact sum_mem_inFrame hv hu ht.symm

/-- The shifts `β` and `-β` swap signs, whereas the shift implicit in
`-exp (β+w)` swaps twice. The apex therefore takes two *raw plus* angles. -/
theorem RibbonWindow.admits {η : ℝ} (H : RibbonWindow η) {U V : Set Circle}
    (h : Swaps rot60 U V) (b : Circle) {β : ℝ} (hb : sixty β) :
    Admits (inFrame b (oppositeSums U V)) β (rawAngles b U η) (rawAngles b V η) := by
  have hp := h.of_sixty hb
  have hm := h.of_sixty hb.neg
  constructor
  · intro t ht s hs
    change (Circle.exp (β+t) : ℂ) + (Circle.exp (-β+s) : ℂ) ∈ _
    apply sum_mem_inFrame_rev _ _ (H β hb t s ht.2 hs.2).1
    · change phase b (β+t) ∈ V
      rw [phase_add]; exact (hp.right _).2 ht.1
    · change phase b (-β+s) ∈ U
      rw [phase_add]; exact (hm.left _).2 hs.1
  · intro d hd w hw
    rw [sub_eq_add_neg]
    change (Circle.exp d : ℂ) + ((-(Circle.exp (β+w)) : Circle) : ℂ) ∈ _
    apply sum_mem_inFrame_rev hd.1 _ (H β hb d w hd.2 hw.2).2.1
    have hv : phase b (β+w) ∈ V := by rw [phase_add]; exact (hp.right _).2 hw.1
    simpa only [neg_one_mul, phase, mul_neg] using (h.neg_one.left _).2 hv
  · intro a ha v hv
    change (Circle.exp a : ℂ) + (Circle.exp (-β+v) : ℂ) ∈ _
    apply sum_mem_inFrame ha.1 _ (H β hb a v ha.2 hv.2).2.2
    change phase b (-β+v) ∈ V
    rw [phase_add]; exact (hm.right _).2 hv.1

/-- One choice of angular radius works for both ribbon orientations simultaneously. -/
theorem exists_admits_rawAngles {U V : Set Circle} (h : Swaps rot60 U V) (b : Circle) :
    ∃ η > (0 : ℝ), ∀ β, sixty β →
      Admits (inFrame b (oppositeSums U V)) β (rawAngles b U η) (rawAngles b V η) := by
  obtain ⟨η,hη,H⟩ := exists_ribbonWindow
  exact ⟨η,hη,fun _ hb => H.admits h b hb⟩

/-! ### Open two-sum domains -/

lemma transverse_mul_left_iff (b u v : Circle) : Transverse (b*u) (b*v) ↔ Transverse u v :=
  ⟨fun h => by simpa using h.mul_left b⁻¹, fun h => h.mul_left b⟩

/-- A full plane neighborhood comes from each transverse pair of sign neighborhoods.
Rotate the first direction to 1; the second then has nonzero sine. `invPair` gives
continuous angular coordinates of nearby *plane points*, not just of points on an arc. -/
theorem oppositeSums_mem_nhds {u v : Circle} {U V : Set Circle} (hu : U ∈ 𝓝 u)
    (hv : V ∈ 𝓝 v) (ht : Transverse u v) : oppositeSums U V ∈ 𝓝 ((u : ℂ) + v) := by
  obtain ⟨β,hβ⟩ := Circle.exp_surjective (u⁻¹*v)
  have he : phase u β = v := by simp [phase, hβ]
  have hsin : Real.sin β ≠ 0 := (transverse_one_exp_iff β).1
    ((transverse_mul_left_iff u 1 _).1 (by simpa only [mul_one, hβ, mul_inv_cancel_left] using ht))
  let C := invPair β hsin
  let q : ℂ → ℂ := fun z => (u : ℂ)⁻¹*z
  have hq : q ((u : ℂ)+v) = pair β 0 := by
    have hcoe := congrArg ((↑) : Circle → ℂ) hβ
    simpa only [q, pair, mul_add, inv_mul_cancel₀ u.coe_ne_zero, Prod.fst_zero, Prod.snd_zero,
      add_zero, cis_zero, coe_exp_eq_cis, Circle.coe_mul, Circle.coe_inv] using congrArg (1 + ·) hcoe.symm
  have hqt : Tendsto q (𝓝 ((u : ℂ)+v)) (𝓝 (pair β 0)) := hq ▸
    (continuous_const.mul continuous_id : Continuous q).continuousAt.tendsto
  let p : ℂ → ℝ × ℝ := fun z => C.inv (q z)
  have hpt : Tendsto p (𝓝 ((u : ℂ)+v)) (𝓝 0) :=
    C.left.self_of_nhds ▸ (C.inv_smooth.continuousAt.tendsto.comp hqt)
  have hu' : ∀ᶠ p : ℝ × ℝ in 𝓝 0, phase u p.1 ∈ U :=
    ((continuous_phase u).comp continuous_fst).continuousAt.eventually (by simpa using hu)
  have hv' : ∀ᶠ p : ℝ × ℝ in 𝓝 0, phase v p.2 ∈ V :=
    ((continuous_phase v).comp continuous_snd).continuousAt.eventually (by simpa using hv)
  have he' : (u : ℂ)*cis β = (v : ℂ) := congrArg ((↑) : Circle → ℂ) he
  filter_upwards [hpt.eventually hu', hpt.eventually hv', hpt.eventually ht.eventually_phase,
    hqt.eventually C.right] with z hU hV hT hZ
  refine ⟨_,hU,_,hV,hT.1,hT.2,?_⟩
  calc
    (phase u (p z).1 : ℂ) + phase v (p z).2 = (u : ℂ)*pair β (p z) := by
      simp only [coe_phase, pair, cis_add, mul_add, ← mul_assoc, he']
    _ = (u : ℂ)*q z := congrArg ((u : ℂ) * ·) hZ
    _ = z := mul_inv_cancel_left₀ u.coe_ne_zero _

theorem isOpen_oppositeSums {U V : Set Circle} (hU : IsOpen U) (hV : IsOpen V) :
    IsOpen (oppositeSums U V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨u,hu,v,hv,hne,hneg,rfl⟩
  exact oppositeSums_mem_nhds (hU.mem_nhds hu) (hV.mem_nhds hv) ⟨hne,hneg⟩

/-! ### Symmetries of the sign domains and their frames -/

lemma oppositeSums_comm (U V : Set Circle) : oppositeSums U V = oppositeSums V U := by
  have H (A B : Set Circle) : oppositeSums A B ⊆ oppositeSums B A := by
    rintro z ⟨u,hu,v,hv,h₁,h₂,rfl⟩
    have ht : Transverse v u := Transverse.symm ⟨h₁,h₂⟩
    exact ⟨v,hv,u,hu,ht.1,ht.2,add_comm ..⟩
  exact Subset.antisymm (H U V) (H V U)

lemma Swaps.mapsTo_oppositeSums {r : Circle} {U V : Set Circle} (h : Swaps r U V) :
    MapsTo (fun z : ℂ => (r : ℂ)*z) (oppositeSums U V) (oppositeSums U V) := by
  rintro z ⟨u,hu,v,hv,h₁,h₂,rfl⟩
  have ht : Transverse (r*v) (r*u) := (Transverse.symm ⟨h₁,h₂⟩).mul_left r
  exact ⟨_, (h.left v).2 hv, _, (h.right u).2 hu, ht.1, ht.2, by
    change (r : ℂ)*v + (r : ℂ)*u = (r : ℂ)*((u : ℂ)+v)
    rw [mul_add, add_comm]⟩

theorem Swaps.mul_mem_oppositeSums_iff {r : Circle} {U V : Set Circle} (h : Swaps r U V) (z : ℂ) :
    (r : ℂ)*z ∈ oppositeSums U V ↔ z ∈ oppositeSums U V := by
  refine ⟨fun hz => ?_, fun hz => h.mapsTo_oppositeSums hz⟩
  simpa only [Circle.coe_inv, inv_mul_cancel_left₀ r.coe_ne_zero] using h.inv.mapsTo_oppositeSums hz

/-- Invariance also holds *after* an arbitrary change of frame. -/
theorem Swaps.mul_mem_inFrame_iff {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle)
    (z : ℂ) : (r : ℂ)*z ∈ inFrame b (oppositeSums U V) ↔ z ∈ inFrame b (oppositeSums U V) := by
  simpa only [mem_inFrame, mul_left_comm (b : ℂ) (r : ℂ)] using h.mul_mem_oppositeSums_iff ((b : ℂ)*z)

lemma Swaps.pow_mul_mem_inFrame_iff {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle)
    (n : ℕ) (z : ℂ) : (r : ℂ)^n*z ∈ inFrame b (oppositeSums U V) ↔
      z ∈ inFrame b (oppositeSums U V) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, h.mul_mem_inFrame_iff, ih]

/-- Advancing the frame by `r` fixes its domain, but exchanges its angular signs. -/
lemma Swaps.inFrame_mul_left {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle) :
    inFrame (r*b) (oppositeSums U V) = inFrame b (oppositeSums U V) := by
  ext z; simpa only [mem_inFrame, Circle.coe_mul, mul_assoc] using h.mul_mem_oppositeSums_iff ((b : ℂ)*z)

lemma Swaps.angles_mul_left {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle) :
    angles (r*b) U = angles b V := by
  ext t; simpa only [mem_angles, mul_assoc] using h.left (b*Circle.exp t)

lemma Swaps.rawAngles_mul_left {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle)
    (η : ℝ) : rawAngles (r*b) U η = rawAngles b V η := by rw [rawAngles, h.angles_mul_left]; rfl

/-! ### Transport without any assumption on the colors of the rotated points -/

lemma norm_rotate_sub (b : Circle) (w z : ℂ) : ‖(b : ℂ)*w - (b : ℂ)*z‖ = ‖w-z‖ := by
  rw [← mul_sub, norm_mul, Circle.norm_coe, one_mul]

lemma dist_rotate (b : Circle) (w z : ℂ) : dist ((b : ℂ)*w) ((b : ℂ)*z) = dist w z := by
  rw [dist_eq_norm, norm_rotate_sub, dist_eq_norm]

lemma mapsTo_triLocus_rotate (b : Circle) {E F : Set ℂ} (h : MapsTo (fun z : ℂ => (b : ℂ)*z) E F) :
    MapsTo (fun z : ℂ => (b : ℂ)*z) (TriLocus E) (TriLocus F) := by
  rintro z ⟨hz,y,hy,W,hW,h₁,h₂,h₃⟩
  exact ⟨h hz, _, h hy, _, h hW, (norm_rotate_sub b y z).trans h₁,
    (norm_rotate_sub b W z).trans h₂, (norm_rotate_sub b W y).trans h₃⟩

private lemma inv_mapsTo_inFrame (b : Circle) (E : Set ℂ) :
    MapsTo (fun z : ℂ => (b⁻¹ : Circle) * z) E (inFrame b E) := by
  intro z hz
  simpa only [mem_inFrame, Circle.coe_inv, mul_inv_cancel_left₀ b.coe_ne_zero] using hz

theorem triLocus_inFrame (b : Circle) (E : Set ℂ) : TriLocus (inFrame b E) = inFrame b (TriLocus E) := by
  refine Subset.antisymm (mapsTo_triLocus_rotate b (show MapsTo _ (inFrame b E) E from fun _ hz => hz)) ?_
  intro z hz
  change (b : ℂ)*z ∈ TriLocus E at hz
  simpa only [Circle.coe_inv, inv_mul_cancel_left₀ b.coe_ne_zero] using
    mapsTo_triLocus_rotate b⁻¹ (inv_mapsTo_inFrame b E) hz

/-- Rotate an entire continuous approximant, preserving its error on every
compact interval. No sign or openness hypotheses are needed here. -/
theorem ArcsNear.rotate {B C : Set ℂ} {lo hi : ℝ} {Z : ℝ → ℂ} (H : ArcsNear B lo hi Z)
    (b : Circle) (hm : MapsTo (fun z : ℂ => (b : ℂ)*z) B C) :
    ArcsNear C lo hi (fun t => (b : ℂ)*Z t) := by
  intro u v hu huv hv ε hε
  obtain ⟨σ,hσ,hmem⟩ := H u v hu huv hv ε hε
  exact ⟨fun t => (b : ℂ)*σ t, continuousOn_const.mul hσ, fun t ht =>
    ⟨hm (hmem t ht).1, (dist_rotate b _ _).trans_lt (hmem t ht).2⟩⟩

theorem arcsNear_inFrame_iff (b : Circle) {B : Set ℂ} {lo hi : ℝ} {Z : ℝ → ℂ} :
    ArcsNear (inFrame b B) lo hi Z ↔ ArcsNear B lo hi (fun t => (b : ℂ)*Z t) := by
  refine ⟨fun h => h.rotate b (fun _ hz => hz), fun h => ?_⟩
  simpa only [Circle.coe_inv, inv_mul_cancel_left₀ b.coe_ne_zero] using
    h.rotate b⁻¹ (inv_mapsTo_inFrame b B)

/-- Undo angular normalization for the actual ribbon output. -/
theorem arcsNear_triLocus_inFrame_iff (b : Circle) {E : Set ℂ} {lo hi : ℝ} {Z : ℝ → ℂ} :
    ArcsNear (TriLocus (inFrame b E)) lo hi Z ↔ ArcsNear (TriLocus E) lo hi (fun t => (b : ℂ)*Z t) := by
  rw [triLocus_inFrame]; exact arcsNear_inFrame_iff b

/-- In a binary domain we may instead stay in the normalized frame and rotate
the triangle approximants by any power (e.g. `n = k.val` with `k : Fin 6`). -/
theorem Swaps.arcsNear_pow {r : Circle} {U V : Set Circle} (h : Swaps r U V) (b : Circle)
    (n : ℕ) {lo hi : ℝ} {Z : ℝ → ℂ} (H : ArcsNear (TriLocus (inFrame b (oppositeSums U V))) lo hi Z) :
    ArcsNear (TriLocus (inFrame b (oppositeSums U V))) lo hi (fun t => (r : ℂ)^n * Z t) := by
  let E := inFrame b (oppositeSums U V)
  have hm : MapsTo (fun z : ℂ => ((r^n : Circle) : ℂ)*z) E E :=
    fun z hz => (h.pow_mul_mem_inFrame_iff b n z).2 hz
  simpa only [Circle.coe_pow] using H.rotate (r^n) (mapsTo_triLocus_rotate _ hm)

end HNRibbon
