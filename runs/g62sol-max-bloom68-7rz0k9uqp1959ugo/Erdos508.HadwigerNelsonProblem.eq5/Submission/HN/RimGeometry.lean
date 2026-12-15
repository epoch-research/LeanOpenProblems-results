import Submission.HN.Core
import Submission.HN.GapPacking
import Submission.HN.RimExclusions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Exact rim menus of a dense open painting

The local tests of `hn-pair-locus/lower-six.md` and `hn-fourfold/rim-tests.md`.
The disjoint-menu argument uses the closed traces from
`hn-fourfold-variation/angular-packing.md` and the checked `GapPacking` lemma.

`SurvivingConnected` is the cut formulation of the graph-topology input to
the quintuple exclusion. It is an explicit hypothesis, not an axiom.
No planar graph or meridian results are used to obtain the generic angles:
transverse unit contacts already rule out a common triple arc on a rim.
The overlapping-menu geometry gives an isolated root via an exact return
map between the two fixed binary rims.
-/

open Set Metric Filter Function
open scoped Topology ComplexConjugate

namespace HN

/-- `Paint` does not require that the original open sets are regular open.
This is their regular-open enlargement; the supports have not changed. -/
def Paint.actual (P : Paint) (i : Label) : Set ℂ := interior (P.F i)

theorem Paint.actual_subset_F (P : Paint) (i : Label) : P.actual i ⊆ P.F i := interior_subset

theorem Paint.no_actual_contact (P : Paint) {i : Label} {x y : ℂ}
    (hx : x ∈ P.actual i) (hy : y ∈ P.F i) : dist x y ≠ 1 :=
  HNOpenTopology.no_contact_interior_support (P.isOpen_color i) (P.independent i) hx hy

theorem Paint.mem_actual_iff (P : Paint) {i : Label} {x : ℂ} :
    x ∈ P.actual i ↔ P.labels x = {i} := by
  constructor
  · intro hx
    ext j
    rw [Finset.mem_singleton, Paint.mem_labels]
    constructor
    · intro hj
      by_contra hji
      obtain ⟨y, hy, hj'⟩ := mem_closure_iff.mp hj _ isOpen_interior hx
      exact P.no_other_F_of_openColor hji hj' (P.actual_subset_F i hy)
    · rintro rfl
      exact P.actual_subset_F _ hx
  · intro h
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [P.ceiling_nhds x] with y hy
    obtain ⟨j, hj⟩ := P.labels_nonempty y
    have hj' : j = i := by simpa [h] using hy hj
    subst j
    exact (P.mem_labels _ _).mp hj

/-- Passing to the regular-open colors does not change any support. -/
theorem Paint.closure_actual (P : Paint) (i : Label) : closure (P.actual i) = P.F i := by
  apply Set.Subset.antisymm
  · exact closure_minimal (P.actual_subset_F i) (P.isClosed_F i)
  · exact closure_mono (interior_maximal (P.openColor_subset_F i) (P.isOpen_color i))

end HN

namespace HN.Rim

noncomputable section

/-- The angular trace of an individual closed support. -/
def supportTrace (P : Paint) (p : ℂ) (i : Label) : Set Circle := site p ⁻¹' P.F i

theorem isClosed_supportTrace (P : Paint) (p : ℂ) (i : Label) :
    IsClosed (supportTrace P p i) := (P.isClosed_F i).preimage (continuous_site p)

/-- A two-support open window can have no double-supported point that has
an exact unit neighbor inside the window. In fact such a point would force
a whole double-supported arc at the neighbor, whose strict shadow meets
the original window. -/
theorem singleton_of_active_binary (P : Paint) {U : Set ℂ} (hU : IsOpen U) {i j : Label}
    (hij : i ≠ j) (hceil : ∀ z ∈ U, P.labels z ⊆ {i,j}) {x y : ℂ}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : dist y x = 1) : ∃ k, P.labels x = {k} := by
  by_contra! h
  have both {z : ℂ} (hz : z ∈ U) (hs : ∀ k, P.labels z ≠ {k}) :
      z ∈ P.F i ∧ z ∈ P.F j := by
    have heu : P.labels z = {i,j} := by
      apply Finset.eq_of_subset_of_card_le (hceil z hz)
      have hn := Finset.card_pos.mpr (P.labels_nonempty z)
      have h1 : (P.labels z).card ≠ 1 := fun h1 ↦
        (Finset.card_eq_one.mp h1).elim fun k hk ↦ hs k hk
      simp [hij]
      omega
    simp only [← Paint.mem_labels, heu, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      and_self]
  have hboth := both hx h
  let a : Circle := ⟨y - x, by change y - x ∈ sphere (0 : ℂ) 1; exact mem_sphere_zero_iff_norm.mpr (by rw [← dist_eq_norm, hxy])⟩
  have ha : site x a = y := by unfold site a; simp
  have hall : ∀ᶠ b in 𝓝 a, site x b ∈ P.F i ∧ site x b ∈ P.F j := by
    have hY : ∀ᶠ b in 𝓝 a, site x b ∈ U :=
      (continuous_site x).continuousAt.eventually_mem (hU.mem_nhds (ha ▸ hy))
    filter_upwards [hY] with b hb
    apply both hb
    intro k hk
    have hm : k ∈ P.labels (site x b) := by simp [hk]
    have hkx : x ∈ P.F k := by
      simpa [Finset.mem_insert, Finset.mem_singleton] using
        (show k = i ∨ k = j → x ∈ P.F k from fun he ↦ he.elim (fun e ↦ e ▸ hboth.1)
          (fun e ↦ e ▸ hboth.2))
        (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hceil _ hb hm)
    exact P.no_actual_contact (P.mem_actual_iff.mpr hk) hkx (dist_site_root x b)
  have hx' : site y (-a) = x := by change y + -(y - x) = x; abel
  have hn : (-a) ∈ site y ⁻¹' U := by change site y (-a) ∈ U; rwa [hx']
  obtain ⟨b, hb, hbad⟩ := exists_avoiding_finite (hU.preimage (continuous_site y)) ⟨-a, hn⟩
    (Set.finite_singleton a |>.insert (-a))
  have hbn : b ≠ -a := fun he ↦ hbad (by simp [he])
  have hba : b ≠ a := fun he ↦ hbad (by simp [he])
  have hcontact : contact x a b = site y b := by change site (site x a) b = site y b; rw [ha]
  have hca := contact_excludes_left P (hall.mono fun _ h ↦ h.1) hba.symm
    (fun h ↦ hbn (by rw [h, neg_neg]))
  have hcb := contact_excludes_left P (hall.mono fun _ h ↦ h.2) hba.symm
    (fun h ↦ hbn (by rw [h, neg_neg]))
  rw [hcontact] at hca hcb
  obtain ⟨k, hk⟩ := P.labels_nonempty (site y b)
  have hk' : k = i ∨ k = j := by simpa only [Finset.mem_insert, Finset.mem_singleton] using hceil _ hb hk
  rcases hk' with rfl | rfl
  · exact hca ((P.mem_labels _ _).mp hk)
  · exact hcb ((P.mem_labels _ _).mp hk)

/-- An arc in three common supports is impossible. The strict shadow of
such an arc contains a connected, unit-active arc on the rim of its
midpoint, away from the two tangencies. Only two supports are available
there, but the active binary rule and connectedness force the whole
second arc into a single actual color. -/
theorem interior_common_triple_empty (P : Paint) (p : ℂ) (E : Finset Label) (hE : E.card = 3) :
    interior {a : Circle | E ⊆ P.labels (site p a)} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have harc : ∀ᶠ b in 𝓝 a, E ⊆ P.labels (site p b) := mem_interior_iff_mem_nhds.mp ha
  have ht : Tendsto (turn a) (𝓝 0) (𝓝 a) := by
    rw [show 𝓝 a = 𝓝 (turn a 0) by rw [turn_zero]]
    exact (continuous_turn a).continuousAt
  obtain ⟨ε, hε, hI⟩ := interval_of_eventually (ht.eventually harc)
  let q := site p a
  let K := (fun t ↦ site p (turn a t)) '' Icc (-ε) ε
  let U := HNOpenTopology.straddling K
  have hU : IsOpen U := HNOpenTopology.isOpen_straddling K
  have hcon : IsPreconnected K :=
    isPreconnected_Icc.image _ (((continuous_site p).comp (continuous_turn a)).continuousOn)
  have havoid {z : ℂ} (hz : z ∈ U) {k : Label} (hk : k ∈ E) : k ∉ P.labels z := by
    rw [Paint.mem_labels]
    refine P.strict_no_F hcon ?_ hz
    rintro _ ⟨t, ht, rfl⟩
    exact (P.mem_labels _ _).mp (hI t ht hk)
  have hc : (Finset.univ \ E).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), hE]
    decide
  obtain ⟨i, j, hij, hIJ⟩ := Finset.card_eq_two.mp hc
  have hceil (z : ℂ) (hz : z ∈ U) : P.labels z ⊆ {i,j} := by
    intro k hk
    rw [← hIJ]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun he ↦ havoid hz he hk⟩
  have next_in_U {b : Circle} (hba : b ≠ a) (hbn : b ≠ -a) : site q b ∈ U := by
    have hd : dist (site q b) (site p a) = 1 := dist_site_root _ _
    have hp : site q b ≠ p := by
      intro he
      apply hbn
      apply Circle.ext
      change p + (a : ℂ) + (b : ℂ) = p at he
      simp only [Circle.coe_neg]
      linear_combination he
    have hb : site q b ≠ p + 2 * (a : ℂ) := by
      intro he
      apply hba
      apply Circle.ext
      change p + (a : ℂ) + (b : ℂ) = p + 2*(a : ℂ) at he
      linear_combination he
    exact straddling_of_transverse hd (transverse_of_exact hd hp hb) hε
  let J := Icc (Real.pi / 6) (5 * Real.pi / 6)
  have hp := Real.pi_pos
  have Uarc (t : ℝ) (ht : t ∈ J) : site q (turn a t) ∈ U := by
    have ht0 : 0 < t := by linarith [ht.1]
    have htπ : t < Real.pi := by linarith [ht.2]
    have hinj := Circle.exp_injOn_Icc (a := 0) (b := Real.pi) (by linarith)
    refine next_in_U (fun he ↦ ht0.ne' ?_) (fun he ↦ htπ.ne ?_)
    · apply hinj ⟨ht0.le, htπ.le⟩ ⟨le_rfl, hp.le⟩
      exact mul_left_cancel (by simpa only [turn, Circle.exp_zero, mul_one] using he)
    · apply hinj ⟨ht0.le, htπ.le⟩ ⟨hp.le, le_rfl⟩
      apply mul_left_cancel (a := a)
      simpa [turn, mul_comm] using he
  have active (t : ℝ) (ht : t ∈ J) : ∃ k, P.labels (site q (turn a t)) = {k} := by
    by_cases hc : t ≤ Real.pi / 2
    · have hs : t + Real.pi / 3 ∈ J := ⟨by linarith [ht.1], by linarith⟩
      apply singleton_of_active_binary P hU hij hceil (Uarc _ ht) (Uarc _ hs)
      rw [turn_add_step, dist_adjacent]
    · have hs : t - Real.pi / 3 ∈ J := ⟨by linarith, by linarith [ht.2]⟩
      apply singleton_of_active_binary P hU hij hceil (Uarc _ ht) (Uarc _ hs)
      rw [dist_comm, show turn a t = rotate (turn a (t - Real.pi / 3)) by
        rw [← turn_add_step, sub_add_cancel], dist_adjacent]
  let L := (fun t ↦ site q (turn a t)) '' J
  have hL : IsPreconnected L :=
    isPreconnected_Icc.image _ (((continuous_site q).comp (continuous_turn a)).continuousOn)
  have hside : L ⊆ P.F i ∨ L ⊆ P.F j := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hL _ _ (P.isClosed_F i) (P.isClosed_F j)
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨k, hk⟩ := P.labels_nonempty (site q (turn a t))
      have hks : k ∈ ({i,j} : Finset Label) := hceil _ (Uarc _ ht) hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hks
      rcases hks with rfl | rfl
      · exact Or.inl ((P.mem_labels _ _).mp hk)
      · exact Or.inr ((P.mem_labels _ _).mp hk)
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨⟨t, ht, rfl⟩, hi, hj⟩
      obtain ⟨k, hk⟩ := active t ht
      rw [← Paint.mem_labels, hk, Finset.mem_singleton] at hi hj
      exact hij (hi.trans hj.symm)
  have hunit : dist (site q (turn a (Real.pi/2))) (site q (turn a (Real.pi/6))) = 1 := by
    rw [show Real.pi/2 = Real.pi/6 + Real.pi/3 by ring, turn_add_step, dist_adjacent]
  have ha₀ : Real.pi/6 ∈ J := ⟨le_rfl, by linarith⟩
  have ha₁ : Real.pi/2 ∈ J := ⟨by linarith, by linarith⟩
  obtain ⟨k, hk⟩ : ∃ k, L ⊆ P.F k := hside.elim (fun h ↦ ⟨i, h⟩) (fun h ↦ ⟨j, h⟩)
  have hf₀ := hk (mem_image_of_mem _ ha₀)
  have hf₁ := hk (mem_image_of_mem _ ha₁)
  obtain ⟨l, hl⟩ := active _ ha₁
  have hkl : k = l := by rwa [← Paint.mem_labels, hl, Finset.mem_singleton] at hf₁
  exact P.no_actual_contact (P.mem_actual_iff.mpr (hkl ▸ hl)) hf₀ hunit

/-- A generic site has at most two supports and avoids the relative
frontier of each individual closed support on the rim. -/
def genericSite (P : Paint) (p : ℂ) : Set Circle :=
  {a | (P.labels (site p a)).card ≤ 2} ∩ (⋂ i, (frontier (supportTrace P p i))ᶜ)

/-- All six slots of this direction are generic. The condition is dense
open, not a measure-theoretic assertion. -/
def generic (P : Paint) (p : ℂ) : Set Circle :=
  ⋂ j : Fin 6, (rotate^[j.val]) ⁻¹' genericSite P p

private theorem smallTrace_eq (P : Paint) (p : ℂ) :
    {a : Circle | (P.labels (site p a)).card ≤ 2} =
      ⋂ E : {E : Finset Label // E.card = 3}, {a | ¬ E.val ⊆ P.labels (site p a)} := by
  ext a
  simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
  constructor
  · intro h E hE hsub
    have hc := Finset.card_le_card hsub
    omega
  · intro h
    by_contra! hc
    obtain ⟨E, hE, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (P.labels (site p a)).card by omega)
    exact h E hcard hE

private theorem isClosed_commonTrace (P : Paint) (p : ℂ) (E : Finset Label) :
    IsClosed {a : Circle | E ⊆ P.labels (site p a)} := by
  have he : {a : Circle | E ⊆ P.labels (site p a)} = ⋂ i : E, supportTrace P p i := by
    ext a; simp [supportTrace, Finset.subset_iff]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_supportTrace P p i

private theorem genericSite_open_dense (P : Paint) (p : ℂ) :
    IsOpen (genericSite P p) ∧ Dense (genericSite P p) := by
  rw [genericSite, smallTrace_eq]
  have ho (E : {E : Finset Label // E.card = 3}) :
      IsOpen {a | ¬ E.val ⊆ P.labels (site p a)} := (isClosed_commonTrace P p E).isOpen_compl
  have hF (i : Label) : IsOpen (frontier (supportTrace P p i))ᶜ := isClosed_frontier.isOpen_compl
  refine ⟨(isOpen_iInter_of_finite ho).inter (isOpen_iInter_of_finite hF), ?_⟩
  exact (dense_iInter_of_isOpen ho (fun E ↦ interior_eq_empty_iff_dense_compl.mp
    (interior_common_triple_empty P p E E.property))).inter_of_isOpen_left
      (dense_iInter_of_isOpen hF fun i ↦ interior_eq_empty_iff_dense_compl.mp
        (interior_frontier (isClosed_supportTrace P p i))) (isOpen_iInter_of_finite ho)

theorem isOpen_generic (P : Paint) (p : ℂ) : IsOpen (generic P p) :=
  isOpen_iInter_of_finite fun j ↦ (genericSite_open_dense P p).1.preimage (rotate.continuous.iterate j.val)

theorem dense_generic (P : Paint) (p : ℂ) : Dense (generic P p) :=
  dense_iInter_of_isOpen
    (fun j : Fin 6 ↦ (genericSite_open_dense P p).1.preimage (rotate.continuous.iterate j.val))
    (fun j ↦ (genericSite_open_dense P p).2.preimage (by
      have h : (rotate^[j.val]) = (Homeomorph.mulLeft (hexStep ^ j.val) : Circle → Circle) :=
        funext (iterate_rotate j.val)
      rw [h]
      exact (Homeomorph.mulLeft _).isOpenMap))

theorem mem_generic_iff (P : Paint) (p : ℂ) (a : Circle) :
    a ∈ generic P p ↔ ∀ j : Fin 6, (rotate^[j.val]) a ∈ genericSite P p := by
  simp [generic]

theorem rotate_mem_generic (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    rotate a ∈ generic P p := by
  rw [mem_generic_iff] at ha ⊢
  intro j
  rw [← iterate_succ_apply]
  change (rotate^[j.val + 1]) a ∈ genericSite P p
  by_cases h : (j.val + 1) < 6
  · exact ha ⟨_, h⟩
  · rw [show j.val + 1 = 6 by omega, iterate_rotate_six]
    exact ha 0

theorem prev_mem_generic (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    prev a ∈ generic P p := by
  have h (n : ℕ) : (rotate^[n]) a ∈ generic P p := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [iterate_succ_apply']; exact rotate_mem_generic P p ih
  have he : (rotate^[5]) a = prev a := by
    apply rotate.injective
    rw [rotate_prev]
    exact (iterate_succ_apply' (⇑rotate) 5 a).symm.trans (iterate_rotate_six a)
  rw [← he]
  exact h 5

theorem genericSite_of_generic (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    a ∈ genericSite P p := (mem_generic_iff P p a).mp ha 0

theorem generic_card_le_two (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    (P.labels (site p a)).card ≤ 2 := (genericSite_of_generic P p ha).1

theorem persistent_of_generic (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    ∀ᶠ b in 𝓝 a, P.labels (site p b) = P.labels (site p a) := by
  have hg := genericSite_of_generic P p ha
  have hf (i : Label) : a ∉ frontier (supportTrace P p i) := mem_iInter.mp hg.2 i
  have hin (i : Label) (hi : i ∈ P.labels (site p a)) : ∀ᶠ b in 𝓝 a, i ∈ P.labels (site p b) := by
    have hcl : a ∈ closure (supportTrace P p i) := subset_closure ((P.mem_labels _ _).mp hi)
    have h : a ∈ interior (supportTrace P p i) := by
      by_contra h; exact hf i ⟨hcl, h⟩
    exact Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp h) fun b hb ↦ (P.mem_labels _ _).mpr hb
  have hinc : ∀ᶠ b in 𝓝 a, P.labels (site p a) ⊆ P.labels (site p b) := by
    exact (Filter.eventually_all_finset (I := P.labels (site p a))).mpr hin
  have hsub : ∀ᶠ b in 𝓝 a, P.labels (site p b) ⊆ P.labels (site p a) :=
    (continuous_site p).continuousAt (P.ceiling_nhds (site p a))
  filter_upwards [hsub, hinc] with b h₁ h₂
  exact Finset.Subset.antisymm h₁ h₂

theorem arc_of_generic (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p)
    {i : Label} (hi : i ∈ P.labels (site p a)) : ∀ᶠ b in 𝓝 a, site p b ∈ P.F i := by
  filter_upwards [persistent_of_generic P p ha] with b hb
  exact (P.mem_labels _ _).mp (hb.symm ▸ hi)

theorem adjacent_generic_disjoint (P : Paint) (p : ℂ) {a : Circle} (ha : a ∈ generic P p) :
    Disjoint (P.labels (site p a)) (P.labels (site p (rotate a))) := by
  rw [Finset.disjoint_left]
  intro i hi hj
  exact adjacent_excludes P (arc_of_generic P p ha hi) ((P.mem_labels _ _).mp hj)

/-- Exact angular trace, without any genericity requirement. -/
def exactTrace (P : Paint) (p : ℂ) (E : Finset Label) : Set Circle :=
  {a | P.labels (site p a) = E}

/-- A root menu records whole doubleton palettes consisting of root labels. -/
def rootMenu (P : Paint) (p : ℂ) : Set (Finset Label) :=
  {E | E.card = 2 ∧ E ⊆ P.labels p ∧ (exactTrace P p E).Nonempty}

/-- Cut formulation of connectivity for the complete graph on the root
palette after the root menu edges have been removed. This is the local
interface for the planar nonseparation input. -/
def SurvivingConnected (P : Paint) (p : ℂ) : Prop :=
  ∀ I : Finset Label, I.Nonempty → I ⊆ P.labels p → (P.labels p \ I).Nonempty →
    ∃ i ∈ I, ∃ j ∈ P.labels p \ I, ({i,j} : Finset Label) ∉ rootMenu P p

theorem ceiling_window (P : Paint) (x : ℂ) :
    ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, P.labels y ⊆ P.labels x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (P.ceiling_nhds x)
  exact ⟨ball x r, isOpen_ball, mem_ball_self hr, fun y hy ↦ hball hy⟩

private theorem no_root_singleton (P : Paint) {p : ℂ} {a : Circle} {i : Label}
    (hi : i ∈ P.labels p) : P.labels (site p a) ≠ {i} := by
  intro he
  exact P.no_actual_contact (P.mem_actual_iff.mpr he) ((P.mem_labels _ _).mp hi) (dist_site_root p a)

theorem card_ge_two_of_root_subset (P : Paint) {p : ℂ} {a : Circle}
    (hsub : P.labels (site p a) ⊆ P.labels p) : 2 ≤ (P.labels (site p a)).card := by
  have hpos := Finset.card_pos.mpr (P.labels_nonempty (site p a))
  have hn : (P.labels (site p a)).card ≠ 1 := by
    intro he
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he
    exact no_root_singleton P (hsub (by simp [hi])) hi
  omega

theorem exact_of_root_pair_ceiling (P : Paint) {p : ℂ} {a : Circle} {E : Finset Label}
    (hE : E.card = 2) (hsub : E ⊆ P.labels p) (hceil : P.labels (site p a) ⊆ E) :
    P.labels (site p a) = E :=
  Finset.eq_of_subset_of_card_le hceil (hE.symm ▸ card_ge_two_of_root_subset P (hceil.trans hsub))

/-- Exact root doubletons give genuine relative open arcs. -/
theorem isOpen_exactTrace (P : Paint) (p : ℂ) {E : Finset Label} (hE : E.card = 2)
    (hsub : E ⊆ P.labels p) : IsOpen (exactTrace P p E) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  have hc : ∀ᶠ b in 𝓝 a, P.labels (site p b) ⊆ P.labels (site p a) :=
    (continuous_site p).continuousAt (P.ceiling_nhds (site p a))
  exact hc.mono fun b hb ↦ exact_of_root_pair_ceiling P hE hsub (ha ▸ hb)

theorem arc_of_exactTrace (P : Paint) {p : ℂ} {E : Finset Label} (hE : E ∈ rootMenu P p)
    {a : Circle} (ha : a ∈ exactTrace P p E) {i : Label} (hi : i ∈ E) :
    ∀ᶠ b in 𝓝 a, site p b ∈ P.F i := by
  filter_upwards [(isOpen_exactTrace P p hE.1 hE.2.1).mem_nhds ha] with b hb
  exact (P.mem_labels _ _).mp (show i ∈ P.labels (site p b) from hb.symm ▸ hi)

/-- The same menu edge persists at nearby centers that still support its two labels. -/
theorem rootMenu_persists (P : Paint) {p : ℂ} {E : Finset Label} (hE : E ∈ rootMenu P p) :
    ∀ᶠ y in 𝓝 p, E ⊆ P.labels y → E ∈ rootMenu P y := by
  obtain ⟨a, ha⟩ := hE.2.2
  have hc : Continuous (fun y ↦ site y a) := continuous_id.add continuous_const
  have hnear : ∀ᶠ y in 𝓝 p, P.labels (site y a) ⊆ P.labels (site p a) :=
    hc.continuousAt (P.ceiling_nhds (site p a))
  filter_upwards [hnear] with y hy hsub
  exact ⟨hE.1, hsub, a, exact_of_root_pair_ceiling P hE.1 hsub (ha ▸ hy)⟩

theorem labels_eq_erase_of_card_four (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    ∃ s : Label, P.labels p = Finset.univ.erase s := by
  have hc : (Finset.univ \ P.labels p).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hp]
    decide
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc
  refine ⟨s, ?_⟩
  ext i
  have hi := Finset.ext_iff.mp hs i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hi
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

theorem rootPair_of_generic_no_spare (P : Paint) {p : ℂ} {s : Label}
    (hp : P.labels p = Finset.univ.erase s) {a : Circle} (ha : a ∈ generic P p)
    (hs : s ∉ P.labels (site p a)) : P.labels (site p a) ∈ rootMenu P p := by
  have hsub : P.labels (site p a) ⊆ P.labels p := by
    intro i hi
    rw [hp]
    exact Finset.mem_erase.mpr ⟨fun h ↦ hs (h ▸ hi), Finset.mem_univ _⟩
  exact ⟨le_antisymm (generic_card_le_two P p ha) (card_ge_two_of_root_subset P hsub), hsub, a, rfl⟩

private theorem dist_antipodal (p : ℂ) (a : Circle) : dist (site p a) (site p (-a)) = 2 := by
  rw [site, site, dist_add_left, dist_eq_norm, Circle.coe_neg, sub_neg_eq_add, ← two_mul,
    norm_mul, Circle.norm_coe, mul_one]
  norm_num

/-- No connected unit rim can be covered by a single support. -/
theorem support_gap (P : Paint) (p : ℂ) (s : Label) : (supportTrace P p s)ᶜ.Nonempty := by
  by_contra h
  have hsub : range (site p) ⊆ P.F s := by
    rintro _ ⟨a, rfl⟩
    by_contra hn
    exact h ⟨a, hn⟩
  have hcon : IsPreconnected (range (site p)) := isPreconnected_range (continuous_site p)
  have hd := P.support_dist_le_one hcon hsub (mem_range_self (1 : Circle)) (mem_range_self (-1 : Circle))
  rw [dist_antipodal] at hd
  norm_num at hd

theorem rootMenu_nonempty_of_four (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4) :
    (rootMenu P p).Nonempty := by
  obtain ⟨s, hs⟩ := labels_eq_erase_of_card_four P hp
  obtain ⟨a, ha, hg⟩ := (dense_generic P p).inter_open_nonempty _
    (isClosed_supportTrace P p s).isOpen_compl (support_gap P p s)
  exact ⟨_, rootPair_of_generic_no_spare P hs hg (fun h ↦ ha ((P.mem_labels _ _).mp h))⟩

private theorem closed_cover_overlap {A B : Set Circle} (hA : IsClosed A) (hB : IsClosed B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hc : A ∪ B = univ) : (A ∩ B).Nonempty := by
  by_contra hn
  have he : univ ⊆ A ∨ (univ : Set Circle) ⊆ B :=
    isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ _ _ hA hB
      (by rw [hc]) (by rw [univ_inter]; exact Set.not_nonempty_iff_eq_empty.mp hn)
  rcases he with h | h
  · obtain ⟨b, hb⟩ := hBn
    exact hn ⟨b, h (mem_univ b), hb⟩
  · obtain ⟨a, ha⟩ := hAn
    exact hn ⟨a, ha, h (mem_univ a)⟩

/-- The whole rim is covered by the spare and the common label whenever every
menu pair contains that label. This is the overlapping-menu geometric input. -/
theorem rim_cover_of_common_menu_label (P : Paint) {p : ℂ} {s i : Label}
    (hp : P.labels p = Finset.univ.erase s) (hi : ∀ E ∈ rootMenu P p, i ∈ E) :
    ∀ a : Circle, site p a ∈ P.F s ∪ P.F i := by
  have hclosed := (P.isClosed_F s).union (P.isClosed_F i)
  suffices h : closure (generic P p) ⊆ site p ⁻¹' (P.F s ∪ P.F i) by
    exact fun a ↦ h (dense_generic P p a)
  apply (hclosed.preimage (continuous_site p)).closure_subset_iff.mpr
  intro a ha
  by_cases hs : s ∈ P.labels (site p a)
  · exact Or.inl ((P.mem_labels _ _).mp hs)
  · exact Or.inr ((P.mem_labels _ _).mp (hi _ (rootPair_of_generic_no_spare P hp ha hs)))

end
end Rim
end HN

open Set Metric Filter Function
open scoped Topology

namespace HN.Rim

noncomputable section

/-- The two guards exclude the union of their whole arc palettes. -/
theorem contact_disjoint (P : Paint) {p : ℂ} {a b : Circle} {E B : Finset Label}
    (ha : ∀ i ∈ E, ∀ᶠ v in 𝓝 a, site p v ∈ P.F i)
    (hb : ∀ i ∈ B, ∀ᶠ v in 𝓝 b, site p v ∈ P.F i)
    (hne : a ≠ b) (hop : a ≠ -b) : Disjoint (E ∪ B) (P.labels (contact p a b)) := by
  rw [Finset.disjoint_left]
  intro i hi hx
  rcases Finset.mem_union.mp hi with hi | hi
  · exact contact_excludes_left P (ha i hi) hne hop ((P.mem_labels _ _).mp hx)
  · exact contact_excludes_right P (hb i hi) hne hop ((P.mem_labels _ _).mp hx)

/-- In a ceiling, excluding every label but `i` forces its regular-open color. -/
theorem actual_of_only (P : Paint) {x : ℂ} {i : Label}
    (h : ∀ j ∈ P.labels x, j = i) : x ∈ P.actual i := by
  apply P.mem_actual_iff.mpr
  have hs : P.labels x ⊆ {i} := fun j hj ↦ Finset.mem_singleton.mpr (h j hj)
  exact Finset.eq_of_subset_of_card_le hs (by simpa using Finset.card_pos.mpr (P.labels_nonempty x))

/-- No unit chord in a closed source trace when the other guard ranges over
an open arc. Strict signs are established at the limiting chord; the unit
edge itself is produced only after perturbing to actual transverse guards. -/
theorem no_unit_chord_in_closed_trace {p : ℂ} {U : Set ℂ} (hU : UnitIndependent U)
    {A B : Set Circle} (hB : IsOpen B) (hBn : B.Nonempty)
    (hforce : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → a ≠ -b → contact p a b ∈ U)
    {a₀ a₁ : Circle} (ha₀ : a₀ ∈ closure A) (ha₁ : a₁ ∈ closure A) :
    dist (a₁ : ℂ) (a₀ : ℂ) ≠ 1 := by
  intro hd
  let d := (a₁ : ℂ) - (a₀ : ℂ)
  let c : Circle := ⟨d, by
    change d ∈ sphere (0 : ℂ) 1
    exact mem_sphere_zero_iff_norm.mpr (by change ‖(a₁ : ℂ) - (a₀ : ℂ)‖ = 1; rwa [← dist_eq_norm])⟩
  let Bad : Set Circle := {a₀, -a₀, a₁, -a₁, c, -c}
  have hBad : Bad.Finite := by
    unfold Bad
    exact (((((finite_singleton (-c)).insert c).insert (-a₁)).insert a₁).insert (-a₀)).insert a₀
  obtain ⟨b, hbB, hbBad⟩ := exists_avoiding_finite hB hBn hBad
  have h0 : a₀ ≠ b := fun he ↦ hbBad (by simp [Bad, ← he])
  have h1 : a₁ ≠ b := fun he ↦ hbBad (by simp [Bad, ← he])
  have h0n : a₀ ≠ -b := fun he ↦ hbBad (by simp [Bad, show b = -a₀ by rw [he, neg_neg]])
  have h1n : a₁ ≠ -b := fun he ↦ hbBad (by simp [Bad, show b = -a₁ by rw [he, neg_neg]])
  have hc : b ≠ c := fun he ↦ hbBad (by simp [Bad, he])
  have hcn : b ≠ -c := fun he ↦ hbBad (by simp [Bad, he])
  obtain ⟨N₀, M₀, hN₀, _, haN₀, hbM₀, hRect₀⟩ := contact_windows (p := p)
    isOpen_univ (mem_univ _) h0 h0n
  obtain ⟨N₁, M₁, hN₁, hM₁, haN₁, hbM₁, hRect₁⟩ := contact_windows (p := p)
    isOpen_univ (mem_univ _) h1 h1n
  have ht : Tendsto (turn b) (𝓝 0) (𝓝 b) := by
    rw [show 𝓝 b = 𝓝 (turn b 0) by rw [turn_zero]]
    exact (continuous_turn b).continuousAt
  obtain ⟨ε, hε, hI⟩ := interval_of_eventually (ht.eventually ((hM₁.inter hB).mem_nhds ⟨hbM₁,hbB⟩))
  let w := (b : ℂ) - d
  have hwd : dist w (site 0 b) = 1 := by
    rw [site, zero_add, dist_eq_norm, show w - (b : ℂ) = -d by unfold w; abel, norm_neg]
    exact Circle.norm_coe c
  have hw0 : w ≠ 0 := by
    intro he; apply hc; exact Circle.ext (sub_eq_zero.mp he)
  have hwb : w ≠ 0 + 2 * (b : ℂ) := by
    intro he; apply hcn; apply Circle.ext
    rw [Circle.coe_neg]
    change (b : ℂ) = -d
    unfold w at he
    linear_combination -he
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hlt, hgt⟩ :=
    straddling_of_transverse hwd (transverse_of_exact hwd hw0 hwb) hε
  have hdist (t : ℝ) : dist (contact p a₀ b) (contact p a₁ (turn b t)) =
      dist w (site 0 (turn b t)) := by
    simp only [dist_eq_norm]
    congr 1
    unfold contact w site d
    abel
  let L : Circle × Circle → ℝ := fun z ↦ dist (contact p z.1 b) (contact p z.2 (turn b u))
  let H : Circle × Circle → ℝ := fun z ↦ dist (contact p z.1 b) (contact p z.2 (turn b v))
  have hL : Continuous L := by unfold L contact; fun_prop
  have hH : Continuous H := by unfold H contact; fun_prop
  let W : Set (Circle × Circle) := (N₀ ×ˢ N₁) ∩ {z | L z < 1} ∩ {z | 1 < H z}
  have hW : IsOpen W := ((hN₀.prod hN₁).inter (isOpen_lt hL continuous_const)).inter
    (isOpen_lt continuous_const hH)
  have hWin : (a₀,a₁) ∈ W := ⟨⟨⟨haN₀, haN₁⟩, (hdist u).trans_lt hlt⟩, hgt.trans_eq (hdist v).symm⟩
  have hcl : (a₀,a₁) ∈ closure (A ×ˢ A) := by rw [closure_prod_eq]; exact ⟨ha₀,ha₁⟩
  obtain ⟨⟨a,a'⟩, haW, haA, ha'A⟩ := mem_closure_iff.mp hcl W hW hWin
  have hW₀ := hRect₀ a haW.1.1.1 b hbM₀
  have hUa : contact p a b ∈ U := hforce a haA b hbB hW₀.2.1 hW₀.2.2
  let C := (fun t ↦ contact p a' (turn b t)) '' Icc (-ε) ε
  have hC : IsPreconnected C := isPreconnected_Icc.image _
    ((show Continuous (fun t ↦ contact p a' (turn b t)) by unfold contact; fun_prop).continuousOn)
  have hCU : C ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    have hW₁ := hRect₁ a' haW.1.1.2 (turn b t) (hI t ht).1
    exact hforce a' ha'A _ (hI t ht).2 hW₁.2.1 hW₁.2.2
  have hstr : contact p a b ∈ HNOpenTopology.straddling C :=
    ⟨_, mem_image_of_mem _ hu, _, mem_image_of_mem _ hv, haW.1.2, haW.2⟩
  obtain ⟨y, hy, hdy⟩ := HNOpenTopology.exists_exact_unit_of_straddling hC hstr
  exact (hU hUa (hCU hy)) hdy

/-- Opposite limiting directions of mixed phases would force the root
into the closed target support. The approximating contacts are transverse. -/
theorem no_opposite_in_mixed_closed_traces {p : ℂ} {C : Set ℂ} (hC : IsClosed C)
    (hp : p ∉ C) {A B : Set Circle} (hB : IsOpen B)
    (hforce : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → a ≠ -b → contact p a b ∈ C)
    {a : Circle} (ha : a ∈ closure A) (hb : -a ∈ closure B) : False := by
  let Z : Set (Circle × Circle) := (fun z ↦ contact p z.1 z.2) ⁻¹' Cᶜ
  have hZ : IsOpen Z := hC.isOpen_compl.preimage (continuous_contact p)
  have hX : (a,-a) ∈ Z := by change contact p a (-a) ∉ C; rwa [contact_neg]
  obtain ⟨N, M, hN, hM, haN, hbM, hRect⟩ := isOpen_prod_iff.mp hZ a (-a) hX
  obtain ⟨a', ha'N, ha'A⟩ := mem_closure_iff.mp ha N hN haN
  obtain ⟨b', hb'M, hb'B⟩ := mem_closure_iff.mp hb M hM hbM
  obtain ⟨b'', ⟨hb''M,hb''B⟩, hbad⟩ := exists_avoiding_finite (hM.inter hB) ⟨b',hb'M,hb'B⟩
    ((finite_singleton (-a')).insert a')
  have hne : a' ≠ b'' := fun he ↦ hbad (by simp [←he])
  have hneg : a' ≠ -b'' := fun he ↦ hbad (by simp [show b'' = -a' by rw [he, neg_neg]])
  exact hRect (mk_mem_prod ha'N hb''M) (hforce a' ha'A b'' hb''B hne hneg)

/-- A fourfold point cannot have precisely two disjoint root doubletons in
its menu. The closed sets passed to `no_closed_gap_packing` are closures
of the exact doubleton traces, not hypothetical independent supports. -/
theorem no_disjoint_rootMenu (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    {E B : Finset Label} (hEB : Disjoint E B) (hmenu : rootMenu P p = {E,B}) : False := by
  obtain ⟨s, hs⟩ := labels_eq_erase_of_card_four P hp
  have hE : E ∈ rootMenu P p := by rw [hmenu]; simp
  have hB : B ∈ rootMenu P p := by rw [hmenu]; simp
  have hUnion : E ∪ B = P.labels p := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hE.2.1 hB.2.1)
    rw [hp, Finset.card_union_of_disjoint hEB, hE.1, hB.1]
  let A := exactTrace P p E
  let D := exactTrace P p B
  have hAo := isOpen_exactTrace P p hE.1 hE.2.1
  have hDo := isOpen_exactTrace P p hB.1 hB.2.1
  have force : ∀ a ∈ A, ∀ b ∈ D, a ≠ b → a ≠ -b → contact p a b ∈ P.actual s := by
    intro a ha b hb hne hop
    have hd := Finset.disjoint_left.mp (contact_disjoint P (fun _ hi ↦ arc_of_exactTrace P hE ha hi)
      (fun _ hi ↦ arc_of_exactTrace P hB hb hi) hne hop)
    apply actual_of_only P
    intro i hi
    by_contra! hn
    exact hd (by rw [hUnion,hs]; simp [hn]) hi
  have force' : ∀ b ∈ D, ∀ a ∈ A, b ≠ a → b ≠ -a → contact p b a ∈ P.actual s := by
    intro b hb a ha hne hop
    rw [contact_comm]
    exact force a ha b hb hne.symm (fun he ↦ hop (by rw [he, neg_neg]))
  have hind : UnitIndependent (P.actual s) := by
    intro x y hx hy
    exact P.no_actual_contact hx (P.actual_subset_F s hy)
  have root_avoid : p ∉ P.F s := by rw [← P.mem_labels, hs]; simp
  have forced_F : ∀ a ∈ A, ∀ b ∈ D, a ≠ b → a ≠ -b → contact p a b ∈ P.F s :=
    fun a ha b hb hn ho ↦ P.actual_subset_F s (force a ha b hb hn ho)
  have forced_F' : ∀ b ∈ D, ∀ a ∈ A, b ≠ a → b ≠ -a → contact p b a ∈ P.F s :=
    fun b hb a ha hn ho ↦ P.actual_subset_F s (force' b hb a ha hn ho)
  let S := (closure A ∪ closure D)ᶜ
  have hS : IsOpen S := (isClosed_closure.union isClosed_closure).isOpen_compl
  have hSF (a : Circle) (ha : a ∈ S) : site p a ∈ P.F s := by
    change a ∈ supportTrace P p s
    apply mem_closed_of_locally (dense_generic P p a) (isClosed_supportTrace P p s)
    filter_upwards [hS.mem_nhds ha] with b hb hg
    by_contra hn
    have hnr : s ∉ P.labels (site p b) := fun he ↦ hn ((P.mem_labels _ _).mp he)
    have hm := rootPair_of_generic_no_spare P hs hg hnr
    rw [hmenu] at hm
    rcases (show P.labels (site p b) = E ∨ P.labels (site p b) = B by simpa using hm) with he | he
    · exact hb (Or.inl (subset_closure (show b ∈ A from he)))
    · exact hb (Or.inr (subset_closure (show b ∈ D from he)))
  apply HNFourfoldVariation.no_closed_gap_packing rotate rotate.continuous iterate_rotate_six
    (closure A) (closure D) isClosed_closure isClosed_closure
  · intro a ⟨h₀,h₁⟩
    have h := no_unit_chord_in_closed_trace hind hDo hB.2.2 force h₀ h₁
    exact h (by simpa [site] using dist_adjacent 0 a)
  · intro a ⟨h₀,h₁⟩
    have h := no_unit_chord_in_closed_trace hind hAo hE.2.2 force' h₀ h₁
    exact h (by simpa [site] using dist_adjacent 0 a)
  · intro a h
    rw [iterate_rotate_three] at h
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact no_opposite_in_mixed_closed_traces (P.isClosed_F s) root_avoid hDo forced_F ha hb
    · exact no_opposite_in_mixed_closed_traces (P.isClosed_F s) root_avoid hAo forced_F' hb ha
  · intro a ⟨ha,hb⟩
    exact adjacent_excludes P (Filter.Eventually.mono (hS.mem_nhds ha) hSF) (hSF _ hb)

end
end HN.Rim

open Set Metric Filter Function
open scoped Topology

namespace HN.Rim

noncomputable section

private theorem triple_disjoint_pairs_impossible {A B C : Finset Label} (hA : A.card = 2)
    (hB : B.card = 2) (hC : C.card = 2) (hab : Disjoint A B) (hbc : Disjoint B C)
    (hac : Disjoint A C) : False := by
  have hc := Finset.card_le_card (Finset.subset_univ (A ∪ B ∪ C))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hac,hbc⟩),
    Finset.card_union_of_disjoint hab, hA,hB,hC] at hc
  simp at hc

private theorem repeat_has_opposite {e : Fin 6 → Finset Label} (hcard : ∀ j, (e j).card = 2)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) (hn : ¬ Injective e) :
    ∃ j, Disjoint (e j) (e (j+3)) := by
  classical
  simp only [Function.Injective, not_forall] at hn
  obtain ⟨j,k,he,hne⟩ := hn
  have hform : k = j + (k-j) := by abel
  generalize hδ : k-j = δ at hform
  have hn0 : δ ≠ 0 := by
    intro h; rw [h, add_zero] at hform; exact hne hform.symm
  rw [hform] at he
  have opposite_of_two (i : Fin 6) (h : e i = e (i+2)) : ∃ l, Disjoint (e l) (e (l+3)) :=
    ⟨i, by rw [h]; simpa only [add_assoc, show (2:Fin 6)+1=3 by decide] using hnext (i+2)⟩
  fin_cases δ
  · exact (hn0 rfl).elim
  · change e j = e (j+1) at he
    have hx := hnext j
    rw [← he] at hx
    have hcard' := hcard j
    have hzero : e j = ∅ := disjoint_self.mp hx
    simp [hzero] at hcard'
  · exact opposite_of_two j he
  · change e j = e (j+3) at he
    have h01 := hnext j
    have h12 : Disjoint (e (j+1)) (e (j+2)) := by
      simpa only [add_assoc, show (1:Fin 6)+1=2 by decide] using hnext (j+1)
    have h20 : Disjoint (e (j+2)) (e j) := by
      rw [he]
      simpa only [add_assoc, show (2:Fin 6)+1=3 by decide] using hnext (j+2)
    exact (triple_disjoint_pairs_impossible (hcard _) (hcard _) (hcard _) h01 h12 h20.symm).elim
  · change e j = e (j+4) at he
    apply opposite_of_two (j+4)
    simpa only [add_assoc, show (4:Fin 6)+2=0 by decide, add_zero] using he.symm
  · change e j = e (j+5) at he
    have hx := hnext (j+5)
    rw [add_assoc, show (5:Fin 6)+1=0 by decide, add_zero, ←he] at hx
    have hcard' := hcard j
    have hzero : e j = ∅ := disjoint_self.mp hx
    simp [hzero] at hcard'

private def occurrences (e : Fin 6 → Finset Label) (i : Label) : ℕ :=
  ∑ j, if i ∈ e j then 1 else 0

private theorem occurrences_total (e : Fin 6 → Finset Label) (hcard : ∀ j, (e j).card = 2) :
    ∑ i, occurrences e i = 12 := by
  classical
  simp only [occurrences, Finset.sum_comm (s := (Finset.univ : Finset Label))]
  have hinner (j : Fin 6) : (∑ i : Label, if i ∈ e j then 1 else 0 : ℕ) = 2 := by
    rw [Finset.sum_boole, Nat.cast_id, show Finset.univ.filter (· ∈ e j) = e j by ext; simp, hcard]
  simp [hinner]

private theorem occurrences_le_three (e : Fin 6 → Finset Label)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) (i : Label) : occurrences e i ≤ 3 := by
  have hpr (j : Fin 6) : (if i ∈ e j then 1 else 0 : ℕ) + (if i ∈ e (j+1) then 1 else 0) ≤ 1 := by
    split_ifs with hs ht
    · exact (Finset.disjoint_left.mp (hnext j) hs ht).elim
    all_goals decide
  have h0 := hpr 0
  have h2 := hpr 2
  have h4 := hpr 4
  change (if i ∈ e 0 then 1 else 0 : ℕ) + (if i ∈ e 1 then 1 else 0) ≤ 1 at h0
  change (if i ∈ e 2 then 1 else 0 : ℕ) + (if i ∈ e 3 then 1 else 0) ≤ 1 at h2
  change (if i ∈ e 4 then 1 else 0 : ℕ) + (if i ∈ e 5 then 1 else 0) ≤ 1 at h4
  rw [occurrences, Fin.sum_univ_six]
  omega

private theorem parity_of_three (e : Fin 6 → Finset Label)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) (i : Label) (hi : occurrences e i = 3) :
    (∀ j : Fin 6, i ∈ e j ↔ j.val % 2 = 0) ∨ (∀ j : Fin 6, i ∈ e j ↔ j.val % 2 = 1) := by
  have hn (j : Fin 6) : ¬ (i ∈ e j ∧ i ∈ e (j+1)) :=
    fun h ↦ Finset.disjoint_left.mp (hnext j) h.1 h.2
  have n0 : ¬ (i ∈ e 0 ∧ i ∈ e 1) := hn 0
  have n1 : ¬ (i ∈ e 1 ∧ i ∈ e 2) := hn 1
  have n2 : ¬ (i ∈ e 2 ∧ i ∈ e 3) := hn 2
  have n3 : ¬ (i ∈ e 3 ∧ i ∈ e 4) := hn 3
  have n4 : ¬ (i ∈ e 4 ∧ i ∈ e 5) := hn 4
  have n5 : ¬ (i ∈ e 5 ∧ i ∈ e 0) := hn 5
  rw [occurrences, Fin.sum_univ_six] at hi
  have hpar : (i ∈ e 0 ∧ i ∉ e 1 ∧ i ∈ e 2 ∧ i ∉ e 3 ∧ i ∈ e 4 ∧ i ∉ e 5) ∨
      (i ∉ e 0 ∧ i ∈ e 1 ∧ i ∉ e 2 ∧ i ∈ e 3 ∧ i ∉ e 4 ∧ i ∈ e 5) := by
    split_ifs at hi <;> simp_all
  rcases hpar with h | h
  · exact Or.inl (by intro j; fin_cases j <;> simp_all)
  · exact Or.inr (by intro j; fin_cases j <;> simp_all)

private theorem exists_two_threes (e : Fin 6 → Finset Label) (hcard : ∀ j, (e j).card = 2)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) :
    ∃ i j : Label, i ≠ j ∧ occurrences e i = 3 ∧ occurrences e j = 3 := by
  classical
  have htot := occurrences_total e hcard
  have hbound := occurrences_le_three e hnext
  obtain ⟨i,hi⟩ : ∃ i, occurrences e i = 3 := by
    by_contra! h
    have hle (i : Label) : occurrences e i ≤ 2 := by have h' := hbound i; have := h i; omega
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hle i
    rw [htot] at hh
    simp at hh
  obtain ⟨j,hij,hj⟩ : ∃ j, i ≠ j ∧ occurrences e j = 3 := by
    by_contra! h
    have hle (j : Label) : occurrences e j ≤ if j = i then 3 else 2 := by
      split_ifs with he
      · exact hbound j
      · have h' := hbound j
        have := h j (Ne.symm he)
        omega
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hle j
    rw [htot] at hh
    have hsum : (∑ j : Label, if j = i then 3 else 2 : ℕ) = 11 := by fin_cases i <;> decide
    omega
  exact ⟨i,j,hij,hi,hj⟩

private theorem pair_eq_of_mem_two {E : Finset Label} (hc : E.card = 2) {i j : Label}
    (hij : i ≠ j) (hi : i ∈ E) (hj : j ∈ E) : E = {i,j} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩
  · simp [hij,hc]

private theorem distinct_orbit_is_cut (e : Fin 6 → Finset Label) (hcard : ∀ j, (e j).card = 2)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) (hinj : Injective e) :
    ∃ I : Finset Label, I.card = 2 ∧ ∀ i ∈ I, ∀ j ∈ Finset.univ \ I, ∃ k, e k = {i,j} := by
  classical
  obtain ⟨i,j,hij,hi,hj⟩ := exists_two_threes e hcard hnext
  have same_impossible {t t' : Fin 6} (hne : t ≠ t') (hit : i ∈ e t) (hjt : j ∈ e t)
      (hit' : i ∈ e t') (hjt' : j ∈ e t') : False :=
    hne (hinj ((pair_eq_of_mem_two (hcard _) hij hit hjt).trans
      (pair_eq_of_mem_two (hcard _) hij hit' hjt').symm))
  have mix (k : Fin 6) : (i ∈ e k ∧ j ∉ e k) ∨ (j ∈ e k ∧ i ∉ e k) := by
    rcases parity_of_three e hnext i hi with ei | oi <;> rcases parity_of_three e hnext j hj with ej | oj
    · exact (same_impossible (t:=0) (t':=2) (by decide) ((ei _).mpr rfl) ((ej _).mpr rfl)
        ((ei _).mpr rfl) ((ej _).mpr rfl)).elim
    · have hn : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
      rw [ei, oj]
      omega
    · have hn : k.val % 2 = 0 ∨ k.val % 2 = 1 := by omega
      rw [oi, ej]
      omega
    · exact (same_impossible (t:=1) (t':=3) (by decide) ((oi _).mpr rfl) ((oj _).mpr rfl)
        ((oi _).mpr rfl) ((oj _).mpr rfl)).elim
  let I : Finset Label := {i,j}
  have hcI : I.card = 2 := by simp [I,hij]
  let F : Finset (Finset Label) := (I ×ˢ (Finset.univ \ I)).image fun z ↦ {z.1,z.2}
  let G : Finset (Finset Label) := Finset.univ.image e
  have hG : G ⊆ F := by
    intro E hE
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hE
    have extend (x y : Label) (hxI : x ∈ I)
        (hx : x ∈ e k) (hy : y ∉ e k) (hI : ∀ z ∈ I, z = x ∨ z = y) : e k ∈ F := by
      have hn : (e k \ {x}).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_sdiff_of_subset (by simp [hx]), hcard]
        simp
      obtain ⟨z,hz⟩ := hn
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hz
      have hnz : z ∉ I := fun hzI ↦ (hI z hzI).elim hz.2 (fun he ↦ hy (he ▸ hz.1))
      exact Finset.mem_image.mpr ⟨(x,z), Finset.mem_product.mpr
        ⟨hxI,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hnz⟩⟩,
        (pair_eq_of_mem_two (hcard _) (Ne.symm hz.2) hx hz.1).symm⟩
    rcases mix k with h | h
    · exact extend i j (by simp [I]) h.1 h.2 (fun z hz ↦ by simpa [I] using hz)
    · exact extend j i (by simp [I]) h.1 h.2 (fun z hz ↦ by simpa [I,or_comm] using hz)
  have hGcard : G.card = 6 := by simp [G, Finset.card_image_of_injective _ hinj]
  have hFcard : F.card ≤ 6 := by
    apply Finset.card_image_le.trans
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ I), hcI]
    decide
  have he := Finset.eq_of_subset_of_card_le hG (hGcard.symm ▸ hFcard)
  refine ⟨I,hcI,fun i hi j hj ↦ ?_⟩
  have hf : {i,j} ∈ F := Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
  rw [← he] at hf
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hf
  exact ⟨k,hk⟩

/-- The six-slot combinatorial alternative: antipodal disjoint pairs or a
complete cut consisting of rim pairs. -/
theorem hexagon_pairs_alternative (e : Fin 6 → Finset Label) (hcard : ∀ j, (e j).card = 2)
    (hnext : ∀ j, Disjoint (e j) (e (j+1))) :
    (∃ j, Disjoint (e j) (e (j+3))) ∨
    ∃ I : Finset Label, I.card = 2 ∧ ∀ i ∈ I, ∀ j ∈ Finset.univ \ I, ∃ k, e k = {i,j} := by
  classical
  by_cases h : Injective e
  · exact Or.inr (distinct_orbit_is_cut e hcard hnext h)
  · exact Or.inl (repeat_has_opposite hcard hnext h)

/-! ## Excluding a quintuple root -/

private theorem complement_of_disjoint_pairs {I E B : Finset Label} (hI : I.card = 4)
    (hE : E.card = 2) (hB : B.card = 2) (he : E ⊆ I) (hb : B ⊆ I) (hd : Disjoint E B) :
    B = I \ E := by
  apply Finset.eq_of_subset_of_card_le
  · exact fun i hi ↦ Finset.mem_sdiff.mpr ⟨hb hi, fun he ↦ Finset.disjoint_left.mp hd he hi⟩
  · rw [Finset.card_sdiff_of_subset he, hI, hE, hB]

private theorem union_eq_of_distinct_pairs {D E B : Finset Label} (hD : D.card = 3)
    (hE : E.card = 2) (hB : B.card = 2) (he : E ⊆ D) (hb : B ⊆ D) (hne : E ≠ B) : E ∪ B = D := by
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset he hb)
  by_contra! hc
  have hc' : (E ∪ B).card ≤ 2 := by omega
  exact hne ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (hE.symm ▸ hc')).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hB.symm ▸ hc')).symm)

private theorem exists_other_in_pair {E : Finset Label} (hE : E.card = 2) {i : Label} (hi : i ∈ E) :
    ∃ j, i ≠ j ∧ E = {i,j} := by
  have hn : (E.erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi, hE]
    decide
  obtain ⟨j,hj⟩ := hn
  rw [Finset.mem_erase] at hj
  exact ⟨j, Ne.symm hj.1, pair_eq_of_mem_two hE (Ne.symm hj.1) hi hj.2⟩

/-- Two distinct intersecting pairs fix the three vertices of a possible
triangle; any edge using another vertex forces a common star center. -/
private theorem pairs_triangle_or_star {I : Finset Label} {C : Set (Finset Label)}
    (hc : ∀ E ∈ C, E.card = 2 ∧ E ⊆ I)
    (hinter : ∀ E ∈ C, ∀ B ∈ C, ¬ Disjoint E B)
    {E B : Finset Label} (hE : E ∈ C) (hB : B ∈ C) (hne : E ≠ B) :
    (∃ D : Finset Label, D.card = 3 ∧ D ⊆ I ∧ ∀ T ∈ C, T ⊆ D) ∨
      (∃ i ∈ I, ∀ T ∈ C, i ∈ T) := by
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp (hinter E hE B hB)
  have haI := (hc E hE).2 ha
  obtain ⟨b,hab,hEb⟩ := exists_other_in_pair (hc E hE).1 ha
  obtain ⟨c,hac,hBc⟩ := exists_other_in_pair (hc B hB).1 hb
  have hbc : b ≠ c := fun he ↦ hne (hEb.trans (he ▸ hBc.symm))
  let D : Finset Label := {a,b,c}
  have hD : D.card = 3 := Finset.card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have hED : E ⊆ D := by rw [hEb]; intro z; simp [D]; tauto
  have hBD : B ⊆ D := by rw [hBc]; intro z; simp [D]; tauto
  have hDI : D ⊆ I := by
    rw [← union_eq_of_distinct_pairs hD (hc E hE).1 (hc B hB).1 hED hBD hne]
    exact Finset.union_subset (hc E hE).2 (hc B hB).2
  by_cases hall : ∀ T ∈ C, T ⊆ D
  · exact Or.inl ⟨D,hD,hDI,hall⟩
  · push Not at hall
    obtain ⟨T,hT,hn⟩ := hall
    have hdiff : ∃ d ∈ T, d ∉ D := by
      rw [Finset.subset_iff] at hn
      push Not at hn
      exact hn
    obtain ⟨d,hd,hdD⟩ := hdiff
    obtain ⟨e,heE,heT⟩ := Finset.not_disjoint_iff.mp (hinter E hE T hT)
    obtain ⟨f,hfB,hfT⟩ := Finset.not_disjoint_iff.mp (hinter B hB T hT)
    have hed : e ≠ d := fun h ↦ hdD (h ▸ hED heE)
    have hfd : f ≠ d := fun h ↦ hdD (h ▸ hBD hfB)
    have hTe := pair_eq_of_mem_two (hc T hT).1 hed heT hd
    have hef : f = e := by
      rcases (show f ∈ ({e,d} : Finset Label) from hTe ▸ hfT) with hf
      exact (show f = e ∨ f = d by simpa using hf).resolve_right hfd
    have hea : e = a := by
      have h₁ : e = a ∨ e = b := by simpa [hEb] using heE
      have h₂ : e = a ∨ e = c := by simpa [hef,hBc] using hfB
      rcases h₁ with h | h
      · exact h
      · exact h₂.resolve_right (fun he ↦ hbc (h.symm.trans he))
    right
    refine ⟨a,haI,fun K hK ↦ ?_⟩
    by_contra hna
    obtain ⟨u,huE,huK⟩ := Finset.not_disjoint_iff.mp (hinter E hE K hK)
    obtain ⟨v,hvB,hvK⟩ := Finset.not_disjoint_iff.mp (hinter B hB K hK)
    have hub : u = b := (show u = a ∨ u = b by simpa [hEb] using huE).resolve_left
      (fun h ↦ hna (h ▸ huK))
    have hvc : v = c := (show v = a ∨ v = c by simpa [hBc] using hvB).resolve_left
      (fun h ↦ hna (h ▸ hvK))
    have hkbc := pair_eq_of_mem_two (hc K hK).1 hbc (hub ▸ huK) (hvc ▸ hvK)
    apply hinter T hT K hK
    rw [hTe, hea, hkbc, Finset.disjoint_left]
    intro z hz hz'
    rcases (show z = a ∨ z = d by simpa using hz) with hz | hz
    · rw [hz] at hz'
      exact (show a = b ∨ a = c by simpa using hz').elim hab hac
    · rw [hz] at hz'
      apply hdD
      simp only [Finset.mem_insert, Finset.mem_singleton, D]
      exact Or.inr (show d = b ∨ d = c by simpa using hz')

/-- An incident type is a closed trace of **generic** sites of that type. -/
private def phase (P : Paint) (p : ℂ) (E : Finset Label) : Set Circle := generic P p ∩ exactTrace P p E

private def incident (P : Paint) (p : ℂ) (a : Circle) : Set (Finset Label) :=
  {E | a ∈ closure (phase P p E)}

private theorem phase_occurs {P : Paint} {p : ℂ} {a : Circle} {E : Finset Label}
    (h : E ∈ incident P p a) : (phase P p E).Nonempty := by
  obtain ⟨b,_,hb⟩ := mem_closure_iff.mp h univ isOpen_univ (mem_univ a)
  exact ⟨b,hb⟩

private theorem phase_locally_incident (P : Paint) (p : ℂ) (a : Circle) :
    ∀ᶠ b in 𝓝 a, ∀ E, b ∈ phase P p E → E ∈ incident P p a := by
  apply Filter.eventually_all.mpr
  intro E
  by_cases he : E ∈ incident P p a
  · exact Filter.Eventually.of_forall fun _ _ ↦ he
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with b hb h
    exact (hb (subset_closure h)).elim

private theorem closed_phase_cover (P : Paint) (p : ℂ) :
    (⋃ E, closure (phase P p E)) = univ := by
  rw [← closure_iUnion_of_finite]
  have h : (⋃ E, phase P p E) = generic P p := by
    ext a
    constructor
    · intro ha
      obtain ⟨E,hE⟩ := mem_iUnion.mp ha
      exact hE.1
    · intro ha
      exact mem_iUnion.mpr ⟨P.labels (site p a),ha,rfl⟩
  rw [h, (dense_generic P p).closure_eq]

private theorem incident_multiple_of_shift (P : Paint) (p : ℂ)
    (hchange : ∀ a ∈ generic P p, P.labels (site p (rotate a)) ≠ P.labels (site p a)) :
    ∃ x E B, E ∈ incident P p x ∧ B ∈ incident P p x ∧ E ≠ B := by
  classical
  obtain ⟨a,ha⟩ := (dense_generic P p).nonempty
  let E := P.labels (site p a)
  let A := closure (phase P p E)
  let B := ⋃ T : {T : Finset Label // T ≠ E}, closure (phase P p T)
  have haA : a ∈ A := subset_closure (show a ∈ phase P p E from ⟨ha,rfl⟩)
  have hrB : rotate a ∈ B := mem_iUnion.mpr
    ⟨⟨P.labels (site p (rotate a)), hchange a ha⟩,
      subset_closure (show rotate a ∈ phase P p (P.labels (site p (rotate a))) from
        ⟨rotate_mem_generic P p ha,rfl⟩)⟩
  have hcov : A ∪ B = univ := by
    ext b
    constructor
    · intro _; exact mem_univ _
    · intro _
      have hb : b ∈ ⋃ T, closure (phase P p T) := by rw [closed_phase_cover]; exact mem_univ _
      obtain ⟨T,ht⟩ := mem_iUnion.mp hb
      by_cases he : T = E
      · apply Or.inl
        change b ∈ closure (phase P p E)
        rwa [he] at ht
      · exact Or.inr (mem_iUnion.mpr ⟨⟨T,he⟩,ht⟩)
  obtain ⟨x,hxA,hxB⟩ := closed_cover_overlap isClosed_closure
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure) ⟨a,haA⟩ ⟨rotate a,hrB⟩ hcov
  obtain ⟨T,ht⟩ := mem_iUnion.mp hxB
  exact ⟨x,E,T,hxA,ht,Ne.symm T.property⟩

private theorem incident_map {P : Paint} {p : ℂ} {f : Circle → Circle} (hf : Continuous f)
    {x : Circle} {E B : Finset Label} (he : E ∈ incident P p x)
    (hmap : MapsTo f (phase P p E) (phase P p B)) : B ∈ incident P p (f x) :=
  closure_mono (mapsTo_iff_image_subset.mp hmap)
    (image_closure_subset_closure_image hf ⟨x, he, rfl⟩)

/-- The incident-phase crossing contradiction once one support misses the
whole root rim. This uses two freely varying sources before closing the
curve, not a limiting exclusion at a source with no arc. -/
theorem no_quintuple_of_rim_avoids (P : Paint) {p : ℂ} (hp : P.labels p = Finset.univ)
    {s : Label} (havoid : ∀ x : Circle, site p x ∉ P.F s) : False := by
  classical
  let I : Finset Label := Finset.univ.erase s
  have hI : I.card = 4 := by simp [I, Finset.card_erase_of_mem (Finset.mem_univ s)]
  have hprops {a : Circle} (ha : a ∈ generic P p) :
      (P.labels (site p a)).card = 2 ∧ P.labels (site p a) ⊆ I := by
    refine ⟨le_antisymm (generic_card_le_two P p ha) (card_ge_two_of_root_subset P (by rw [hp]; exact Finset.subset_univ _)), ?_⟩
    intro i hi
    simpa [I] using (show i ≠ s from fun h ↦ havoid a ((P.mem_labels _ _).mp (h ▸ hi)))
  have step {a : Circle} (ha : a ∈ generic P p) :
      P.labels (site p (rotate a)) = I \ P.labels (site p a) :=
    complement_of_disjoint_pairs hI (hprops ha).1 (hprops (rotate_mem_generic P p ha)).1
      (hprops ha).2 (hprops (rotate_mem_generic P p ha)).2 (adjacent_generic_disjoint P p ha)
  have shift_change (a : Circle) (ha : a ∈ generic P p) :
      P.labels (site p (rotate a)) ≠ P.labels (site p a) := by
    intro h
    have hd := adjacent_generic_disjoint P p ha
    rw [h] at hd
    have he : P.labels (site p a) = ∅ := disjoint_self.mp hd
    simpa [he] using (hprops ha).1
  have back {a : Circle} (ha : a ∈ generic P p) :
      P.labels (site p (prev a)) = I \ P.labels (site p a) := by
    have he := step (prev_mem_generic P p ha)
    rw [rotate_prev] at he
    rw [he, Finset.sdiff_sdiff_eq_self (hprops (prev_mem_generic P p ha)).2]
  have iProps {a : Circle} {E : Finset Label} (he : E ∈ incident P p a) : E.card = 2 ∧ E ⊆ I := by
    obtain ⟨b,hg,hb⟩ := phase_occurs he
    exact hb ▸ hprops hg
  have fwd {a : Circle} {E : Finset Label} (he : E ∈ incident P p a) :
      I \ E ∈ incident P p (rotate a) := by
    refine incident_map rotate.continuous he ?_
    intro b hb
    exact ⟨rotate_mem_generic P p hb.1, (step hb.1).trans (congrArg (fun T ↦ I \ T) hb.2)⟩
  have bwd {a : Circle} {E : Finset Label} (he : E ∈ incident P p a) :
      I \ E ∈ incident P p (prev a) := by
    refine incident_map rotate.symm.continuous he ?_
    intro b hb
    exact ⟨prev_mem_generic P p hb.1, (back hb.1).trans (congrArg (fun T ↦ I \ T) hb.2)⟩
  have same {x : Circle} {E : Finset Label} :
      E ∈ incident P p x ↔ E ∈ incident P p (rotate (rotate x)) := by
    constructor
    · intro he
      simpa only [Finset.sdiff_sdiff_eq_self (iProps he).2] using fwd (fwd he)
    · intro he
      simpa only [Finset.sdiff_sdiff_eq_self (iProps he).2, prev_rotate] using bwd (bwd he)
  have intersect (x : Circle) (E : Finset Label) (he : E ∈ incident P p x)
      (B : Finset Label) (hb : B ∈ incident P p x) : ¬ Disjoint E B := by
    intro hd
    have hEB : E ∪ B = I := by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (iProps he).2 (iProps hb).2)
      rw [hI, Finset.card_union_of_disjoint hd, (iProps he).1, (iProps hb).1]
    obtain ⟨U,W,hU,hW,hx,hxx,ht⟩ := crossing_windows p (rotate x) (P.isClosed_F s).isOpen_compl
      (havoid (rotate x))
    have hx' : x ∈ U := by simpa only [prev_rotate] using hx
    obtain ⟨a,haU,haG,haE⟩ := mem_closure_iff.mp he U hU hx'
    obtain ⟨b,hbW,hbG,hbB⟩ := mem_closure_iff.mp (same.mp hb) W hW hxx
    obtain ⟨hn, hn₁, hn₂⟩ := ht a haU b hbW
    have hxI : Disjoint I (P.labels (contact p a b)) := by
      rw [← hEB]
      exact contact_disjoint P (fun i hi ↦ arc_of_generic P p haG (haE.symm ▸ hi))
        (fun i hi ↦ arc_of_generic P p hbG (hbB.symm ▸ hi)) hn₁ hn₂
    obtain ⟨i,hi⟩ := P.labels_nonempty (contact p a b)
    by_cases his : i = s
    · exact hn ((P.mem_labels _ _).mp (his ▸ hi))
    · exact Finset.disjoint_left.mp hxI (by simp [I,his]) hi
  obtain ⟨x,E,B,he,hb,hne⟩ := incident_multiple_of_shift P p shift_change
  have htri : ∃ y D E B, D.card = 3 ∧ D ⊆ I ∧ E ∈ incident P p y ∧ B ∈ incident P p y ∧
      E ≠ B ∧ ∀ T ∈ incident P p y, T ⊆ D := by
    rcases pairs_triangle_or_star (fun T hT ↦ iProps hT) (intersect x) he hb hne with h | h
    · obtain ⟨D,hD,hDI,hsub⟩ := h
      exact ⟨x,D,E,B,hD,hDI,he,hb,hne,hsub⟩
    · obtain ⟨i,hi,his⟩ := h
      have hneq : I \ E ≠ I \ B := by
        intro hh
        have heq := congrArg (fun T ↦ I \ T) hh
        rw [Finset.sdiff_sdiff_eq_self (iProps he).2, Finset.sdiff_sdiff_eq_self (iProps hb).2] at heq
        exact hne heq
      refine ⟨rotate x,I.erase i,I \ E,I \ B,by rw [Finset.card_erase_of_mem hi,hI],
        Finset.erase_subset _ _,fwd he,fwd hb,hneq,fun T hT j hj ↦ ?_⟩
      apply Finset.mem_erase.mpr
      refine ⟨?_, (iProps hT).2 hj⟩
      intro heq
      exact (Finset.mem_sdiff.mp (his _ (by simpa only [prev_rotate] using bwd hT))).2 (heq ▸ hj)
  obtain ⟨y,D,E,B,hD,hDI,he,hb,hne,hsub⟩ := htri
  have hrCard : (I \ D).card = 1 := by rw [Finset.card_sdiff_of_subset hDI,hI,hD]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hrCard
  have hnear := phase_locally_incident P p (rotate (rotate y))
  obtain ⟨U,W,hU,hW,hy,hyy,ht⟩ := crossing_windows p (rotate y) (P.isClosed_F s).isOpen_compl
    (havoid (rotate y))
  let W' := W ∩ interior {b : Circle | ∀ T, b ∈ phase P p T → T ∈ incident P p (rotate (rotate y))}
  have hW' : IsOpen W' := hW.inter isOpen_interior
  have hy' : rotate (rotate y) ∈ W' := ⟨hyy, mem_interior_iff_mem_nhds.mpr hnear⟩
  have hroot := crossing_of_dense_forcing P (p := p) (t := rotate y) (i := r) (dense_generic P p) hU hW'
    hy hy' (fun b hb' ↦ ?_)
  · exact hroot ((P.mem_labels _ _).mp (by rw [hp]; exact Finset.mem_univ _))
  · let T := P.labels (site p b)
    have hph : b ∈ phase P p T := ⟨hb'.2,rfl⟩
    have hTi : T ∈ incident P p y := same.mpr ((interior_subset hb'.1.2) T hph)
    obtain ⟨Q,hQi,hQT⟩ : ∃ Q ∈ incident P p y, Q ≠ T := by
      by_cases h : E = T
      · exact ⟨B,hb,fun h' ↦ hne (h.trans h'.symm)⟩
      · exact ⟨E,he,h⟩
    refine ⟨phase P p Q, by simpa only [prev_rotate, incident, mem_ofPred_eq] using hQi, fun a ha ↦ ?_⟩
    obtain ⟨hmiss,hta,htb⟩ := ht a ha.1 b hb'.1.1
    have hDT : Q ∪ T = D := union_eq_of_distinct_pairs hD (iProps hQi).1 (iProps hTi).1
      (hsub Q hQi) (hsub T hTi) hQT
    have hnot := Finset.disjoint_left.mp (contact_disjoint P
      (fun i hi ↦ arc_of_generic P p ha.2.1 (ha.2.2.symm ▸ hi))
      (fun i hi ↦ arc_of_generic P p hph.1 (hph.2.symm ▸ hi)) hta htb)
    apply P.actual_subset_F r
    apply actual_of_only P
    intro i hi
    have hsi : i ≠ s := fun he ↦ hmiss ((P.mem_labels _ _).mp (he ▸ hi))
    have hiI : i ∈ I := by simp [I,hsi]
    have hiD : i ∉ D := fun h ↦ hnot (hDT.symm ▸ h) hi
    have hmem := Finset.mem_sdiff.mpr ⟨hiI,hiD⟩
    rwa [hr, Finset.mem_singleton] at hmem

private theorem orbit_step (a : Circle) (j : Fin 6) :
    (rotate^[(j+1 : Fin 6).val]) a = rotate ((rotate^[j.val]) a) := by
  rw [Fin.val_add, ← iterate_succ_apply' (⇑rotate) j.val a]
  change (rotate^[(j.val+1)%6]) a = (rotate^[j.val+1]) a
  by_cases hj : j.val+1 < 6
  · rw [Nat.mod_eq_of_lt hj]
  · rw [show j.val+1 = 6 by omega, iterate_rotate_six]
    rfl

private theorem orbit_opposite (a : Circle) (j : Fin 6) :
    (rotate^[(j+3 : Fin 6).val]) a = -((rotate^[j.val]) a) := by
  rw [show j+(3:Fin 6) = j+1+1+1 by rw [add_assoc, add_assoc]; rfl,
    orbit_step, orbit_step, orbit_step]
  exact iterate_rotate_three ((rotate^[j.val]) a)

/-- No quintuple point, conditional only on the ordinary surviving-graph
connectivity input at that root. -/
theorem no_quintuple (P : Paint) {p : ℂ} (hconn : SurvivingConnected P p) :
    P.labels p ≠ Finset.univ := by
  intro hp
  obtain ⟨a,ha⟩ := (dense_generic P p).nonempty
  let orb (j : Fin 6) := (rotate^[j.val]) a
  let e (j : Fin 6) := P.labels (site p (orb j))
  have hg (n : ℕ) : (rotate^[n]) a ∈ generic P p := by
    induction n with
    | zero => exact ha
    | succ n ih => rw [iterate_succ_apply']; exact rotate_mem_generic P p ih
  have hc (j : Fin 6) : (e j).card = 2 :=
    le_antisymm (generic_card_le_two P p (hg j.val))
      (card_ge_two_of_root_subset P (by rw [hp]; exact Finset.subset_univ _))
  have hm (j : Fin 6) : e j ∈ rootMenu P p :=
    ⟨hc j, by rw [hp]; exact Finset.subset_univ _, orb j,rfl⟩
  have hd (j : Fin 6) : Disjoint (e j) (e (j+1)) := by
    unfold e orb
    rw [orbit_step]
    exact adjacent_generic_disjoint P p (hg j.val)
  rcases hexagon_pairs_alternative e hc hd with h | h
  · obtain ⟨j,hj⟩ := h
    have horb : orb (j+3) = -orb j := orbit_opposite a j
    have hUnion : (e j ∪ e (j+3)).card = 4 := by rw [Finset.card_union_of_disjoint hj, hc, hc]
    have hsd : (Finset.univ \ (e j ∪ e (j+3))).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hUnion]
      decide
    obtain ⟨s,hs⟩ := Finset.card_eq_one.mp hsd
    have hcover (i : Label) (hi : i ≠ s) : i ∈ e j ∨ i ∈ e (j+3) := by
      by_contra hn
      have hmem : i ∈ Finset.univ \ (e j ∪ e (j+3)) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun he ↦ hn (Finset.mem_union.mp he)⟩
      exact hi (Finset.mem_singleton.mp (hs ▸ hmem))
    have hE : ∀ᶠ b in 𝓝 (orb j), ∀ i ∈ e j, site p b ∈ P.F i := by
      filter_upwards [persistent_of_generic P p (hg j.val)] with b hb i hi
      exact (P.mem_labels _ _).mp (hb.symm ▸ hi)
    have hB : ∀ᶠ b in 𝓝 (-orb j), ∀ i ∈ e (j+3), site p b ∈ P.F i := by
      rw [← horb]
      filter_upwards [persistent_of_generic P p (hg (j+3 : Fin 6).val)] with b hb i hi
      exact (P.mem_labels _ _).mp (hb.symm ▸ hi)
    exact no_quintuple_of_rim_avoids P hp (rim_avoids_of_antipodal_arcs P _ _ s hcover hE hB)
  · obtain ⟨I,hI,hcut⟩ := h
    have hnon : I.Nonempty := Finset.card_pos.mp (by rw [hI]; decide)
    have hout : (P.labels p \ I).Nonempty := by
      apply Finset.card_pos.mp
      rw [hp, Finset.card_sdiff_of_subset (Finset.subset_univ _), hI]
      decide
    obtain ⟨i,hi,j,hj,hij⟩ := hconn I hnon (by rw [hp]; exact Finset.subset_univ _) hout
    obtain ⟨k,hk⟩ := hcut i hi j (hp ▸ hj)
    exact hij (hk ▸ hm k)

/-! ## Singleton and overlapping fourfold menus -/

private theorem closure_map_phase {A B : Set Circle} {f : Circle → Circle} {a : Circle}
    (hf : Continuous f) (hmap : MapsTo f A B) (ha : a ∈ closure A) : f a ∈ closure B :=
  closure_mono (mapsTo_iff_image_subset.mp hmap) (image_closure_subset_closure_image hf ⟨a, ha, rfl⟩)

/-- A fourfold root cannot have a singleton root menu. Only the absence of
quintuples on its rim is used, since the mixed contact may approach a
fourfold target on that rim. -/
theorem no_singleton_rootMenu_of_no_quintuple (P : Paint) {p : ℂ}
    (hp : (P.labels p).card = 4) (hNQ : ∀ a : Circle, P.labels (site p a) ≠ Finset.univ)
    {E : Finset Label} (hmenu : rootMenu P p = {E}) : False := by
  classical
  obtain ⟨s,hs⟩ := labels_eq_erase_of_card_four P hp
  have hE : E ∈ rootMenu P p := by rw [hmenu]; simp
  have hsE : s ∉ E := by
    intro he
    have hi := hE.2.1 he
    simp [hs] at hi
  let A := phase P p E
  let B := generic P p ∩ supportTrace P p s
  have dichotomy {a : Circle} (ha : a ∈ generic P p) : a ∈ A ∨ a ∈ B := by
    by_cases h : s ∈ P.labels (site p a)
    · exact Or.inr ⟨ha,(P.mem_labels _ _).mp h⟩
    · have he := rootPair_of_generic_no_spare P hs ha h
      rw [hmenu] at he
      exact Or.inl ⟨ha, mem_singleton_iff.mp he⟩
  have noAA {a : Circle} (ha : a ∈ A) (hb : rotate a ∈ A) : False := by
    have h := adjacent_generic_disjoint P p ha.1
    rw [show P.labels (site p a) = E from ha.2, show P.labels (site p (rotate a)) = E from hb.2] at h
    have he : E = ∅ := disjoint_self.mp h
    simpa [he] using hE.1
  have noBB {a : Circle} (ha : a ∈ B) (hb : rotate a ∈ B) : False :=
    Finset.disjoint_left.mp (adjacent_generic_disjoint P p ha.1)
      ((P.mem_labels _ _).mpr ha.2) ((P.mem_labels _ _).mpr hb.2)
  have fAB : MapsTo rotate A B := fun a ha ↦
    (dichotomy (rotate_mem_generic P p ha.1)).resolve_left (noAA ha)
  have fBA : MapsTo rotate B A := fun a ha ↦
    (dichotomy (rotate_mem_generic P p ha.1)).resolve_right (noBB ha)
  have bAB : MapsTo prev A B := by
    intro a ha
    apply (dichotomy (prev_mem_generic P p ha.1)).resolve_left
    intro h
    exact noAA h (by simpa only [rotate_prev] using ha)
  have bBA : MapsTo prev B A := by
    intro a ha
    apply (dichotomy (prev_mem_generic P p ha.1)).resolve_right
    intro h
    exact noBB h (by simpa only [rotate_prev] using ha)
  have hn : A.Nonempty ∧ B.Nonempty := by
    obtain ⟨a,ha⟩ := (dense_generic P p).nonempty
    rcases dichotomy ha with h | h
    · exact ⟨⟨a,h⟩,⟨rotate a,fAB h⟩⟩
    · exact ⟨⟨rotate a,fBA h⟩,⟨a,h⟩⟩
  have hcover : closure A ∪ closure B = univ := by
    rw [← closure_union]
    apply Dense.closure_eq
    exact (dense_generic P p).mono (fun _ h ↦ dichotomy h)
  obtain ⟨t,htA,htB⟩ := closed_cover_overlap isClosed_closure isClosed_closure
    (hn.1.mono subset_closure) (hn.2.mono subset_closure) hcover
  have prevA := closure_map_phase rotate.symm.continuous bBA htB
  have prevB := closure_map_phase rotate.symm.continuous bAB htA
  have nextA := closure_map_phase rotate.continuous fBA htB
  have nextB := closure_map_phase rotate.continuous fAB htA
  let J : Finset Label := insert s E
  have hJ : J.card = 3 := by unfold J; rw [Finset.card_insert_of_notMem hsE, hE.1]
  have hJsub : J ⊆ P.labels (site p t) := by
    intro i hi
    apply (P.mem_labels _ _).mpr
    rcases Finset.mem_insert.mp hi with he | he
    · subst i
      exact (isClosed_supportTrace P p s).closure_subset_iff.mpr inter_subset_right htB
    · refine (isClosed_supportTrace P p i).closure_subset_iff.mpr ?_ htA
      intro a ha
      exact (P.mem_labels _ _).mp (ha.2.symm ▸ he)
  have missAB {a b : Circle} (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) (hop : a ≠ -b) :
      Disjoint J (P.labels (contact p a b)) := by
    rw [show J = E ∪ {s} by simp [J]]
    exact contact_disjoint P (fun i hi ↦ arc_of_generic P p ha.1 (ha.2.symm ▸ hi))
      (fun i hi ↦ by
        have h : i = s := Finset.mem_singleton.mp hi
        subst i
        exact arc_of_generic P p hb.1 ((P.mem_labels _ _).mpr hb.2)) hne hop
  have missBA {a b : Circle} (ha : a ∈ B) (hb : b ∈ A) (hne : a ≠ b) (hop : a ≠ -b) :
      Disjoint J (P.labels (contact p a b)) := by
    rw [contact_comm]
    exact missAB hb ha hne.symm (fun h ↦ hop (by rw [h,neg_neg]))
  obtain ⟨V,hV,htV,hceil⟩ := ceiling_window P (site p t)
  obtain ⟨U,W,hU,hW,hprev,hnext,hrect⟩ := crossing_windows p t hV htV
  obtain ⟨r,hr,hrJ⟩ : ∃ r ∈ P.labels (site p t), r ∉ J := by
    obtain ⟨a,ha,haA⟩ := mem_closure_iff.mp prevA U hU hprev
    obtain ⟨b,hb,hbB⟩ := mem_closure_iff.mp nextB W hW hnext
    obtain ⟨hT,hne,hop⟩ := hrect a ha b hb
    obtain ⟨r,hr⟩ := P.labels_nonempty (contact p a b)
    exact ⟨r,hceil _ hT hr,fun hj ↦ Finset.disjoint_left.mp (missAB haA hbB hne hop) hj hr⟩
  have htcard : (P.labels (site p t)).card ≤ 4 := by
    have h' := Finset.card_le_card (Finset.subset_univ (P.labels (site p t)))
    change (P.labels (site p t)).card ≤ 5 at h'
    by_contra! hn
    exact hNQ t (Finset.eq_univ_of_card _ (by change _ = 5; omega))
  have htlabels : insert r J = P.labels (site p t) := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hr,hJsub⟩)
    rw [Finset.card_insert_of_notMem hrJ,hJ]
    exact htcard
  have rforce {a b : Circle} (ha : a ∈ U) (hb : b ∈ W)
      (hmiss : Disjoint J (P.labels (contact p a b))) : contact p a b ∈ P.F r := by
    apply P.actual_subset_F r
    apply actual_of_only P
    intro i hi
    have h := hceil _ (hrect a ha b hb).1 hi
    rw [← htlabels, Finset.mem_insert] at h
    exact h.resolve_right (fun hj ↦ Finset.disjoint_left.mp hmiss hj hi)
  have hroot := crossing_of_dense_forcing P (p := p) (t := t) (i := r) (dense_generic P p) hU hW
    hprev hnext (fun b hb ↦ ?_)
  · apply hroot
    apply (P.mem_labels _ _).mp
    have hrs : r ≠ s := fun h ↦ hrJ (h ▸ Finset.mem_insert_self s E)
    simp [hs,hrs]
  · rcases dichotomy hb.2 with hbA | hbB
    · refine ⟨B,prevB,fun a ha ↦ rforce ha.1 hb.1 ?_⟩
      obtain ⟨_,hn,ho⟩ := hrect a ha.1 b hb.1
      exact missBA ha.2 hbA hn ho
    · refine ⟨A,prevA,fun a ha ↦ rforce ha.1 hb.1 ?_⟩
      obtain ⟨_,hn,ho⟩ := hrect a ha.1 b hb.1
      exact missAB ha.2 hbB hn ho

/-- Local connectivity on the target rim supplies the no-quintuple input
for the singleton-menu exclusion. -/
theorem no_singleton_rootMenu (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    (hconn : ∀ a : Circle, SurvivingConnected P (site p a)) {E : Finset Label}
    (hmenu : rootMenu P p = {E}) : False :=
  no_singleton_rootMenu_of_no_quintuple P hp (fun a ↦ no_quintuple P (hconn a)) hmenu

/-- If the topology bounds a fourfold menu by two pairs, the pairs overlap,
and the entire rim is covered by the spare and their common label. -/
theorem overlapping_menu_rim_cover (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    (hNQ : ∀ a : Circle, P.labels (site p a) ≠ Finset.univ) {E B : Finset Label}
    (hmenu : rootMenu P p ⊆ {E,B}) :
    ∃ s i : Label, P.labels p = Finset.univ.erase s ∧ i ∈ E ∧ i ∈ B ∧
      rootMenu P p = {E,B} ∧ ∀ a : Circle, site p a ∈ P.F s ∪ P.F i := by
  have hnon := rootMenu_nonempty_of_four P hp
  have both : ∀ {A C : Finset Label}, rootMenu P p ⊆ {A,C} → A ∈ rootMenu P p := by
    intro A C hAC
    by_contra h
    have hsub : rootMenu P p ⊆ {C} := fun D hD ↦
      mem_singleton_iff.mpr ((show D = A ∨ D = C by simpa using hAC hD).resolve_left
        (fun he ↦ h (he ▸ hD)))
    have he : rootMenu P p = {C} := by
      apply Set.Subset.antisymm hsub
      obtain ⟨D,hD⟩ := hnon
      have hd : D = C := mem_singleton_iff.mp (hsub hD)
      exact singleton_subset_iff.mpr (hd ▸ hD)
    exact no_singleton_rootMenu_of_no_quintuple P hp hNQ he
  have hE := both hmenu
  have hB := both (show rootMenu P p ⊆ {B,E} by simpa [Set.pair_comm] using hmenu)
  have hm : rootMenu P p = {E,B} := Set.Subset.antisymm hmenu (by
    intro A hA
    rcases (show A = E ∨ A = B by simpa using hA) with h | h
    · exact h.symm ▸ hE
    · exact h.symm ▸ hB)
  have hn : ¬ Disjoint E B := fun h ↦ no_disjoint_rootMenu P hp h hm
  obtain ⟨i,hiE,hiB⟩ := Finset.not_disjoint_iff.mp hn
  obtain ⟨s,hs⟩ := labels_eq_erase_of_card_four P hp
  refine ⟨s,i,hs,hiE,hiB,hm,rim_cover_of_common_menu_label P hs ?_⟩
  intro A hA
  rw [hm] at hA
  rcases (show A = E ∨ A = B by simpa using hA) with h | h
  · exact h.symm ▸ hiE
  · exact h.symm ▸ hiB

/-! ## Antipodal and collar restrictions -/

/-- A whole rim has no open neighborhood with a two-label ceiling. -/
theorem no_binary_window_about_rim (P : Paint) (p : ℂ) {U : Set ℂ} (hU : IsOpen U)
    {i j : Label} (hij : i ≠ j) (hceil : ∀ z ∈ U, P.labels z ⊆ {i,j})
    (hR : ∀ a : Circle, site p a ∈ U) : False := by
  have hs (a : Circle) : ∃ k, P.labels (site p a) = {k} :=
    singleton_of_active_binary P hU hij hceil (hR a) (hR (rotate a)) (dist_adjacent p a)
  have hside : (univ : Set Circle) ⊆ supportTrace P p i ∨ (univ : Set Circle) ⊆ supportTrace P p j := by
    have h := isPreconnected_iff_subset_of_disjoint_closed.mp (isPreconnected_univ (α := Circle))
      (supportTrace P p i) (supportTrace P p j) (isClosed_supportTrace P p i) (isClosed_supportTrace P p j)
    apply h
    · intro a _
      obtain ⟨k,hk⟩ := hs a
      have hk' : k ∈ P.labels (site p a) := by simp [hk]
      have he : k = i ∨ k = j := by simpa only [Finset.mem_insert,Finset.mem_singleton] using hceil _ (hR a) hk'
      rcases he with rfl | rfl
      · exact Or.inl ((P.mem_labels _ _).mp hk')
      · exact Or.inr ((P.mem_labels _ _).mp hk')
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro a h
      obtain ⟨k,hk⟩ := hs a
      have hi : i ∈ P.labels (site p a) := (P.mem_labels _ _).mpr h.2.1
      have hj : j ∈ P.labels (site p a) := (P.mem_labels _ _).mpr h.2.2
      rw [hk,Finset.mem_singleton] at hi hj
      exact hij (hi.trans hj.symm)
  rcases hside with h | h
  · obtain ⟨a,ha⟩ := support_gap P p i
    exact ha (h (mem_univ a))
  · obtain ⟨a,ha⟩ := support_gap P p j
    exact ha (h (mem_univ a))

/-- Two collar exclusions at a root are incompatible with a third
supported color there. The third guard comes from an actual open point;
no uniform size assumption on its neighborhood is needed. -/
theorem no_two_collar_exclusions_with_third (P : Paint) {p : ℂ} {i j k : Label}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : p ∈ P.F k)
    (hi : ∀ a : Circle, site p a ∉ P.F i) (hj : ∀ a : Circle, site p a ∉ P.F j) : False := by
  obtain ⟨ε,hε,hiε⟩ := collar_of_rim_avoids P hi
  obtain ⟨δ,hδ,hjδ⟩ := collar_of_rim_avoids P hj
  obtain ⟨x,hx,hxk⟩ := mem_closure_iff.mp hk (ball p (min ε δ)) isOpen_ball
    (mem_ball_self (lt_min hε hδ))
  have hxi (a : Circle) : site x a ∉ P.F i := hiε (Metric.mem_thickening_iff.mpr
    ⟨site p a,dist_site_root p a,by simp only [site,dist_add_right]; exact hx.trans_le (min_le_left _ _)⟩)
  have hxj (a : Circle) : site x a ∉ P.F j := hjδ (Metric.mem_thickening_iff.mpr
    ⟨site p a,dist_site_root p a,by simp only [site,dist_add_right]; exact hx.trans_le (min_le_right _ _)⟩)
  have hxk' (a : Circle) : site x a ∉ P.F k := fun h ↦ P.no_contact hxk h (by rw [dist_comm,dist_site_root])
  let U := (P.F i)ᶜ ∩ (P.F j)ᶜ ∩ (P.F k)ᶜ
  have hU : IsOpen U := ((P.isClosed_F i).isOpen_compl.inter (P.isClosed_F j).isOpen_compl).inter
    (P.isClosed_F k).isOpen_compl
  let S : Finset Label := {i,j,k}
  have hS : S.card = 3 := Finset.card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩
  have hC : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hS]
    decide
  obtain ⟨l,m,hlm,hEq⟩ := Finset.card_eq_two.mp hC
  apply no_binary_window_about_rim P x hU hlm _ (fun a ↦ ⟨⟨hxi a,hxj a⟩,hxk' a⟩)
  intro z hz s hs
  rw [← hEq]
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm ↦ ?_⟩
  rcases (show s = i ∨ s = j ∨ s = k by simpa [S] using hm) with h | h | h
  · exact hz.1.1 ((P.mem_labels _ _).mp (h ▸ hs))
  · exact hz.1.2 ((P.mem_labels _ _).mp (h ▸ hs))
  · exact hz.2 ((P.mem_labels _ _).mp (h ▸ hs))

/-- The antipodal restriction at a fourfold root needs only the two
specified exact pair arcs, not an assumption on the rest of the menu. -/
theorem no_disjoint_antipodal_root_pairs (P : Paint) {p : ℂ} (hp : (P.labels p).card = 4)
    {E B : Finset Label} (hE : E ∈ rootMenu P p) (hB : B ∈ rootMenu P p) {a : Circle}
    (ha : a ∈ exactTrace P p E) (hb : -a ∈ exactTrace P p B) : ¬ Disjoint E B := by
  intro hdisj
  obtain ⟨s,hs⟩ := labels_eq_erase_of_card_four P hp
  have hUnion : E ∪ B = P.labels p := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hE.2.1 hB.2.1)
    rw [hp,Finset.card_union_of_disjoint hdisj,hE.1,hB.1]
  have hcover (i : Label) (hi : i ≠ s) : i ∈ E ∨ i ∈ B := by
    apply Finset.mem_union.mp
    simp [hUnion,hs,hi]
  have hEl : ∀ᶠ b in 𝓝 a, ∀ i ∈ E, site p b ∈ P.F i :=
    (Filter.eventually_all_finset (I := E)).mpr fun _ hi ↦ arc_of_exactTrace P hE ha hi
  have hBl : ∀ᶠ b in 𝓝 (-a), ∀ i ∈ B, site p b ∈ P.F i :=
    (Filter.eventually_all_finset (I := B)).mpr fun _ hi ↦ arc_of_exactTrace P hB hb hi
  have hF := (support_and_rim_of_antipodal_arcs P _ _ _ hcover hEl hBl).1
  have h := (P.mem_labels _ _).mpr hF
  simp [hs] at h

/-! ## Separation of fixed binary rims -/

open Complex

private abbrev h : ℝ := Real.pi / 3
private def n (t : ℝ) : ℂ := (Circle.exp t : ℂ)
private def base (d t : ℝ) : ℂ := 1 - (d : ℂ) * n (-t)

/-- Exact forward crossing between the unit rims with centers `0,d`, in a
real lift without a branch cut near `d=0`. -/
private def forward (d t : ℝ) : ℝ :=
  t + Real.arcsin ((base d t).im / ‖base d t‖) + Real.arccos (‖base d t‖ / 2)

private theorem n_re (t : ℝ) : (n t).re = Real.cos t := Complex.exp_ofReal_mul_I_re _
private theorem n_im (t : ℝ) : (n t).im = Real.sin t := Complex.exp_ofReal_mul_I_im _
private theorem n_norm (t : ℝ) : ‖n t‖ = 1 := Circle.norm_coe _
private theorem n_sq (t : ℝ) : normSq (n t) = 1 := Circle.normSq_coe _
private theorem n_add (t u : ℝ) : n (t+u) = n t * n u := by simp only [n, Circle.exp_add, Circle.coe_mul]
private theorem n_neg (t : ℝ) : n (-t) = conj (n t) := by rw [n, Circle.exp_neg, Circle.coe_inv_eq_conj]; rfl
private theorem n_zero : n 0 = 1 := by simp [n]
private theorem n_mul_neg (t : ℝ) : n t * n (-t) = 1 := by rw [← n_add, add_neg_cancel, n_zero]

@[fun_prop] private theorem continuous_n : Continuous n := continuous_circleCoe.comp Circle.exp.continuous

private theorem differentiable_n : Differentiable ℝ n := by
  have hn : n = fun t ↦ ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * I := by
    funext t
    apply Complex.ext
    · simp only [n_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    · simp only [n_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_one, zero_mul, add_zero, zero_add]
  rw [hn]
  exact (Complex.ofRealCLM.differentiable.comp Real.differentiable_cos).add
    ((Complex.ofRealCLM.differentiable.comp Real.differentiable_sin).mul_const I)

private theorem base_bound {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    0 < (base d t).re ∧ 0 < ‖base d t‖ ∧ ‖base d t‖ < 2 := by
  have hp : ‖(d:ℂ) * n (-t)‖ = |d| := by rw [norm_mul, n_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < (base d t).re := by
    have hr := Complex.re_le_norm ((d:ℂ)*n (-t))
    rw [hp] at hr
    unfold base
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hr : (base d t).re ≤ ‖base d t‖ := Complex.re_le_norm _
  have hs := norm_sub_le (1:ℂ) ((d:ℂ)*n (-t))
  rw [norm_one,hp] at hs
  exact ⟨hpos,hpos.trans_le hr,by unfold base; linarith⟩

private theorem forward_zero (t : ℝ) : forward 0 t = t + h := by
  have ha : Real.arccos (1 / 2) = h := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos] <;> linarith [Real.pi_pos]
  simp only [forward, base, Complex.ofReal_zero, zero_mul, sub_zero, Complex.one_im, norm_one,
    zero_div, Real.arcsin_zero, add_zero, ha]

private theorem forward_exact {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    dist ((d : ℂ) + n (forward d t)) (n t) = 1 := by
  let b := base d t
  let r := ‖b‖
  let u := Real.arccos (r/2)
  have hB := base_bound hd t
  have hr : 0 < r := hB.2.1
  have hcos : Real.cos u = r / 2 := Real.cos_arccos (by dsimp [r]; linarith [hB.2.1]) (by dsimp [r]; linarith [hB.2.2])
  have ha : (r:ℂ) * n b.arg = b := Complex.norm_mul_exp_arg_mul_I b
  have hq : n t * b = n t - (d:ℂ) := by
    unfold b base
    rw [mul_sub,mul_one,mul_left_comm (n t),n_mul_neg,mul_one]
  have he : n (forward d t) = n t * n b.arg * n u := by
    unfold forward
    rw [← Complex.arg_of_re_nonneg hB.1.le,n_add,n_add]
  have hdif : (d:ℂ) + n (forward d t) - n t = (n t * n b.arg) * (n u - (r:ℂ)) := by
    rw [he, mul_sub, show n t * n b.arg * (r:ℂ) = n t * b by rw [show n t * n b.arg * (r:ℂ) = n t * ((r:ℂ) * n b.arg) by ring,ha], hq]
    abel
  have hn : normSq (n u - (r:ℂ)) = 1 := by
    rw [Complex.normSq_sub, n_sq, Complex.normSq_ofReal]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, n_re, hcos]
    ring
  rw [dist_eq_norm,hdif,norm_mul,norm_mul,n_norm,n_norm,one_mul,one_mul]
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (n u - (r:ℂ))]

private theorem continuousAt_forward {z : ℝ × ℝ} (hd : |z.1| < 1/2) :
    ContinuousAt (fun z : ℝ × ℝ ↦ forward z.1 z.2) z := by
  have hb : Continuous (fun z : ℝ × ℝ ↦ base z.1 z.2) := by unfold base; fun_prop
  have hr := (base_bound hd z.2).2.1.ne'
  exact (continuous_snd.continuousAt.add (Real.continuous_arcsin.continuousAt.comp
    ((Complex.continuous_im.continuousAt.comp hb.continuousAt).div hb.continuousAt.norm hr))).add
    (Real.continuous_arccos.continuousAt.comp (hb.continuousAt.norm.div_const 2))

private theorem diff_forward {d : ℝ} (hd : |d| < 1/2) (t : ℝ) :
    DifferentiableAt ℝ (forward d) t := by
  have hB := base_bound hd t
  have hBne : base d t ≠ 0 := norm_pos_iff.mp hB.2.1
  have h : DifferentiableAt ℝ (base d) t :=
    (differentiableAt_const (c := (1:ℂ))).sub
      (((differentiable_n (-t)).comp t differentiableAt_id.neg).const_mul (d:ℂ))
  have hn := DifferentiableAt.norm ℂ h hBne
  have him := (Complex.imCLM.differentiable _).comp t h
  have himlt : |(base d t).im| < ‖base d t‖ := by
    have hs : (base d t).re ^ 2 + (base d t).im ^ 2 = ‖base d t‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      ring
    have hsq := sq_pos_of_pos hB.1
    by_contra! hcontra
    have hvs := abs_mul_abs_self (base d t).im
    nlinarith [mul_nonneg (sub_nonneg.mpr hcontra) (add_nonneg (abs_nonneg (base d t).im) hB.2.1.le)]
  have harg : |(base d t).im / ‖base d t‖| < 1 := by
    rw [abs_div, abs_of_pos hB.2.1, div_lt_one hB.2.1]
    exact himlt
  have h2 : ‖base d t‖/2 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hB.2.1],by linarith [hB.2.2]⟩
  have hs := (Real.differentiableAt_arcsin.mpr ⟨(abs_lt.mp harg).1.ne', (abs_lt.mp harg).2.ne⟩).comp t
    (him.div hn hB.2.1.ne')
  have hc := (Real.differentiableAt_arccos.mpr ⟨h2.1.ne',h2.2.ne⟩).comp t (hn.div_const 2)
  exact (differentiableAt_id.add hs).add hc

private theorem sq_contact (d t u : ℝ) :
    normSq ((d:ℂ) + n u - n t) = d^2 + 2 - 2 * Real.cos (u-t) + 2*d*(Real.cos u - Real.cos t) := by
  rw [show (d:ℂ) + n u - n t = (d:ℂ) + (n u - n t) by abel,
    Complex.normSq_add,Complex.normSq_sub,Complex.normSq_ofReal,n_sq,n_sq,← n_neg,← n_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.conj_re, Complex.sub_re, n_re]
  ring_nf

private def denom (d t : ℝ) : ℝ := Real.sin (forward d t - t) - d * Real.sin (forward d t)
private def offset (d t : ℝ) : ℝ := (Real.sin (forward d t) - Real.sin t) / denom d t

private theorem hasDerivAt_forward {d : ℝ} (hd : |d| < 1/2) {t : ℝ} (hn : denom d t ≠ 0) :
    HasDerivAt (forward d) (1 + d * offset d t) t := by
  have hf := (diff_forward hd t).hasDerivAt
  let q := deriv (forward d) t
  have hh : HasDerivAt (fun t ↦ d^2 + 2 - 2 * Real.cos (forward d t-t) +
      2*d*(Real.cos (forward d t)-Real.cos t))
      (0 - (2 * (-Real.sin (forward d t-t) * (q-1))) +
        (2*d) * ((-Real.sin (forward d t) * q) - (-Real.sin t * 1))) t := by
    simpa only [zero_sub, q] using
      (((hf.fun_sub (hasDerivAt_id' t)).cos.const_mul 2).const_sub (d^2+2)).fun_add
      ((hf.cos.fun_sub (hasDerivAt_id' t).cos).const_mul (2*d))
  have he : (fun t ↦ d^2 + 2 - 2 * Real.cos (forward d t-t) +
      2*d*(Real.cos (forward d t)-Real.cos t)) = fun _ : ℝ ↦ 1 := by
    funext z
    rw [← sq_contact,Complex.normSq_eq_norm_sq, ← dist_eq_norm, forward_exact hd, one_pow]
  rw [he] at hh
  have hz := hh.unique (hasDerivAt_const t (1:ℝ))
  have hprod : (q - 1) * denom d t = d * (Real.sin (forward d t) - Real.sin t) := by
    unfold denom
    linear_combination hz * (1/2:ℝ)
  have hq : q = 1 + d * offset d t := by
    have he := (eq_div_iff hn).mpr hprod
    unfold offset
    rw [← mul_div_assoc]
    exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
  exact hq ▸ hf

private def returnCross (d t : ℝ) : ℝ := forward (-d) (forward d t) - 2*h
private def gain (d t : ℝ) : ℝ := offset d t - offset (-d) (forward d t) -
  d * offset d t * offset (-d) (forward d t)

private theorem denom_zero (t : ℝ) : denom 0 t = Real.sin h := by simp [denom, forward_zero]
private theorem hsin : 0 < Real.sin h := by
  exact Real.sin_pos_of_pos_of_lt_pi (by dsimp [h]; linarith [Real.pi_pos]) (by dsimp [h]; linarith [Real.pi_pos])

private theorem gain_zero (t : ℝ) : gain 0 t = Real.sin (t + h) / Real.sin h := by
  simp only [gain, offset, forward_zero, denom_zero, neg_zero, zero_mul, sub_zero]
  have hs : Real.sin (t + h + h) + Real.sin t = Real.sin (t+h) := by
    calc
      _ = Real.sin ((t+h)+h) + Real.sin ((t+h)-h) := by rw [add_sub_cancel_right]
      _ = _ := by rw [Real.sin_add, Real.sin_sub, Real.cos_pi_div_three]; ring
  rw [← sub_div]
  congr 1
  linarith

private theorem continuousAt_denom {z : ℝ × ℝ} (hd : |z.1| < 1/2) :
    ContinuousAt (fun w : ℝ × ℝ ↦ denom w.1 w.2) z := by
  have hf := continuousAt_forward (z := z) hd
  unfold denom
  exact (Real.continuous_sin.continuousAt.comp (hf.sub continuous_snd.continuousAt)).sub
    (continuous_fst.continuousAt.mul (Real.continuous_sin.continuousAt.comp hf))

private theorem continuousAt_offset {z : ℝ × ℝ} (hd : |z.1| < 1/2) (hn : denom z.1 z.2 ≠ 0) :
    ContinuousAt (fun w : ℝ × ℝ ↦ offset w.1 w.2) z := by
  have hf := continuousAt_forward (z := z) hd
  exact ((Real.continuous_sin.continuousAt.comp hf).sub
    (Real.continuous_sin.continuousAt.comp continuous_snd.continuousAt)).div (continuousAt_denom hd) hn

private theorem gain_open : IsOpen {z : ℝ × ℝ | |z.1| < 1/2 ∧ denom z.1 z.2 ≠ 0 ∧
    denom (-z.1) (forward z.1 z.2) ≠ 0 ∧ 0 < gain z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hd,hden,hden',hg⟩
  let η : ℝ × ℝ → ℝ × ℝ := fun w ↦ (-w.1,forward w.1 w.2)
  have hin : ContinuousAt η z := continuous_fst.continuousAt.neg.prodMk (continuousAt_forward hd)
  have hd' : |(η z).1| < 1/2 := by simpa [η] using hd
  have hd₁ := continuousAt_denom (z := z) hd
  have hd₂ : ContinuousAt ((fun w : ℝ × ℝ ↦ denom w.1 w.2) ∘ η) z :=
    (continuousAt_denom hd').comp hin
  have hc₁ := continuousAt_offset hd hden
  have hc₂ : ContinuousAt ((fun w : ℝ × ℝ ↦ offset w.1 w.2) ∘ η) z :=
    (continuousAt_offset hd' hden').comp hin
  have hc : ContinuousAt (fun w : ℝ × ℝ ↦ gain w.1 w.2) z :=
    (hc₁.sub hc₂).sub ((continuous_fst.continuousAt.mul hc₁).mul hc₂)
  filter_upwards [(continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hd,
    hd₁.eventually_ne hden, hd₂.eventually_ne hden',
    continuousAt_const.eventually_lt hc hg] with w h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

private theorem return_expands : ∃ ε > 0, ε ≤ 1/2 ∧ ∀ d : ℝ, 0 < d → d < ε →
    StrictMonoOn (fun t ↦ returnCross d t - t) (Icc (-h/2) (3*h/2)) := by
  let J := Icc (-h/2) (3*h/2)
  obtain ⟨U,V,hU,_,h0,hV,hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:ℝ)))
    (isCompact_Icc (a := -h/2) (b := 3*h/2)) gain_open (by
      rintro ⟨d,t⟩ ⟨hd,ht⟩
      change d = 0 at hd
      subst d
      refine ⟨by norm_num,by rw [denom_zero]; exact hsin.ne',by simp only [neg_zero, denom_zero]; exact hsin.ne',?_⟩
      rw [gain_zero]
      apply div_pos _ hsin
      have hL : -(Real.pi/3)/2 ≤ t := ht.1
      have hR : t ≤ 3*(Real.pi/3)/2 := ht.2
      exact Real.sin_pos_of_pos_of_lt_pi
        (by change 0 < t + Real.pi/3; linarith [hL,Real.pi_pos])
        (by change t + Real.pi/3 < Real.pi; linarith [hR,Real.pi_pos]))
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton 0)))
  let ε : ℝ := min r (1/2)
  have he : 0 < ε := lt_min hr (by norm_num)
  refine ⟨ε,he,min_le_right _ _,fun d hd hde ↦ ?_⟩
  have hdU : d ∈ U := hrU (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]; exact hde.trans_le (min_le_left _ _))
  have hall (t : ℝ) (ht : t ∈ J) :
      |d| < 1/2 ∧ denom d t ≠ 0 ∧ denom (-d) (forward d t) ≠ 0 ∧ 0 < gain d t :=
    hUV (show (d,t) ∈ U ×ˢ V from ⟨hdU,hV ht⟩)
  have der (t : ℝ) (ht : t ∈ J) : HasDerivAt (fun t ↦ returnCross d t - t) (d * gain d t) t := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hall t ht
    have hf := hasDerivAt_forward h₁ h₂
    have hg := hasDerivAt_forward (by simpa using h₁) h₃
    have h' := ((hg.comp t hf).sub_const (2*h)).fun_sub (hasDerivAt_id' t)
    have he : (1 + -d * offset (-d) (forward d t)) * (1 + d * offset d t) - 1 = d * gain d t := by
      unfold gain
      ring
    rw [← he]
    exact h'
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun t ht ↦ (der t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ J := interior_subset ht
    rw [(der t ht').deriv]
    exact mul_pos hd (hall t ht').2.2.2

private def Gap (B : Set ℝ) (a b : ℝ) : Prop :=
  a ∈ B ∧ b ∈ B ∧ a ≤ b ∧ ∀ v ∈ B, v ≤ a ∨ b ≤ v

private theorem gap_periodic {B : Set ℝ} {h : ℝ} (hp : Periodic (· ∈ B) h) {a b : ℝ}
    (hg : Gap B a b) : Gap B (a-h) (b-h) := by
  refine ⟨(hp.sub_eq a).mpr hg.1,(hp.sub_eq b).mpr hg.2.1,by linarith [hg.2.2.1], ?_⟩
  intro v hv
  rcases hg.2.2.2 (v+h) ((hp v).mpr hv) with h | h
  · left; linarith
  · right; linarith

private theorem gap_width {B : Set ℝ} {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h) {a b : ℝ}
    (hg : Gap B a b) : b - a ≤ h := by
  rcases hg.2.2.2 (a+h) ((hp a).mpr hg.1) with h | h <;> linarith

private theorem exists_max_gap {B : Set ℝ} (hB : IsClosed B) (hn : B.Nonempty)
    (hproper : Bᶜ.Nonempty) {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h) :
    ∃ a b, Gap B a b ∧ a ∈ Icc 0 h ∧ a < b ∧ ∀ a' b', Gap B a' b' → b' - a' ≤ b - a := by
  have near (t : ℝ) : ∃ s ∈ B, s ≤ t ∧ t < s + h := by
    obtain ⟨x,hx⟩ := hn
    let k := ⌊(t-x)/h⌋
    refine ⟨x + (k:ℝ)*h, (hp.int_mul k x).mpr hx, ?_, ?_⟩
    · have hk : (k:ℝ) ≤ (t-x)/h := Int.floor_le _
      have ht := (le_div_iff₀ hh).mp hk
      linarith
    · have hk : (t-x)/h < (k:ℝ)+1 := Int.lt_floor_add_one _
      have ht := (div_lt_iff₀ hh).mp hk
      linarith
  obtain ⟨t,ht⟩ := hproper
  obtain ⟨s,hs,hst,hts⟩ := near t
  have hs' := (hp s).mpr hs
  obtain ⟨a,ha,ham⟩ := (isCompact_Icc.inter_left hB).exists_isMaxOn
    (show (B ∩ Icc s t).Nonempty from ⟨s,hs,le_rfl,hst⟩) continuous_id.continuousOn
  obtain ⟨b,hb,hbm⟩ := (isCompact_Icc.inter_left hB).exists_isMinOn
    (show (B ∩ Icc t (s+h)).Nonempty from ⟨s+h,hs',hts.le,le_rfl⟩) continuous_id.continuousOn
  have hab : a < b := by
    have h₁ : a < t := lt_of_le_of_ne ha.2.2 (fun h ↦ ht (h ▸ ha.1))
    have h₂ : t < b := lt_of_le_of_ne hb.2.1 (fun h ↦ ht (h.symm ▸ hb.1))
    exact h₁.trans h₂
  have hgap : Gap B a b := by
    refine ⟨ha.1,hb.1,hab.le,?_⟩
    intro v hv
    by_cases hvt : v ≤ t
    · left
      by_cases hvs : v < s
      · exact hvs.le.trans ha.2.1
      · exact ham (show v ∈ B ∩ Icc s t from ⟨hv,le_of_not_gt hvs,hvt⟩)
    · right
      by_cases hsv : s+h < v
      · exact hb.2.2.trans hsv.le
      · exact hbm (show v ∈ B ∩ Icc t (s+h) from ⟨hv,le_of_not_ge hvt,le_of_not_gt hsv⟩)
  let K : Set (ℝ × ℝ) := ((Icc 0 h) ×ˢ Icc 0 (2*h)) ∩ {z | Gap B z.1 z.2}
  have hKG : IsClosed {z : ℝ × ℝ | Gap B z.1 z.2} := by
    have he : {z : ℝ × ℝ | Gap B z.1 z.2} = (B ×ˢ B) ∩ {z | z.1 ≤ z.2} ∩
        ⋂ v : B, ({z | v.val ≤ z.1} ∪ {z | z.2 ≤ v.val}) := by
      ext z
      simp [Gap, and_assoc]
    rw [he]
    exact ((hB.prod hB).inter (isClosed_le continuous_fst continuous_snd)).inter
      (isClosed_iInter fun v ↦ (isClosed_le continuous_const continuous_fst).union
        (isClosed_le continuous_snd continuous_const))
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hKG
  have reduce {a b : ℝ} (hg : Gap B a b) : ∃ z ∈ K, z.2-z.1 = b-a := by
    let k := ⌊a/h⌋
    let d : ℝ := (k:ℝ)*h
    have hpg := gap_periodic (hp.int_mul k) hg
    have ha₀ : 0 ≤ a-d := by
      have hk : (k:ℝ) ≤ a/h := Int.floor_le _
      have ht := (le_div_iff₀ hh).mp hk
      linarith
    have ha₁ : a-d < h := by
      have hk : a/h < (k:ℝ)+1 := Int.lt_floor_add_one _
      have ht := (div_lt_iff₀ hh).mp hk
      linarith
    have hb₁ : b-d ≤ 2*h := by linarith [gap_width hh hp hg]
    refine ⟨(a-d,b-d),⟨⟨⟨ha₀,ha₁.le⟩,⟨by linarith [hg.2.2.1],hb₁⟩⟩,hpg⟩,by dsimp; ring⟩
  obtain ⟨z,hz,hzd⟩ := reduce hgap
  obtain ⟨w,hw,hm⟩ := hK.exists_isMaxOn ⟨z,hz⟩ (continuous_snd.sub continuous_fst).continuousOn
  have hzle := hm hz
  change z.2-z.1 ≤ w.2-w.1 at hzle
  refine ⟨w.1,w.2,hw.2,hw.1.1,by linarith,fun a' b' h' ↦ ?_⟩
  obtain ⟨u,hu,hud⟩ := reduce h'
  have hle := hm hu
  change u.2-u.1 ≤ w.2-w.1 at hle
  rwa [hud] at hle

/-- Every periodic, closed nontrivial boundary has a largest gap. An exact
return preserving the boundary and strictly increasing `f(t)-t` on a
sector of twice the period is therefore impossible. -/
private theorem no_expanding_periodic_boundary {B : Set ℝ} (hB : IsClosed B) (hn : B.Nonempty)
    (hproper : Bᶜ.Nonempty) {h : ℝ} (hh : 0 < h) (hp : Periodic (· ∈ B) h) {f : ℝ → ℝ}
    (hf : Continuous f) (hpres : ∀ t, f t ∈ B ↔ t ∈ B)
    (hg : StrictMonoOn (fun t ↦ f t - t) (Icc (-h/2) (3*h/2))) : False := by
  obtain ⟨a,b,hab,ha,hab',hm⟩ := exists_max_gap hB hn hproper hh hp
  let J := Icc (-h/2) (3*h/2)
  have place : ∃ u ∈ J, ∃ v ∈ J, u < v ∧ Gap B u v ∧ v-u = b-a := by
    have hw := gap_width hh hp hab
    by_cases h₀ : a ≤ h/2
    · exact ⟨a,⟨by linarith [ha.1],by linarith⟩,b,⟨by linarith [ha.1],by linarith⟩,hab',hab,rfl⟩
    · exact ⟨a-h,⟨by linarith,by linarith [ha.2]⟩,b-h,
        ⟨by linarith,by linarith [ha.2]⟩,by linarith,gap_periodic hp hab,by ring⟩
  obtain ⟨u,hu,v,hv,huv,huvg,hwidth⟩ := place
  have hlt := hg hu hv huv
  change f u-u < f v-v at hlt
  have huv' : f u < f v := by linarith
  have hnew : Gap B (f u) (f v) := by
    refine ⟨(hpres u).mpr huvg.1,(hpres v).mpr huvg.2.1,huv'.le,?_⟩
    intro z hz
    by_contra! hh'
    obtain ⟨w,hw,rfl⟩ := intermediate_value_Icc huv.le hf.continuousOn ⟨hh'.1.le,hh'.2.le⟩
    have hw' := (hpres w).mp hz
    rcases huvg.2.2.2 w hw' with h | h
    · have he : w = u := le_antisymm h hw.1
      subst w
      exact lt_irrefl _ hh'.1
    · have he : w = v := le_antisymm hw.2 h
      subst w
      exact lt_irrefl _ hh'.2
  have he := hm _ _ hnew
  linarith

/-- The boundary of two closed phases on a rim is where both selected
supports are present (other supports may also be present). -/
def binaryBoundary (P : Paint) (p : ℂ) (i j : Label) : Set Circle :=
  supportTrace P p i ∩ supportTrace P p j

/-- Transverse unit contacts between close binary-covered rims preserve
boundary membership, because either unambiguous source phase excludes its
support at the other end. No global independence of a closure is used. -/
theorem binaryBoundary_contact_iff (P : Paint) {p q : ℂ} {i j : Label}
    (hp : ∀ a, site p a ∈ P.F i ∪ P.F j) (hq : ∀ a, site q a ∈ P.F i ∪ P.F j)
    (hpq : dist p q < 1) {a b : Circle} (hab : dist (site q b) (site p a) = 1) :
    a ∈ binaryBoundary P p i j ↔ b ∈ binaryBoundary P q i j := by
  have oneWay {x y : ℂ} (hxy : dist x y < 1) {u v : Circle}
      (hc : ∀ v, site y v ∈ P.F i ∪ P.F j)
      (hd : dist (site x u) (site y v) = 1)
      (hu : u ∈ binaryBoundary P x i j) : v ∈ binaryBoundary P y i j := by
    have hx : site x u ≠ y := by
      intro he
      have h := dist_site_root x u
      rw [he,dist_comm] at h
      linarith
    have hT : site x u ≠ y + 2 * (v : ℂ) := by
      intro he
      have h := dist_triangle (site x u) x y
      rw [dist_site_root,he,dist_eq_norm,add_sub_cancel_left,norm_mul,Circle.norm_coe,mul_one] at h
      norm_num at h
      linarith
    constructor
    · change site y v ∈ P.F i
      by_contra hi
      have hl : ∀ᶠ v' in 𝓝 v, site y v' ∈ P.F j :=
        Filter.Eventually.mono ((isClosed_supportTrace P y i).isOpen_compl.mem_nhds hi)
          fun w hw ↦ (hc w).resolve_left hw
      exact no_F_of_transverse P hl hd hx hT hu.2
    · change site y v ∈ P.F j
      by_contra hj
      have hl : ∀ᶠ v' in 𝓝 v, site y v' ∈ P.F i :=
        Filter.Eventually.mono ((isClosed_supportTrace P y j).isOpen_compl.mem_nhds hj)
          fun w hw ↦ (hc w).resolve_right hw
      exact no_F_of_transverse P hl hd hx hT hu.1
  exact ⟨oneWay hpq hq (by rwa [dist_comm]),oneWay (by rwa [dist_comm]) hp hab⟩


private theorem fixed_forward_cont {d : ℝ} (hd : |d| < 1/2) : Continuous (forward d) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (continuousAt_forward (z := (d,t)) hd).comp₂ continuousAt_const continuousAt_id

/-- Fixed-rim packing: distinct centers whose full rims are covered by the
same two supports have a uniform positive separation. The return map is
built from exact transverse unit crossings, and its larger gap is a gap
of the closed binary boundary, not a gap of an approximate phase. -/
theorem binary_rim_centers_separated :
    ∃ ε > (0:ℝ), ∀ (P : Paint) (p q : ℂ) (i j : Label), p ≠ q →
      (∀ a : Circle, site p a ∈ P.F i ∪ P.F j) →
      (∀ a : Circle, site q a ∈ P.F i ∪ P.F j) → ε ≤ dist p q := by
  obtain ⟨ε,hε,hε₂,hexpand⟩ := return_expands
  refine ⟨ε,hε,fun P p q i j hpq hp hq ↦ ?_⟩
  by_contra! hclose
  let d := dist q p
  have hd : 0 < d := dist_pos.mpr hpq.symm
  have hdε : d < ε := by unfold d; rwa [dist_comm]
  have hhalf : |d| < 1/2 := by rw [abs_of_pos hd]; exact hdε.trans_le hε₂
  have hdclose : dist p q < 1 := by linarith [hdε,hε₂,dist_comm p q]
  let θ : Circle := ⟨(q-p)/(d:ℂ),by
    change (q-p)/(d:ℂ) ∈ sphere (0:ℂ) 1
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg hd.le,div_self hd.ne']⟩
  have hdir : (θ:ℂ)*(d:ℂ) = q-p := by
    change ((q-p)/(d:ℂ))*(d:ℂ) = q-p
    apply div_mul_cancel₀
    exact Complex.ofReal_ne_zero.mpr hd.ne'
  have hqp : q = p + (θ:ℂ)*(d:ℂ) := by rw [hdir]; abel
  have hpq' : p = q + (θ:ℂ)*((-d : ℝ):ℂ) := by rw [Complex.ofReal_neg,mul_neg,hdir]; abel
  let u : ℝ → Circle := fun t ↦ θ * Circle.exp t
  have hu : Continuous u := continuous_const.mul Circle.exp.continuous
  have hus : Surjective u := (Homeomorph.mulLeft θ).surjective.comp Circle.exp_surjective
  have unit {x y : ℂ} {v : ℝ} (hy : y = x + (θ:ℂ)*(v:ℂ)) (hv : |v| < 1/2) (t : ℝ) :
      dist (site y (u (forward v t))) (site x (u t)) = 1 := by
    have he (r : ℝ) : (u r : ℂ) = (θ:ℂ)*n r := rfl
    rw [site,site,he,he,hy,dist_eq_norm]
    rw [show x + (θ:ℂ)*(v:ℂ) + (θ:ℂ)*n (forward v t) - (x + (θ:ℂ)*n t) =
      (θ:ℂ)*((v:ℂ) + n (forward v t) - n t) by ring,
      norm_mul,Circle.norm_coe,one_mul,← dist_eq_norm,forward_exact hv]
  let B := u ⁻¹' binaryBoundary P p i j
  have hB : IsClosed B := ((isClosed_supportTrace P p i).inter (isClosed_supportTrace P p j)).preimage hu
  have hn₀ : (binaryBoundary P p i j).Nonempty := by
    have hi : (supportTrace P p i).Nonempty := by
      obtain ⟨a,ha⟩ := support_gap P p j
      exact ⟨a,(hp a).resolve_right ha⟩
    have hj : (supportTrace P p j).Nonempty := by
      obtain ⟨a,ha⟩ := support_gap P p i
      exact ⟨a,(hp a).resolve_left ha⟩
    exact closed_cover_overlap (isClosed_supportTrace P p i) (isClosed_supportTrace P p j) hi hj
      (eq_univ_of_forall hp)
  have hn : B.Nonempty := by
    obtain ⟨a,ha⟩ := hn₀
    obtain ⟨t,rfl⟩ := hus a
    exact ⟨t,ha⟩
  have hproper : Bᶜ.Nonempty := by
    obtain ⟨a,ha⟩ := support_gap P p i
    obtain ⟨t,rfl⟩ := hus a
    exact ⟨t,fun ht ↦ ha ht.1⟩
  have hper : Periodic (· ∈ B) h := by
    intro t
    apply propext
    change u (t+h) ∈ binaryBoundary P p i j ↔ u t ∈ binaryBoundary P p i j
    have he : u (t+h) = rotate (u t) := by
      simp only [u,rotate_apply,hexStep,Circle.exp_add]
      ac_rfl
    rw [he]
    exact (binaryBoundary_contact_iff P hp hp (by simp) (dist_adjacent p (u t))).symm
  have hneg : |(-d)| < 1/2 := by simpa using hhalf
  have hpres (t : ℝ) : returnCross d t ∈ B ↔ t ∈ B := by
    have h₁ := binaryBoundary_contact_iff P hp hq hdclose (unit hqp hhalf t)
    have h₂ := binaryBoundary_contact_iff P hq hp (by rwa [dist_comm]) (unit hpq' hneg (forward d t))
    have hx : forward (-d) (forward d t) ∈ B ↔ t ∈ B := (h₁.trans h₂).symm
    unfold returnCross
    have hshift := (hper.nsmul 2).sub_eq (forward (-d) (forward d t))
    rw [two_nsmul,← two_mul] at hshift
    rwa [hshift]
  have hc : Continuous (returnCross d) := ((fixed_forward_cont hneg).comp (fixed_forward_cont hhalf)).sub continuous_const
  exact no_expanding_periodic_boundary hB hn hproper (by change 0 < Real.pi/3; positivity) hper
    hc hpres (hexpand d hd hdε)

/-- Geometric isolation used in the overlapping-menu alternative of the
lower-six proof. The set `K` is any set of fourfold roots with at most two
menu pairs; only at the marked root do we require no quintuples on its rim. -/
theorem isolated_fourfold_of_small_menus (P : Paint) {K : Set ℂ} {p : ℂ} (hp : p ∈ K)
    (hK : ∀ q ∈ K, (P.labels q).card = 4 ∧
      ∃ E B : Finset Label, rootMenu P q ⊆ {E,B})
    (hNQ : ∀ a : Circle, P.labels (site p a) ≠ Finset.univ) :
    ∀ᶠ q in 𝓝 p, q ∈ K → q = p := by
  obtain ⟨hc,E,B,hbound⟩ := hK p hp
  obtain ⟨s,i,hs,hiE,hiB,hm,hcov⟩ := overlapping_menu_rim_cover P hc hNQ hbound
  have hE : E ∈ rootMenu P p := by rw [hm]; simp
  have hB : B ∈ rootMenu P p := by rw [hm]; simp
  have hne : E ≠ B := by
    intro he
    rw [he] at hm
    simp only [insert_eq_of_mem (mem_singleton B)] at hm
    exact no_singleton_rootMenu_of_no_quintuple P hc hNQ hm
  obtain ⟨r,hr,hsep⟩ := binary_rim_centers_separated
  have hball : ∀ᶠ q in 𝓝 p, q ∈ ball p r := isOpen_ball.mem_nhds (mem_ball_self hr)
  filter_upwards [P.ceiling_nhds p, rootMenu_persists P hE, rootMenu_persists P hB, hball]
    with q hceil hEp hBp hclose hq
  obtain ⟨hcq,A,C,hBq⟩ := hK q hq
  have heq := Finset.eq_of_subset_of_card_le hceil (by rw [hc,hcq])
  have hEq : E ∈ rootMenu P q := hEp (heq.symm ▸ hE.2.1)
  have hBq' : B ∈ rootMenu P q := hBp (heq.symm ▸ hB.2.1)
  have hA (D : Finset Label) (hqD : D ∈ rootMenu P q) : i ∈ D := by
    have h1 : E = A ∨ E = C := by simpa using hBq hEq
    have h2 : B = A ∨ B = C := by simpa using hBq hBq'
    have h3 : D = A ∨ D = C := by simpa using hBq hqD
    have h : D = E ∨ D = B := by grind
    exact h.elim (fun he ↦ he.symm ▸ hiE) (fun he ↦ he.symm ▸ hiB)
  have cov := rim_cover_of_common_menu_label P (heq.trans hs) hA
  by_contra hneq
  exact (mem_ball.mp hclose).not_ge (hsep P q p s i hneq cov hcov)

/-- The edges of a cyclic ordering of four distinct vertices. -/
def cycleFourEdges (v : Fin 4 ↪ Label) : Finset (Finset Label) :=
  Finset.univ.image fun i ↦ {v i,v (i+1)}

private theorem not_cycle_edge_is_diagonal (v : Fin 4 ↪ Label) {E : Finset Label}
    (hE : E.card = 2) (hsub : E ⊆ Finset.univ.image v)
    (hmiss : E ∉ cycleFourEdges v) : E = {v 0,v 2} ∨ E = {v 1,v 3} := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hE
  have ha : a ∈ Finset.univ.image v := hsub (by simp [he])
  have hb : b ∈ Finset.univ.image v := hsub (by simp [he])
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hb
  subst a b
  have hu (i : Fin 4) : ({v i,v (i+1)} : Finset Label) ∈ cycleFourEdges v :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  rw [he] at hmiss ⊢
  have hjk : j ≠ k := fun h ↦ hab (congrArg v h)
  have hnext : j+1 ≠ k := fun h ↦ hmiss (h ▸ hu j)
  have hprev : k+1 ≠ j := fun h ↦ hmiss (by rw [← h, Finset.pair_comm]; exact hu k)
  have cases4 : ∀ j k : Fin 4, j ≠ k → j+1 ≠ k → k+1 ≠ j →
      (j = 0 ∧ k = 2) ∨ (j = 2 ∧ k = 0) ∨ (j = 1 ∧ k = 3) ∨ (j = 3 ∧ k = 1) := by decide
  have hd := cases4 j k hjk hnext hprev
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inl (Finset.pair_comm _ _)
  · exact Or.inr rfl
  · exact Or.inr (Finset.pair_comm _ _)

/-- A four-cycle spanning the root palette cannot survive two distinct,
overlapping menu deletions. The meridian theorem is not assumed here. -/
theorem no_surviving_cycle_of_overlapping_menu (P : Paint) {p : ℂ} {E B : Finset Label}
    (hE : E ∈ rootMenu P p) (hB : B ∈ rootMenu P p) (hne : E ≠ B) (hinter : ¬ Disjoint E B)
    (v : Fin 4 ↪ Label) (hv : Finset.univ.image v = P.labels p)
    (hskip : ∀ A ∈ cycleFourEdges v, A ∉ rootMenu P p) : False := by
  have hmE : E ∉ cycleFourEdges v := fun hh ↦ hskip E hh hE
  have hmB : B ∉ cycleFourEdges v := fun hh ↦ hskip B hh hB
  have hdiag : Disjoint ({v 0,v 2} : Finset Label) {v 1,v 3} := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hi' : i = v 0 ∨ i = v 2 := by simpa using hi
    have hj' : i = v 1 ∨ i = v 3 := by simpa using hj
    rcases hi' with h | h <;> rcases hj' with h' | h' <;>
      (have he := v.injective (h.symm.trans h'); exact (show _ ≠ _ by decide) he)
  rcases not_cycle_edge_is_diagonal v hE.1 (hv.symm ▸ hE.2.1) hmE with ha | ha <;>
    rcases not_cycle_edge_is_diagonal v hB.1 (hv.symm ▸ hB.2.1) hmB with hb | hb
  · exact hne (ha.trans hb.symm)
  · exact hinter (ha.symm ▸ hb.symm ▸ hdiag)
  · exact hinter (ha.symm ▸ hb.symm ▸ hdiag.symm)
  · exact hne (ha.trans hb.symm)

/-- The geometry in the fourfold alternative of the lower-six proof. The
external meridian input is stated explicitly: at an isolated root in `K`
it must supply a spanning four-cycle using no menu edge. -/
theorem fourfold_set_empty_of_local_cycles (P : Paint) (K : Set ℂ)
    (hK : ∀ p ∈ K, (P.labels p).card = 4 ∧
      ∃ E B : Finset Label, rootMenu P p ⊆ {E,B})
    (hNQ : ∀ z : ℂ, P.labels z ≠ Finset.univ)
    (hcycles : ∀ p ∈ K, (∀ᶠ q in 𝓝 p, q ∈ K → q = p) →
      ∃ v : Fin 4 ↪ Label, Finset.univ.image v = P.labels p ∧
        ∀ A ∈ cycleFourEdges v, A ∉ rootMenu P p) : K = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hc,E,B,hmenu⟩ := hK p hp
  obtain ⟨_,i,_,hiE,hiB,hm,_⟩ := overlapping_menu_rim_cover P hc (fun a ↦ hNQ (site p a)) hmenu
  have hE : E ∈ rootMenu P p := by rw [hm]; simp
  have hB : B ∈ rootMenu P p := by rw [hm]; simp
  have hne : E ≠ B := by
    intro he
    rw [he] at hm
    simp only [insert_eq_of_mem (mem_singleton B)] at hm
    exact no_singleton_rootMenu_of_no_quintuple P hc (fun a ↦ hNQ (site p a)) hm
  obtain ⟨v,hv,hcycles⟩ := hcycles p hp
    (isolated_fourfold_of_small_menus P hp hK (fun a ↦ hNQ (site p a)))
  exact no_surviving_cycle_of_overlapping_menu P hE hB hne
    (Finset.not_disjoint_iff.mpr ⟨i,hiE,hiB⟩) v hv hcycles

end
end HN.Rim
