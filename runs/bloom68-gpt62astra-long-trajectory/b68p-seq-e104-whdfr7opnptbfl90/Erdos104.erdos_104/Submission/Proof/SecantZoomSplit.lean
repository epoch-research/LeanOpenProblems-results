import Submission.Proof.SecantZoomTail

/-! # Actual (trimmed) children; the site-injective static chart bill
One distinct physical representative per occupied point suffices. In
particular the chart is *not* invoked on the multivalued lift of a site.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

theorem Lists.W_le_sq (L : Lists) : L.W ≤ (L.N:ℝ)^2 := by
  have h : L.prod ≤ L.N^3 := by
    rw [pow_succ,sq]; exact Nat.mul_le_mul (Nat.mul_le_mul ((le_max_left ..).trans (le_max_left ..)) ((le_max_right ..).trans (le_max_left ..))) (le_max_right ..)
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [L.cube]; have hc : (L.prod:ℝ) ≤ (L.N:ℝ)^3 := by exact_mod_cast h
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans_eq (by ring)

structure Split (Z : Zoom) where
  F : Frame
  z : ℂ → Pt
  reads : Reads Z.T Z.T.sites Z.l F z
  more : 1 < (Z.T.sites.image z).card

theorem Zoom.has_split {Z : Zoom} (h : 1 < Z.T.sites.card) : Nonempty (Split Z) :=
  let ⟨F,z,r,m⟩ := Z.split _ Subset.rfl h; ⟨⟨F,z,r,m⟩⟩

namespace Split
variable {Z : Zoom} (D : Split Z)
abbrev G : Grid := ⟨Z.l,D.F⟩
def U := Z.T.sites.image D.z
def fiber (u : Pt) := Z.T.sites.filter (fun h => D.z h=u)
def child (u : Pt) := Z.cut (D.fiber u) (filter_subset ..)
abbrev w (u : Pt) := (D.child u).W
abbrev m (u : Pt) := (D.child u).m

theorem sub_full (u : Pt) : (D.child u).L.Sub (D.G.full Z.L u) := by
  refine ⟨?_,?_,?_⟩ <;> intro p hp <;> obtain ⟨h,hh,rfl⟩ := mem_image.mp hp <;> obtain ⟨hh,he⟩ := mem_filter.mp hh <;>
    obtain ⟨ha,hb,hc⟩ := D.reads h hh <;> rw [he] at ha hb hc <;>
    exact mem_filter.mpr ⟨role_mem _ hh _,by first | exact ha.symm | exact hb.symm | exact hc.symm⟩

theorem sub_parent (u : Pt) : (D.child u).L.Sub Z.L := lists_mono Z.T (filter_subset ..)
theorem smaller (u : Pt) : (D.child u).T.sites.card < Z.T.sites.card := by
  apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩; intro eq
  have sub : D.U ⊆ {u} := by
    intro v hv; obtain ⟨h,hh,rfl⟩ := mem_image.mp hv
    have he : h ∈ D.fiber u := by change _ ∈ Z.T.sites.filter _; rw [eq]; exact hh
    exact mem_singleton.mpr (mem_filter.mp he).2
  have hh := (card_le_card sub).trans_eq (card_singleton u); exact (not_lt_of_ge hh) D.more

theorem count : (∑ u ∈ D.U, D.m u) = Z.m := by
  have e := card_eq_sum_card_fiberwise (f:=D.z) (s:=Z.T.sites) (t:=D.U) (fun _ hh => mem_image_of_mem _ hh)
  exact_mod_cast e.symm

theorem budget (sec : Sector Z.l Z.L) : ∑ u ∈ D.U, D.w u ≤ Z.W :=
  (sum_le_sum (fun u _ => Lists.W_mono (D.sub_full u))).trans (D.G.sum_full Z.L (Grid.trans_of_sector sec) D.U)

private theorem pins_restrict (S : Finset ℂ) (hs : S ⊆ Z.T.sites) : (Z.T.restrict S hs).pins.card ≤ 3*Z.L.N := by
  have sub : (Z.T.restrict S hs).pins ⊆ Z.L.a ∪ Z.L.b ∪ Z.L.c := by
    intro p hp; obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp; obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    fin_cases i
    · exact mem_union_left _ (mem_union_left _ (role_mem _ (hs hh) 0))
    · exact mem_union_left _ (mem_union_right _ (role_mem _ (hs hh) 1))
    · exact mem_union_right _ (role_mem _ (hs hh) 2)
  have a : Z.L.a.card ≤ Z.L.N := (le_max_left ..).trans (le_max_left ..)
  have b : Z.L.b.card ≤ Z.L.N := (le_max_right ..).trans (le_max_left ..)
  have c : Z.L.c.card ≤ Z.L.N := le_max_right ..
  have e := (card_le_card sub).trans (card_union_le ..); have e' := card_union_le Z.L.a Z.L.b; omega

theorem representatives : ∃ R ⊆ Z.T.sites, Set.InjOn D.z R ∧ R.card = D.U.card := by
  let pick (u : Pt) := if h : u ∈ D.U then (mem_image.mp h).choose else 0
  have spec {u} (h : u ∈ D.U) : pick u ∈ Z.T.sites ∧ D.z (pick u) = u := by
    dsimp only [pick]; rw [dif_pos h]; exact (mem_image.mp h).choose_spec
  refine ⟨D.U.image pick,?_,?_,card_image_of_injOn (fun u hu v hv he => (spec hu).2.symm.trans ((congrArg D.z he).trans (spec hv).2))⟩
  · intro x hx; obtain ⟨u,hu,rfl⟩ := mem_image.mp hx; exact (spec hu).1
  · intro h hh g hg e; obtain ⟨u,hu,rfl⟩ := mem_image.mp hh; obtain ⟨v,hv,rfl⟩ := mem_image.mp hg
    exact congrArg pick ((spec hu).2.symm.trans (e.trans (spec hv).2))

/-- Inhomogeneous form, convenient also for paying a fixed cap on *each*
small child. `n` is replaced here by the largest actually used slot. -/
theorem occupied (chart : StaticChart) {e : ℝ} (he : 0 < e) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : Zoom} (D : Split Z),
    (D.U.card:ℝ) ≤ e*(Z.L.N:ℝ)^2+K := by
  obtain ⟨n₀,h₀⟩ := chart (e/9) (by positivity)
  refine ⟨2*(n₀:ℝ)^2,by positivity,fun {Z} D => ?_⟩
  rcases le_total n₀ (3*Z.L.N) with big|small
  · obtain ⟨R,hR,hinj,hcard⟩ := D.representatives
    have h := h₀ _ big (Z.T.restrict R hR) (pins_restrict R hR) Z.l D.F D.z (fun h hh => D.reads h (hR hh)) hinj
    change (R.card:ℝ) ≤ _ at h; rw [hcard] at h; push_cast at h; nlinarith only [h,sq_nonneg (n₀:ℝ)]
  · have h := (Nat.cast_le.mpr (card_image_le (s:=Z.T.sites) (f:=D.z)) : (D.U.card:ℝ) ≤ Z.m)
    have hn : Z.L.N ≤ n₀ := by omega
    have := pow_le_pow_left₀ (Nat.cast_nonneg Z.L.N) (Nat.cast_le.mpr hn : (Z.L.N:ℝ) ≤ n₀) 2
    nlinarith only [h,marks_le Z.T Subset.rfl,Z.L.W_le_sq,this,mul_nonneg he.le (sq_nonneg (Z.L.N:ℝ))]

private theorem sum_erase_le {I : Type*} [DecidableEq I] (U : Finset I) (f : I → ℝ) (u : I) (hf : 0 ≤ f u) :
    ∑ i ∈ U, f i ≤ (∑ i ∈ U.erase u, f i) + f u := by
  by_cases h : u ∈ U
  · exact (sum_erase_add _ _ h).symm.le
  · rw [erase_eq_of_notMem h]; linarith

/-- Quantitative near-extremal window. The conclusion compares the loss to
the *actual drop*, not to the parent mass. The actual dominant child is large
and its integer list product strictly drops. -/
theorem dominant {r : ℝ} (hr : 0 < r) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/6 ∧ ∀ {Z : Zoom} (D : Split Z),
    Sector Z.l Z.L → 0 < Z.W → (1-δ)*Z.W ≤ ∑ v ∈ D.U, D.w v →
    ∃ u : Pt, (2/3:ℝ)*Z.W ≤ D.w u ∧ Z.m-D.m u ≤ r*(Z.W-D.w u) ∧ (D.child u).L.prod < Z.L.prod := by
  let δ := min (κ^2/12) (min (1/6:ℝ) ((r/9)^3/3))
  have kr : 0 < κ := by norm_num [κ]
  have dp : 0 < δ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have d1 : δ ≤ 1/6 := (min_le_right ..).trans (min_le_left ..)
  have d2 : δ ≤ (r/9)^3/3 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,dp,d1,fun {Z} D sec hw sat => ?_⟩
  let V := D.G.support Z.L ∪ D.U
  have sat' : (1-δ)*Z.W ≤ ∑ v ∈ V, (D.G.full Z.L v).W := sat.trans ((sum_le_sum (fun v _ => Lists.W_mono (D.sub_full v))).trans
    (sum_le_sum_of_subset_of_nonneg subset_union_right (fun v _ _ => (D.G.full Z.L v).W_nonneg)))
  have n := (le_div_iff₀ hw).mpr sat'; rw [sum_div] at n
  have cl := D.G.close_of_deficit (Grid.trans_of_sector sec) hw (subset_union_left (s₂:=D.U)) kr.le (by linarith only [n,show δ ≤ κ^2/12 from min_le_left ..])
  obtain ⟨u,heavy⟩ := D.G.common_mode hw sec cl
  let K := D.G.full Z.L u; let s := Grid.tail Z.L K
  obtain ⟨sn,_,_,least⟩ := Grid.tail_spec hw (D.G.full_sub Z.L u)
  have small : s ≤ 20*κ := least heavy
  have rs : rt s ≤ 1/9 := by apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by norm_num); rw [rt_cube sn]; exact small.trans (by norm_num [κ])
  have off := D.G.off_point (Grid.trans_of_sector sec) hw u D.U
  change _ ≤ 3*s*rt s*Z.W at off
  have off' : (∑ v ∈ D.U.erase u, D.w v) ≤ 3*s*rt s*Z.W := (sum_le_sum (fun v _ => Lists.W_mono (D.sub_full v))).trans off
  have off1 : (∑ v ∈ D.U.erase u, D.w v) ≤ s*Z.W/3 := off'.trans (by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rs sn) hw.le])
  have drop := Grid.drop hw (D.G.full_sub Z.L u)
  have wle := Lists.W_mono (D.sub_full u)
  change D.w u ≤ K.W at wle; change 2/3*s*Z.W ≤ Z.W-K.W at drop
  have total := sum_erase_le D.U D.w u (D.child u).L.W_nonneg
  change 0 ≤ s at sn
  have absorb : s ≤ 3*δ := le_of_mul_le_mul_right (a:=Z.W) (by nlinarith only [sat,total,off1,wle,drop]) hw
  have tiny : rt s ≤ r/9 := by apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity); rw [rt_cube sn]; linarith only [absorb,d2]
  have count := sum_erase_le D.U D.m u (Nat.cast_nonneg _); rw [D.count] at count
  have cap : (∑ v ∈ D.U.erase u, D.m v) ≤ 2*∑ v ∈ D.U.erase u, D.w v := by
    rw [mul_sum]; exact sum_le_sum fun v _ => marks_le (D.child v).T Subset.rfl
  have loss : Z.m-D.m u ≤ r*(Z.W-D.w u) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left tiny sn) hw.le
    have h' := mul_le_mul_of_nonneg_left drop hr.le
    nlinarith only [h,h',cap,count,off',mul_le_mul_of_nonneg_left wle hr.le]
  have lt : D.m u < Z.m := by exact_mod_cast D.smaller u
  have wlt : D.w u < Z.W := by
    by_contra! hn; linarith only [lt,loss,mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr hn)]
  refine ⟨u,?_,loss,?_⟩
  · nlinarith only [sat,total,off1,mul_le_mul_of_nonneg_right absorb hw.le,mul_le_mul_of_nonneg_right d1 hw.le]
  · by_contra! h; exact wlt.not_ge (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) (by norm_num : (0:ℝ) ≤ 2/3))
end Split
end
end SecantZoom
