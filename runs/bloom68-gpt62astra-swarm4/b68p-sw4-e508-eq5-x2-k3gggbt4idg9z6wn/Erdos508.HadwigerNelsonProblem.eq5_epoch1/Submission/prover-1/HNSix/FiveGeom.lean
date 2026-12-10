import Submission.HNSix.MatchTriple
import Submission.HNSix.FiveHex

/-! # The weak graph at a fivefold point

The labels are the *closed supports* containing the point. We use actual unit
witnesses for `Weak`; no disjointness of supports or boundary measure assumption
is imposed. Angles on the real lift have period six.
-/

namespace HNSix.FiveGeom
open Set Metric Filter Complex MatchGeom
open scoped Topology
noncomputable section

/-- All support labels at `y`. -/
def labels (F : Hue → Set ℂ) (y : ℂ) : Finset Hue := by
  classical exact Finset.univ.filter (fun i => y ∈ F i)

@[simp] theorem mem_labels {F : Hue → Set ℂ} {y : ℂ} {i : Hue} :
    i ∈ labels F y ↔ y ∈ F i := by classical simp [labels]

/-- Unit vectors to the slots of a regular hexagon, started at angle `t`. -/
def slot (t : ℝ) (j : Fin 6) : ℂ := dir (t + (j.val : ℝ))

@[simp] theorem norm_slot (t : ℝ) (j : Fin 6) : ‖slot t j‖ = 1 := norm_dir _

private theorem slot_shift (t : ℝ) (j k : Fin 6) :
    slot t (j+k) = dir (t + (j.val:ℝ) + (k.val:ℝ)) := by
  unfold slot
  rw [Fin.val_add]
  by_cases h : j.val + k.val < 6
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add, add_assoc]
  · have wrap : (j.val+k.val)%6 + 6 = j.val+k.val := by have := j.isLt; have := k.isLt; omega
    have hr : (((j.val+k.val)%6 : ℕ):ℝ) + 6 = (j.val:ℝ) + (k.val:ℝ) := by exact_mod_cast wrap
    rw [add_assoc, ← hr, ← add_assoc, dir_add_six]

/-- The slot three places away really is the opposite unit vector,
including when the slot index wraps modulo six. -/
theorem slot_opposite (t : ℝ) (j : Fin 6) : slot t (j+3) = -slot t j := by
  simpa only [show (((3:Fin 6).val):ℝ) = 3 by norm_num, dir_add_three, slot] using slot_shift t j 3

/-- Six simultaneous stable tests form a dense set of starting angles. -/
theorem dense_stable_slots {F : Hue → Set ℂ} (hF : IsFiveCover F) (x : ℂ) :
    Dense {t : ℝ | ∀ j : Fin 6, t + (j.val:ℝ) ∈ stable F x} := by
  let A (j : Fin 6) := (fun t : ℝ => t + (j.val:ℝ)) ⁻¹' stable F x
  have h : Dense (⋂ j, A j) := dense_iInter_of_isOpen
    (fun j => (open_stable F x).preimage (continuous_add_const (j.val:ℝ)))
    (fun j => (dense_stable hF x).preimage (isOpenMap_add_right (j.val:ℝ)))
  exact h.mono fun _ ht j => mem_iInter.mp ht j

variable {F : Hue → Set ℂ} {x : ℂ}

/-- At a fivefold point a stable slot has exactly two incident labels.
A singleton is interior, and three stable labels would give a triple arc. -/
theorem labels_card_of_stable (hF : IsFiveCover F) (hx : ∀ i, x ∈ F i)
    {t : ℝ} (ht : t ∈ stable F x) : (labels F (x+dir t)).card = 2 := by
  classical
  obtain ⟨a,ha⟩ := hF.2.1 (x+dir t)
  obtain ⟨b,hb,hba⟩ : ∃ b, x+dir t ∈ F b ∧ b ≠ a := by
    by_contra! h
    exact hF.2.2 a _ (unique_interior hF h) x (hx a) (by simp [dist_eq_norm])
  refine Finset.card_eq_two.mpr ⟨a,b,hba.symm,?_⟩
  ext i
  simp only [mem_labels, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    by_contra! h
    exact noTripleArcAt hF x t i a b h.1 h.2 hba.symm
      (arc_of_stable ht hi) (arc_of_stable ht ha) (arc_of_stable ht hb)
  · rintro (rfl | rfl) <;> assumption

/-- The word really records all and only the closed labels at each slot. -/
def word (F : Hue → Set ℂ) (x : ℂ) (t : ℝ) (j : Fin 6) : Finset Hue :=
  labels F (x + slot t j)

/-- Stable adjacent slots have disjoint palettes by transverse arc exclusion. -/
theorem word_adj (hF : IsFiveCover F) {t : ℝ} (j : Fin 6)
    (ht : t + (j.val:ℝ) ∈ stable F x) : Disjoint (word F x t j) (word F x t (j+1)) := by
  refine Finset.disjoint_left.mpr fun {i} hi hi' => ?_
  have hn := arc_not_adj hF (arc_of_stable ht (mem_labels.mp hi))
  apply hn
  change x + dir (t + (j.val:ℝ) + 1) ∈ F i
  simpa only [slot_shift, show (((1:Fin 6).val):ℝ) = 1 by norm_num] using mem_labels.mp hi'

/-- Geometric realization of the six two-sets with the neighboring disjointness
required by `FiveHex`. -/
theorem dense_pair_words (hF : IsFiveCover F) (hx : ∀ i, x ∈ F i) :
    Dense {t : ℝ | (∀ j, (word F x t j).card = 2) ∧
      (∀ j, Disjoint (word F x t j) (word F x t (j+1)))} := by
  apply (dense_stable_slots hF x).mono
  intro t ht
  exact ⟨fun j => labels_card_of_stable hF hx (ht j), fun j => word_adj hF j (ht j)⟩

private theorem only_of_labels_pair {y : ℂ} {a b : Hue} (h : labels F y = {a,b}) :
    y ∈ only F {a,b} := by
  intro i hi
  have hmem := (mem_labels.mpr hi : i ∈ labels F y)
  rw [h] at hmem
  change i = a ∨ i = b
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Every pair marked by this geometric word is an actual weak edge. -/
theorem weak_of_word_pair (hx : ∀ i, x ∈ F i) {t : ℝ} {j : Fin 6} {a b : Hue}
    (hab : a ≠ b) (h : word F x t j = {a,b}) : Weak F x a b :=
  ⟨hab, hx a, hx b, x+slot t j, by simp [dist_eq_norm], only_of_labels_pair h⟩

/-- A weak pair admits an equal-projection comparison whose axis is not
parallel to a prescribed nonzero vector: its set of witness angles is open. -/
theorem skew_compare_of_weak (hF : IsFiveCover F) {a b : Hue} (hw : Weak F x a b)
    {n : ℂ} (hn : n ≠ 0) : ∃ t ∈ pair F x a b, det (dir t) n ≠ 0 ∧
      Compare (F a) (F b) x (dir t) := by
  obtain ⟨t,htn,ht⟩ := (dense_skew hn).exists_mem_open (open_pair hF _ _ _) (pair_nonempty hw)
  exact ⟨t,ht,htn,compare_of_only hF (norm_dir t) ht⟩

/-- A two-label unit target excludes both of its labels along the central
punctured normal fiber (i.e. the line through `x` perpendicular to `n`). -/
theorem exclude_on_tangent (hF : IsFiveCover F) (hx : ∀ i, x ∈ F i)
    {n : ℂ} (hn : ‖n‖ = 1) (hp : (labels F (x+n)).card = 2) :
    ∀ᶠ z in 𝓝 x, z ≠ x → dot n (z-x) = 0 → ∀ i ∈ labels F (x+n), z ∉ F i := by
  classical
  obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp hp
  have hc := compare_of_only hF hn (only_of_labels_pair hab)
  filter_upwards [hc.zero_fiber (hx a) (hx b)] with z hz hne hdot i hi
  rw [hab] at hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact (hz hne hdot).1
  · obtain rfl := Finset.mem_singleton.mp hi
    exact (hz hne hdot).2

/-- If a punctured line near `x` sees only `e`, then `e` cannot have a weak
partner. A skew comparison would give both opposite rays pure with the same
ordering of the two supports, contradicting accumulation of the other support. -/
theorem isolated_of_tangent (hF : IsFiveCover F) {n : ℂ} (hn : n ≠ 0) {e : Hue}
    (ht : ∀ᶠ z in 𝓝 x, z ≠ x → dot n (z-x) = 0 → ∀ i, z ∈ F i → i=e) :
    ∀ b, ¬Weak F x e b := by
  intro b hw
  obtain ⟨t,_,hsk,hc⟩ := skew_compare_of_weak hF hw hn
  have pure_ray {v : ℂ} (hv : v ≠ 0) (horth : dot n v = 0) : Pure (F e) (F b) x v := by
    have he := ((tendsto_ray x v).eventually ht).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    filter_upwards [he, self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with r hz hr
    have hone := hz (ray_ne hv (ne_of_gt hr)) (by simp only [ray,add_sub_cancel_left,dot_smul,horth,mul_zero])
    obtain ⟨i,hi⟩ := hF.2.1 (ray x v r)
    exact ⟨(hone i hi) ▸ hi, fun h => hw.1 (hone b h).symm⟩
  have hv := mul_ne_zero hn I_ne_zero
  have hb : x ∈ closure (interior (F b)) := by rw [hF.1]; exact hw.2.2.1
  apply hc.not_both_rays (v:=n*I) (by simpa only [dot_perp_det,neg_ne_zero] using hsk)
    hw.2.1 hb (closed_phase hF b) (pure_ray hv (dot_perp n))
  exact pure_ray (neg_ne_zero.mpr hv) (by rw [dot_neg_right, dot_perp, neg_zero])

/-- Opposite disjoint pairs exclude their four hues on the same punctured
line through `x`. Its sole possible hue is exactly the missing fifth label.
This line statement suffices; no quantitative open-cone estimate is needed. -/
theorem fifth_on_tangent (hF : IsFiveCover F) (hx : ∀ i, x ∈ F i)
    {n : ℂ} (hn : ‖n‖ = 1) (hp : (labels F (x+n)).card = 2)
    (hm : (labels F (x-n)).card = 2) (hd : Disjoint (labels F (x+n)) (labels F (x-n))) :
    ∃ e : Hue, (labels F (x+n) ∪ labels F (x-n))ᶜ = {e} ∧
      ∀ᶠ z in 𝓝 x, z ≠ x → dot n (z-x) = 0 → ∀ i, z ∈ F i → i=e := by
  classical
  let U := labels F (x+n) ∪ labels F (x-n)
  have hU : Uᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hd, hp, hm]; rfl
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp hU
  refine ⟨e,he,?_⟩
  have hPlus := exclude_on_tangent hF hx hn hp
  have hMinus := exclude_on_tangent hF hx (n:= -n) (by simpa using hn)
    (by simpa only [sub_eq_add_neg] using hm)
  filter_upwards [hPlus,hMinus] with z hzPlus hzMinus hne hz i hi
  have hout : i ∉ U := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hzPlus hne hz i h hi
    · exact hzMinus hne (by rw [dot_neg_left, hz, neg_zero]) i (by simpa only [sub_eq_add_neg] using h) hi
  have hmem := Finset.mem_compl.mpr hout
  rw [he] at hmem
  exact Finset.mem_singleton.mp hmem

/-- Disjoint two-label palettes at antipodal unit sites force an isolated
vertex of the weak graph at a fivefold point. Stability is not required. -/
theorem isolated_of_disjoint_antipodes (hF : IsFiveCover F) (hx : ∀ i, x ∈ F i)
    {n : ℂ} (hn : ‖n‖ = 1) (hp : (labels F (x+n)).card = 2)
    (hm : (labels F (x-n)).card = 2) (hd : Disjoint (labels F (x+n)) (labels F (x-n))) :
    ∃ e, ∀ b, ¬Weak F x e b := by
  obtain ⟨e,_,he⟩ := fifth_on_tangent hF hx hn hp hm hd
  exact ⟨e, isolated_of_tangent hF (norm_ne_zero_iff.mp (hn ▸ one_ne_zero)) he⟩

end
end HNSix.FiveGeom

namespace HNSix

/-- At an all-five point of a regular closed five-cover, either some hue
has no weak partner, or the weak graph contains a spanning `K₂,₃`.
Neither the absence of a triple continuum nor any pole separation is assumed. -/
theorem fivefold_weak_graph {F : Hue → Set ℂ} (hF : IsFiveCover F) {x : ℂ} (hx : ∀ i, x ∈ F i) :
    (∃ e, ∀ b, ¬ Weak F x e b) ∨
    ∃ H : Finset Hue, H.card = 2 ∧ ∀ a ∈ H, ∀ b : Hue, b ∉ H → Weak F x a b := by
  classical
  obtain ⟨t,hs,ha⟩ := (FiveGeom.dense_pair_words hF hx).nonempty
  let v := FiveGeom.word F x t
  by_cases hop : ∀ j : Fin 6, ¬Disjoint (v j) (v (j+3))
  · right
    obtain ⟨H,hsz,hH⟩ := FiveHex.contains_biclique v hs ha hop
    refine ⟨H,hsz,?_⟩
    intro a ha b hb
    obtain ⟨j,hj⟩ := hH a ha b hb
    exact FiveGeom.weak_of_word_pair hx (fun e => hb (e ▸ ha)) hj
  · left
    push Not at hop
    obtain ⟨j,hj⟩ := hop
    have hm := hs (j+3)
    change (FiveGeom.labels F (x + FiveGeom.slot t (j+3))).card = 2 at hm
    change Disjoint (FiveGeom.labels F (x + FiveGeom.slot t j))
      (FiveGeom.labels F (x + FiveGeom.slot t (j+3))) at hj
    rw [FiveGeom.slot_opposite, ← sub_eq_add_neg] at hm hj
    exact FiveGeom.isolated_of_disjoint_antipodes hF hx (FiveGeom.norm_slot _ _) (hs j) hm hj

end HNSix
