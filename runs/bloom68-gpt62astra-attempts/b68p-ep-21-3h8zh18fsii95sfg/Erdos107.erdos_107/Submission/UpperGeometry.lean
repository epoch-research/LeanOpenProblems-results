import Submission.UpperChains

/-!
# From determinant signs to convex independence

At a vertex of a cup, every slope from the left is smaller than every slope to the
right. Any slope strictly separating those two finite sets gives a strict supporting
functional. The argument uses arbitrary linear coordinates and also works at endpoints.
-/

open EuclideanGeometry Erdos107.Lower

namespace Erdos107.Upper

variable {α : Type*}

/-- `f` has a strict minimum at `p` among the vertices in `s`. -/
def Exposes (s : Finset α) (p : α) (f : α → ℝ) : Prop := ∀ q ∈ s, q ≠ p → f p < f q

/-- Height above a line of slope `m`, up to an additive constant. -/
abbrev tilt (x y : α → ℝ) (m : ℝ) (p : α) := y p - m * x p

/-- A strict support slope at *any* vertex of a rising chain. -/
theorem Rising.support {x y : α → ℝ} {s : Finset α} (h : Rising x y s) (hx : Set.InjOn x s)
    {p : α} (hp : p ∈ s) : ∃ m, Exposes s p (tilt x y m) := by
  classical
  let L := (s.filter fun q => x q < x p).image (fun q => secant x y q p)
  let R := (s.filter fun q => x p < x q).image (secant x y p)
  obtain ⟨m, hmL, hmR⟩ := L.exists_between' R (by
    intro u hu v hv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hq, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hr
    exact h hq hp hr hqp hpr)
  refine ⟨m, ?_⟩
  intro q hq hne
  rcases lt_or_gt_of_ne (fun e => hne (hx hq hp e) : x q ≠ x p) with lt | gt
  · have hs := hmL _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, lt⟩))
    have hmul := (div_lt_iff₀ (sub_pos.mpr lt)).mp hs
    unfold tilt
    linarith only [hmul]
  · have hs := hmR _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq, gt⟩))
    have hmul := (lt_div_iff₀ (sub_pos.mpr gt)).mp hs
    unfold tilt
    linarith only [hmul]

/-- Convert a strict supporting functional to the convex-hull exclusion in `ConvexIndep`. -/
theorem notMem_convexHull_of_exposes {s : Finset ℝ²} {p : ℝ²} {f : ℝ² →ₗ[ℝ] ℝ}
    (h : Exposes s p f) : p ∉ convexHull ℝ ((s : Set ℝ²) \ {p}) := by
  intro hbad
  have sub : (s : Set ℝ²) \ {p} ⊆ {q | f p < f q} := fun q hq => h q hq.1 hq.2
  have hlt : f p < f p := convexHull_min sub (convex_halfSpace_gt f.isLinear (f p)) hbad
  exact hlt.false

private lemma notMem_of_support {x y : ℝ² →ₗ[ℝ] ℝ} {s : Finset ℝ²} {p : ℝ²}
    (h : ∃ m, Exposes s p (tilt x y m)) : p ∉ convexHull ℝ ((s : Set ℝ²) \ {p}) := by
  obtain ⟨m, hm⟩ := h
  exact notMem_convexHull_of_exposes (f := y - m • x) hm

/-- The coordinates need only be linear, with `x` injective on the selected labels. -/
theorem convexIndep_of_rising {x y : ℝ² →ₗ[ℝ] ℝ} {s : Finset ℝ²} (hx : Set.InjOn x s)
    (h : Rising x y s) : ConvexIndep (s : Set ℝ²) :=
  fun _ hp => notMem_of_support (h.support hx hp)

noncomputable abbrev coord (i : Fin 2) : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 _ i

theorem convexIndep_of_cup {s : Finset ℝ²} (hx : Set.InjOn X s) (h : Cup s) :
    ConvexIndep (s : Set ℝ²) :=
  convexIndep_of_rising (x := coord 0) (y := coord 1) hx (cup_iff_rising.mp h)

theorem convexIndep_of_cap {s : Finset ℝ²} (hx : Set.InjOn X s) (h : Cap s) :
    ConvexIndep (s : Set ℝ²) :=
  convexIndep_of_rising (x := coord 0) (y := -coord 1) hx (cap_iff_rising.mp h)

/-- `l,r` are the shared extreme vertices, with every other vertex strictly between them. -/
structure Ends (x : α → ℝ) (s : Finset α) (l r : α) : Prop where
  left_mem : l ∈ s
  right_mem : r ∈ s
  interior : ∀ q ∈ s, q ≠ l → q ≠ r → x l < x q ∧ x q < x r

/-- In a falling chain, the tilted height at any interior vertex is strictly above
any common lower bound for the two endpoint heights. -/
private lemma lt_tilt_middle {x y : α → ℝ} {l q r : α} {m c : ℝ}
    (hlq : x l < x q) (hqr : x q < x r) (hfall : secant x y q r < secant x y l q)
    (hl : c ≤ tilt x y m l) (hr : c ≤ tilt x y m r) : c < tilt x y m q := by
  by_contra! h
  unfold tilt at hl hr h
  have h₁ : secant x y l q ≤ m := (div_le_iff₀ (sub_pos.mpr hlq)).mpr (by linarith only [hl, h])
  have h₂ : m ≤ secant x y q r := (le_div_iff₀ (sub_pos.mpr hqr)).mpr (by linarith only [hr, h])
  exact hfall.not_ge (h₁.trans h₂)

/-- A support at a cup vertex still exposes it after adjoining a cap with the same
endpoints. No hypotheses on mixed triples are needed. -/
theorem Rising.support_union [DecidableEq α] {x y : α → ℝ} {s t : Finset α} {l r p : α}
    (hs : Rising x y s) (ht : Rising x (-y) t) (hx : Set.InjOn x s)
    (hl : l ∈ s) (hr : r ∈ s) (he : Ends x t l r) (hp : p ∈ s) :
    ∃ m, Exposes (s ∪ t) p (tilt x y m) := by
  classical
  obtain ⟨m, hm⟩ := hs.support hx hp
  have weak (q : α) (hq : q ∈ s) : tilt x y m p ≤ tilt x y m q := by
    rcases eq_or_ne q p with rfl | hne
    · exact le_rfl
    · exact (hm q hq hne).le
  refine ⟨m, ?_⟩
  intro q hq hne
  rcases Finset.mem_union.mp hq with hq | hq
  · exact hm q hq hne
  · rcases eq_or_ne q l with rfl | hql
    · exact hm _ hl hne
    rcases eq_or_ne q r with rfl | hqr
    · exact hm _ hr hne
    obtain ⟨h₁, h₂⟩ := he.interior q hq hql hqr
    apply lt_tilt_middle h₁ h₂ _ (weak l hl) (weak r hr)
    simpa only [secant_neg_height, neg_lt_neg_iff] using ht he.left_mem hq he.right_mem h₁ h₂

/-- A common-endpoint cup and cap form a convex-independent union. Even distinct
interior vertices in different chains may have the same `x` coordinate. -/
theorem convexIndep_cup_union_cap {s t : Finset ℝ²} {l r : ℝ²} (hs : Cup s) (ht : Cap t)
    (hxs : Set.InjOn X s) (hxt : Set.InjOn X t) (hes : Ends X s l r) (het : Ends X t l r) :
    ConvexIndep ((s ∪ t : Finset ℝ²) : Set ℝ²) := by
  have up := cup_iff_rising.mp hs
  have down := cap_iff_rising.mp ht
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact notMem_of_support (x := coord 0) (y := coord 1)
      (up.support_union down hxs hes.left_mem hes.right_mem het hp)
  · rw [Finset.union_comm]
    exact notMem_of_support (x := coord 0) (y := -coord 1)
      (down.support_union (by simpa only [neg_neg] using up) hxt het.left_mem het.right_mem hes hp)

/-- A cup and a cap spanning the same endpoints have no other common vertex. -/
theorem cup_inter_cap {s t : Finset ℝ²} {l r : ℝ²} (hs : Cup s) (ht : Cap t)
    (hes : Ends X s l r) (het : Ends X t l r) : s ∩ t = {l, r} := by
  ext q
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hqs, hqt⟩
    by_contra! h
    obtain ⟨hlq, hqr⟩ := hes.interior q hqs h.1 h.2
    exact (hs hes.left_mem hqs hes.right_mem hlq hqr).asymm (ht het.left_mem hqt het.right_mem hlq hqr)
  · rintro (rfl | rfl)
    · exact ⟨hes.left_mem, het.left_mem⟩
    · exact ⟨hes.right_mem, het.right_mem⟩

/-- Read off the exact polygon size from two common-endpoint chain certificates. -/
theorem hasConvexNGon_of_cup_cap {s t : Finset ℝ²} {pts : Set ℝ²} {l r : ℝ²}
    (hs : Cup s) (ht : Cap t) (hxs : Set.InjOn X s) (hxt : Set.InjOn X t)
    (hes : Ends X s l r) (het : Ends X t l r) (hlr : l ≠ r)
    (hsP : ↑s ⊆ pts) (htP : ↑t ⊆ pts) : HasConvexNGon (s.card + t.card - 2) pts := by
  refine ⟨s ∪ t, ?_, ?_, convexIndep_cup_union_cap hs ht hxs hxt hes het⟩
  · have hc := Finset.card_union_add_card_inter s t
    rw [cup_inter_cap hs ht hes het, Finset.card_pair hlr] at hc
    omega
  · rw [Finset.coe_union]; exact Set.union_subset hsP htP

end Erdos107.Upper
