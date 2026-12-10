import Submission.HNTop.TriangleClean

/-! # What a genuine closed colour arc forces on the tangent line

The fixed midpoint of the arc is *not* a unit neighbour of a nonzero point
on the tangent line. Two fixed arc endpoints strictly straddle unit distance;
the directed-lune argument works for both signs and for ambient closures.
-/

namespace HNTop.Sectors
open Set Filter HNTop.Triangle
open scoped Topology

/-- Germ in the pullback of the *ambient closure*. The offset tends to zero. -/
def Germ (O : Fin 5 → Set ℂ) (z : ℂ) (i : Fin 5) (t : ℝ) : Prop :=
  ∀ᶠ h in 𝓝 (0 : ℝ), z + dir (t+h) ∈ closure (O i)

/-- Projective set of angular germs of a pair. The two colours must occur
on an arc at the *same* endpoint, not one on each side of the root. -/
def PairDir (O : Fin 5 → Set ℂ) (z : ℂ) (a b : Fin 5) : Set ℝ := {t |
  (Germ O z a t ∧ Germ O z b t) ∨ (Germ O z a (t+Real.pi) ∧ Germ O z b (t+Real.pi))}

@[simp] theorem dir_add_pi (t : ℝ) : dir (t+Real.pi) = -dir t := by
  apply Complex.ext <;> simp [Real.cos_add, Real.sin_add]

private theorem germ_two {O : Fin 5 → Set ℂ} {z : ℂ} {i : Fin 5} (t : ℝ) :
    Germ O z i (t+Real.pi+Real.pi) ↔ Germ O z i t := by
  simp only [Germ, show ∀ h : ℝ, t+Real.pi+Real.pi+h=t+h+Real.pi+Real.pi by intro; ring,
    dir_add_pi, neg_neg]

theorem pairDir_periodic (O : Fin 5 → Set ℂ) (z : ℂ) (a b : Fin 5) :
    Function.Periodic (· ∈ PairDir O z a b) Real.pi := by
  intro t; apply propext
  change (_ ∨ _) ↔ (_ ∨ _)
  simp only [germ_two]; exact or_comm

/-- `r` is a *signed* tangent displacement relative to angular direction `t`. -/
noncomputable def ray (z : ℂ) (t r : ℝ) : ℂ := z + (r:ℂ)*Complex.I*dir t

@[fun_prop] theorem continuous_ray (z : ℂ) (t : ℝ) : Continuous (ray z t) := by
  unfold ray; fun_prop
@[simp] theorem ray_zero (z : ℂ) (t : ℝ) : ray z t 0 = z := by simp [ray]
@[simp] theorem ray_add_pi (z : ℂ) (t r : ℝ) : ray z (t+Real.pi) r = ray z t (-r) := by
  simp [ray]

/-- The sign of the first-order term is the side of the oriented line. -/
theorem dist_ray_sq (z : ℂ) (t r s : ℝ) :
    dist (ray z t r) (z+dir s) ^ 2 = 1+r^2-2*r*Real.sin (s-t) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [ray, add_sub_add_left_eq_sub, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    dir_re, dir_im, Real.sin_sub]
  linear_combination (r^2) * Real.sin_sq_add_cos_sq t + Real.sin_sq_add_cos_sq s

/-- The open directed lune actually avoids the *closed* colour if its defining
points are joined in the closed colour. -/
theorem closed_lune {U K : Set ℂ} (ho : IsOpen U) (hp : ∀ x ∈ U, ∀ y ∈ U, dist x y ≠ 1)
    (hK : K ⊆ closure U) (hc : IsPreconnected K) {p q w : ℂ}
    (h1 : p ∈ K) (h2 : q ∈ K) (h : w ∈ directedLune p q) : w ∉ closure U := by
  intro hw
  obtain ⟨w',hl,hu⟩ := mem_closure_iff.mp hw _ (isOpen_directedLune p q) h
  exact notMem_color_of_directedLune ho hp hK hc h1 h2 hl hu

/-- A full short punctured tangent line excludes the colour, even if the
original open colour does not meet the circle itself at all. -/
theorem tangent_excludes {O : Fin 5 → Set ℂ} {z : ℂ} {i : Fin 5} {t : ℝ}
    (ho : IsOpen (O i)) (hp : ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1) (hg : Germ O z i t) :
    ∀ᶠ r in 𝓝 (0 : ℝ), r ≠ 0 → ray z t r ∉ closure (O i) := by
  obtain ⟨l,u,hI,hsub⟩ := hg.exists_Ioo_subset
  obtain ⟨h,h0,hu⟩ := exists_between (lt_min (neg_pos.mpr hI.1) (lt_min hI.2 Real.pi_pos))
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 ((lt_min_iff.mp (lt_min_iff.mp hu).2).2)
  let K := (fun k : ℝ ↦ z+dir (t+k)) '' Ioo l u
  have hk : K ⊆ closure (O i) := image_subset_iff.mpr hsub
  have hc : IsPreconnected K := isPreconnected_Ioo.image _ (by fun_prop)
  have hpK : z+dir (t+h) ∈ K := mem_image_of_mem _ ⟨hI.1.trans h0,(lt_min_iff.mp (lt_min_iff.mp hu).2).1⟩
  have hmK : z+dir (t+(-h)) ∈ K := mem_image_of_mem _ ⟨by linarith [(lt_min_iff.mp hu).1], by linarith [hI.2]⟩
  filter_upwards [Ioo_mem_nhds (show -(2*Real.sin h)<0 by linarith) (show 0<2*Real.sin h by linarith)] with r hr hr0
  have ep := dist_ray_sq z t r (t+h)
  have em := dist_ray_sq z t r (t+(-h))
  simp only [add_sub_cancel_left, Real.sin_neg] at ep em
  have dp := dist_nonneg (x := ray z t r) (y := z+dir (t+h))
  have dm := dist_nonneg (x := ray z t r) (y := z+dir (t+(-h)))
  rcases lt_or_gt_of_ne hr0 with hrn|hrp
  · apply closed_lune ho hp hk hc hmK hpK
    constructor
    · nlinarith [mul_neg_of_neg_of_pos hrn (show 0<r+2*Real.sin h by linarith [hr.1])]
    · nlinarith [mul_pos_of_neg_of_neg hrn (show r-2*Real.sin h<0 by linarith)]
  · apply closed_lune ho hp hk hc hpK hmK
    constructor
    · nlinarith [mul_neg_of_pos_of_neg hrp (show r-2*Real.sin h<0 by linarith [hr.2])]
    · nlinarith [mul_pos hrp (show 0<r+2*Real.sin h by linarith)]

theorem projective_tangent_excludes {O : Fin 5 → Set ℂ} {z : ℂ} {a b : Fin 5} {t : ℝ}
    (ho : ∀ i, IsOpen (O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    (hg : t ∈ PairDir O z a b) : ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 →
      a ∉ pal O (ray z t r) ∧ b ∉ pal O (ray z t r) := by
  rcases hg with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · filter_upwards [tangent_excludes (ho _) (hp _) ha, tangent_excludes (ho _) (hp _) hb]
      with r h1 h2 hr using ⟨h1 hr,h2 hr⟩
  · have ht : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0:ℝ))
    filter_upwards [ht.eventually (tangent_excludes (ho _) (hp _) ha),
      ht.eventually (tangent_excludes (ho _) (hp _) hb)] with r h1 h2 hr
    exact ⟨by simpa [pal] using h1 (neg_ne_zero.mpr hr), by simpa [pal] using h2 (neg_ne_zero.mpr hr)⟩

/-- The *singleton ambient palette* is fixed on this entire positive ray germ. -/
def MonoRay (O : Fin 5 → Set ℂ) (z : ℂ) (t : ℝ) (i : Fin 5) : Prop :=
  ∃ R > (0:ℝ), ∀ r ∈ Ioo 0 R, pal O (ray z t r) = {i}

/-- A nonedge excludes clean doubles in a genuine ambient neighborhood. With
the local cap this gives disjoint closed traces of `c,d` on the positive ray. -/
theorem monoRay_of_pairDir {O : Fin 5 → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : Dense (⋃ i, O i)) (hp : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1)
    {z : ℂ} {a b c d : Fin 5} (cap : pal O z ⊆ ({a,b}:Set _) ∪ {c,d}) (hne : c ≠ d)
    (hn : ¬(planeLink O z).Adj c d) {t : ℝ} (hg : t ∈ PairDir O z a b) :
    ∃ i ∈ ({c,d} : Set _), MonoRay O z t i := by
  have hnot : z ∉ closure {x | planePair O c d x} := fun h ↦ hn ⟨hne,h⟩
  have ht : Tendsto (ray z t) (𝓝 0) (𝓝 z) := by simpa using (continuous_ray z t).tendsto 0
  have H : ∀ᶠ r in 𝓝 (0:ℝ), 0 < r → pal O (ray z t r) ⊆ {c,d} ∧
      ¬(c ∈ pal O (ray z t r) ∧ d ∈ pal O (ray z t r)) := by
    filter_upwards [ht.eventually (near_pal O z), ht.eventually (isClosed_closure.isOpen_compl.mem_nhds hnot),
      projective_tangent_excludes ho hp hg] with r hcap hc hab hr
    have h : pal O (ray z t r) ⊆ {c,d} := by
      intro i hi
      rcases cap (hcap hi) with (rfl|rfl)|h
      · exact ((hab hr.ne').1 hi).elim
      · exact ((hab hr.ne').2 hi).elim
      · exact h
    exact ⟨h,fun ⟨h1,h2⟩ ↦ hc (subset_closure (show planePair O c d (ray z t r) from ⟨h1,h2,fun _ hi ↦ h hi⟩))⟩
  obtain ⟨l,R,hI,h⟩ := H.exists_Ioo_subset
  let J := Ioo 0 R
  let f := ray z t
  have HJ {r : ℝ} (hr : r ∈ J) := h (show r ∈ Ioo l R from ⟨hI.1.trans hr.1,hr.2⟩) hr.1
  have cover : J ⊆ (f ⁻¹' closure (O c)) ∪ f ⁻¹' closure (O d) := by
    intro r hr
    obtain ⟨i,hi⟩ := has_label O hd (f r)
    rcases (HJ hr).1 hi with rfl|rfl
    · exact Or.inl hi
    · exact Or.inr hi
  have sep : J ∩ ((f ⁻¹' closure (O c)) ∩ f ⁻¹' closure (O d)) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h ↦ (HJ h.1).2 h.2
  have mono := (isPreconnected_iff_subset_of_disjoint_closed (s := J)).mp isPreconnected_Ioo _ _
    (isClosed_closure.preimage (continuous_ray z t)) (isClosed_closure.preimage (continuous_ray z t)) cover sep
  rcases mono with hc|he
  · refine ⟨c, Or.inl rfl, R, hI.2, fun r hr ↦ ?_⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr (show c ∈ pal O (ray z t r) from hc hr))
    intro i hi; rcases (HJ hr).1 hi with rfl|rfl
    · rfl
    · exact ((HJ hr).2 ⟨hc hr,hi⟩).elim
  · refine ⟨d, Or.inr rfl, R, hI.2, fun r hr ↦ ?_⟩
    apply Subset.antisymm _ (singleton_subset_iff.mpr (show d ∈ pal O (ray z t r) from he hr))
    intro i hi; rcases (HJ hr).1 hi with rfl|rfl
    · exact ((HJ hr).2 ⟨hi,he hr⟩).elim
    · rfl

/-- A singleton ambient palette puts the point in the interior of that closed
support, by upper semicontinuity and the finite cover. -/
theorem singleton_interior {O : Fin 5 → Set ℂ} (hd : Dense (⋃ i, O i)) {x : ℂ} {i : Fin 5}
    (hs : pal O x = {i}) : x ∈ interior (closure (O i)) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [near_pal O x] with y hy
  obtain ⟨j,hj⟩ := has_label O hd y
  have h : j ∈ ({i} : Set _) := hs ▸ hy hj
  exact (show j=i from h) ▸ hj

/-- For a regular open colour the monochromatic ray germ consists of points
of the literal open colour. This refinement is not used for nonalternation. -/
theorem MonoRay.open_color {O : Fin 5 → Set ℂ} (hd : Dense (⋃ i, O i)) {z : ℂ} {t : ℝ} {i : Fin 5}
    (hr : interior (closure (O i)) ⊆ O i) (hm : MonoRay O z t i) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioo 0 R, ray z t r ∈ O i := by
  obtain ⟨R,hR,h⟩ := hm
  exact ⟨R,hR,fun r ht ↦ hr (singleton_interior hd (h r ht))⟩

#print axioms tangent_excludes
#print axioms monoRay_of_pairDir
end HNTop.Sectors
