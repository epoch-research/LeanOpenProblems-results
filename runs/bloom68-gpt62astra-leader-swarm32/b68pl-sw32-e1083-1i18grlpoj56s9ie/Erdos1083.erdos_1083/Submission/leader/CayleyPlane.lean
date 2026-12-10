import Mathlib

/-! # Cayley motion lines in the Euclidean plane

We use physical complex coordinates and three real coordinates `(t,h.re,h.im)`
for the motion sending `a` to `(1+i t)/(1-i t)*a+h/(1-i t)`.  Thus each
label `(a,b)` of source and target defines an affine motion-line.
-/

namespace Erdos1083.CayleyPlane

noncomputable section

abbrev Motion := Fin 3 → ℝ

/-- Isometric coordinates for the actual Euclidean metric, not the sup metric. -/
abbrev phys : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

def denom (t : ℝ) : ℂ := ⟨1,-t⟩
def numer (t : ℝ) : ℂ := ⟨1,t⟩

def rot (t : ℝ) : ℂ := numer t / denom t

@[simp] theorem denom_ne (t : ℝ) : denom t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [denom] at e

@[simp] theorem numer_ne (t : ℝ) : numer t ≠ 0 := by
  intro h
  have e := congrArg Complex.re h
  norm_num [numer] at e

@[simp] theorem rot_ne_zero (t : ℝ) : rot t ≠ 0 := div_ne_zero (numer_ne _) (denom_ne _)

@[simp] theorem norm_rot (t : ℝ) : ‖rot t‖ = 1 := by
  rw [rot, norm_div]
  have h : numer t = star (denom t) := by apply Complex.ext <;> simp [denom, numer]
  rw [h, norm_star, div_self (norm_ne_zero_iff.mpr (denom_ne t))]

theorem rot_injective : Function.Injective rot := by
  intro t s eq
  obtain h := (div_eq_div_iff (denom_ne t) (denom_ne s)).mp eq
  have hi := congrArg Complex.im h
  simp [denom, numer, Complex.mul_im] at hi
  linarith

theorem one_add_rot_ne (t : ℝ) : 1 + rot t ≠ 0 := by
  intro e
  have h : rot t = -1 := by linear_combination e
  have h' := (div_eq_iff (denom_ne t)).mp h
  have hr := congrArg Complex.re h'
  norm_num [numer, denom] at hr

theorem exists_rot {u : ℂ} (hu : ‖u‖ = 1) (hn : u ≠ -1) : ∃ t : ℝ, rot t = u := by
  have he := Complex.sq_norm u
  rw [hu, one_pow, Complex.normSq_apply] at he
  have hd : 1 + u.re ≠ 0 := by
    intro e
    have hi : u.im = 0 := by nlinarith [sq_nonneg u.im]
    apply hn; apply Complex.ext <;> simp [hi]; linarith
  refine ⟨u.im / (1 + u.re), (div_eq_iff (denom_ne _)).2 ?_⟩
  apply Complex.ext
  · simp [numer, denom, Complex.mul_re]
    field_simp
    linarith
  · simp [numer, denom, Complex.mul_im]
    field_simp
    ring

def pack (t : ℝ) (h : ℂ) : Motion := ![t,h.re,h.im]

def coeff (g : Motion) : ℂ := ⟨g 1, g 2⟩

@[simp] theorem pack_time (t : ℝ) (h : ℂ) : pack t h 0 = t := rfl
@[simp] theorem coeff_pack (t : ℝ) (h : ℂ) : coeff (pack t h) = h := rfl

theorem motion_ext {g h : Motion} (ht : g 0 = h 0) (hc : coeff g = coeff h) : g = h := by
  have h1 := congrArg Complex.re hc
  have h2 := congrArg Complex.im hc
  ext i
  fin_cases i
  exacts [ht, h1, h2]

def move (g : Motion) (a : ℂ) : ℂ := rot (g 0) * a + coeff g / denom (g 0)

theorem move_sub (g : Motion) (a c : ℂ) : move g a - move g c = rot (g 0) * (a - c) := by
  dsimp [move]; ring

theorem move_isometry (g : Motion) : Isometry (move g) := by
  apply Isometry.of_dist_eq
  intro a c
  simp [dist_eq_norm, move_sub]

theorem move_injective (g : Motion) : Function.Injective (move g) := (move_isometry g).injective

/-- Base point of the line in motion coordinates for a given label. -/
def base (a b : ℂ) : Motion := pack 0 (b - a)
/-- Its direction, with first coordinate always equal to `1`. -/
def dir (a b : ℂ) : Motion := ![1,(a+b).im,-(a+b).re]
/-- Polynomial-wall compatible parameterization: base plus scalar times direction. -/
def pt (a b : ℂ) (t : ℝ) : Motion := fun j => base a b j + t * dir a b j

theorem pt_time (a b : ℂ) (t : ℝ) : pt a b t 0 = t := by simp [pt,base,dir]

theorem coeff_pt (a b : ℂ) (t : ℝ) : coeff (pt a b t) = b * denom t - a * numer t := by
  apply Complex.ext <;> simp [coeff,pt,base,dir,pack,denom,numer,Complex.mul_re,Complex.mul_im] <;> ring

def On (g : Motion) (a b : ℂ) : Prop := ∃ t, pt a b t = g

theorem on_iff (g : Motion) (a b : ℂ) : On g a b ↔ move g a = b := by
  constructor
  · rintro ⟨t,rfl⟩
    simp only [move, pt_time, coeff_pt, rot]
    field_simp
    ring
  · intro h
    refine ⟨g 0, motion_ext (pt_time _ _ _) ?_⟩
    rw [coeff_pt]
    simp only [move, rot] at h
    field_simp at h
    linear_combination -h

theorem pt_move (g : Motion) (a : ℂ) : pt a (move g a) (g 0) = g := by
  obtain ⟨t,ht⟩ := (on_iff g a (move g a)).2 rfl
  have := congrFun ht 0
  rw [pt_time] at this
  rwa [← this]

/-- Any two distinct source matches determine at most one chart motion. -/
theorem eq_of_two_matches {g h : Motion} {a b c d : ℂ} (hac : a ≠ c)
    (hab : On g a b) (hcd : On g c d) (hab' : On h a b) (hcd' : On h c d) : g = h := by
  rw [on_iff] at hab hcd hab' hcd'
  have hr : rot (g 0) = rot (h 0) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hac)
    rw [← move_sub, ← move_sub, hab, hcd, hab', hcd']
  have ht := rot_injective hr
  apply motion_ext ht
  rw [move, ht] at hab
  rw [move] at hab'
  exact (div_left_inj' (denom_ne _)).1 (add_left_cancel (hab.trans hab'.symm))

/-- Two distinct motions have at most one common label. -/
theorem unique_common_label {g h : Motion} (hne : g ≠ h) {z w : ℂ × ℂ}
    (hz : On g z.1 z.2) (hw : On g w.1 w.2)
    (hz' : On h z.1 z.2) (hw' : On h w.1 w.2) : z = w := by
  by_cases eq : z.1 = w.1
  · exact Prod.ext eq (((on_iff ..).1 hz).symm.trans <| (congrArg (move g) eq).trans ((on_iff ..).1 hw))
  · exact (hne (eq_of_two_matches eq hz hw hz' hw')).elim

/-- An equal-length nonzero oriented segment pair has exactly one motion in
this chart, unless its directions are opposite (half-turn). -/
theorem match_segment {a b c d : ℂ} (hac : a ≠ c) (hN : dist a c = dist b d)
    (hn : a-c ≠ -(b-d)) : ∃! g : Motion, On g a b ∧ On g c d := by
  let u := (b-d)/(a-c)
  have ha := sub_ne_zero.mpr hac
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, ← dist_eq_norm, ← dist_eq_norm, ← hN, div_self (dist_ne_zero.mpr hac)]
  have hn' : u ≠ -1 := by
    intro e
    have h := (div_eq_iff ha).1 e
    exact hn (by linear_combination h)
  obtain ⟨t,hr⟩ := exists_rot hu hn'
  let h := (b - u*a)*denom t
  let g := pack t h
  have he (a' : ℂ) : move g a' = u*a' + (b-u*a) := by simp [move,g,h,hr]
  have hab : On g a b := (on_iff ..).2 (by rw [he]; ring)
  have hcd : On g c d := by
    rw [on_iff,he]
    have e : b-d = u*(a-c) := ((div_eq_iff ha).1 rfl)
    linear_combination e
  exact ⟨g,⟨hab,hcd⟩,fun _ h' => eq_of_two_matches hac h'.1 h'.2 hab hcd⟩

/-- Choose a single unit source pre-rotation so that no two source/target
segments are oppositely directed as vectors. -/
theorem exists_good_frame (P Q : Finset ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧
    ∀ a ∈ P, ∀ c ∈ P, a ≠ c → ∀ b ∈ Q, ∀ d ∈ Q, q*(a-c) ≠ -(b-d) := by
  classical
  let bad := ((P ×ˢ P) ×ˢ (Q ×ˢ Q)).image
    (fun z => -(z.2.1 - z.2.2) / (z.1.1 - z.1.2))
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := (Set.infinite_range_of_injective rot_injective).exists_notMem_finset bad
  refine ⟨rot t,norm_rot _,?_⟩
  intro a ha c hc hac b hb d hd h
  apply ht
  exact Finset.mem_image.mpr ⟨((a,c),(b,d)),by simp [ha,hb,hc,hd],
    (div_eq_iff (sub_ne_zero.mpr hac)).2 h.symm⟩

/-- The unique representative works simultaneously for all equal nonzero
segment pairs of the given finite sets; no factor of two for half-turns. -/
theorem exists_complete_frame (P Q : Finset ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧
    ∀ a ∈ P, ∀ c ∈ P, a ≠ c → ∀ b ∈ Q, ∀ d ∈ Q, dist a c = dist b d →
      ∃! g : Motion, On g (q*a) b ∧ On g (q*c) d := by
  obtain ⟨q,hq,h⟩ := exists_good_frame P Q
  have hq' : q ≠ 0 := by intro e; simp [e] at hq
  refine ⟨q,hq,?_⟩
  intro a ha c hc hac b hb d hd hN
  apply match_segment ((mul_right_inj' hq').not.mpr hac)
  · simpa [dist_eq_norm, ← mul_sub, norm_mul, hq] using hN
  · simpa [← mul_sub] using h a ha c hc hac b hb d hd

/-- The sources of motion-lines through `g` in any one hyperplane of direction
space lie on a single physical affine line.  Here the source coordinates
are taken *before* the common preliminary rotation (`q` can be any nonzero
complex number). -/
theorem hyperplane_pullback (g : Motion) {n : Fin 3 → ℝ} (hn : n ≠ 0)
    {q : ℂ} (hq : q ≠ 0) : ∃ (v : ℂ) (k : ℝ), v ≠ 0 ∧
    ∀ a b : ℂ, On g (q*a) b → (∑ j, n j * dir (q*a) b j) = 0 → (v*a).re = k := by
  let s : ℂ := ⟨-n 2,-n 1⟩
  have hdot (u b : ℂ) : ∑ j, n j * dir u b j = n 0 + (s*(u+b)).re := by
    simp [Fin.sum_univ_three, dir, s, Complex.mul_re]
    ring
  by_cases hs : s = 0
  · have h1 := congrArg Complex.im hs
    have h2 := congrArg Complex.re hs
    simp [s] at h1 h2
    have h0 : n 0 ≠ 0 := by
      intro e
      apply hn
      ext j; fin_cases j <;> assumption
    refine ⟨1,0,one_ne_zero,?_⟩
    intro a b _ h
    rw [hdot, hs, zero_mul, Complex.zero_re, add_zero] at h
    exact (h0 h).elim
  · refine ⟨s*(1+rot (g 0))*q, -n 0 - (s*(coeff g / denom (g 0))).re,
      mul_ne_zero (mul_ne_zero hs (one_add_rot_ne _)) hq,?_⟩
    intro a b hb h
    rw [hdot, ← (on_iff ..).1 hb, move] at h
    have e : s*(q*a + (rot (g 0)*(q*a)+coeff g/denom (g 0))) =
        (s*(1 + rot (g 0))*q)*a + s*(coeff g/denom (g 0)) := by ring
    rw [e,Complex.add_re] at h
    linarith

/-- The packed line family has distinct sources on the star of any motion. -/
theorem star_source_injOn (g : Motion) (q : ℂ) :
    Set.InjOn Prod.fst {z : ℂ × ℂ | On g (q*z.1) z.2} := by
  rintro z hz w hw he
  refine Prod.ext he ?_
  have h := (on_iff ..).1 hz
  rw [he, (on_iff ..).1 hw] at h
  exact h.symm

theorem star_target_injOn (g : Motion) {q : ℂ} (hq : q ≠ 0) :
    Set.InjOn Prod.snd {z : ℂ × ℂ | On g (q*z.1) z.2} := by
  rintro z hz w hw he
  refine Prod.ext ?_ he
  exact (mul_right_inj' hq).1 ((move_injective g) (((on_iff ..).1 hz).trans
    (he.trans ((on_iff ..).1 hw).symm)))

/-- Retain a physical source segment only if its carrier line contains at most
`T` points of `P`. The first clause excludes the diagonal. -/
def Retained (P : Finset ℂ) (T : ℕ) (a c : ℂ) : Prop := a ≠ c ∧
    ∀ (v : ℂ) (k : ℝ), v ≠ 0 → (v*a).re = k → (v*c).re = k →
      (P.filter fun x => (v*x).re = k).card ≤ T

/-- Exact clipping hypothesis for the polynomial-wall estimate: among more
than `T` matched labels in a common direction plane at `g`, no retained
ordered pair is possible. -/
theorem no_retained_in_plane (P : Finset ℂ) (T : ℕ) {q : ℂ} (hq : q ≠ 0)
    (g : Motion) {n : Fin 3 → ℝ} (hn : n ≠ 0) (U : Finset (ℂ × ℂ)) (hsize : T < U.card)
    (hP : ∀ z ∈ U, z.1 ∈ P) (hm : ∀ z ∈ U, On g (q*z.1) z.2)
    (hplane : ∀ z ∈ U, (∑ j, n j * dir (q*z.1) z.2 j) = 0) :
    ∀ z ∈ U, ∀ w ∈ U, ¬Retained P T z.1 w.1 := by
  classical
  obtain ⟨v,k,hv,h⟩ := hyperplane_pullback g hn hq
  have hline (z) (hz : z ∈ U) := h z.1 z.2 (hm z hz) (hplane z hz)
  have hi : (U.image Prod.fst).card = U.card :=
    Finset.card_image_of_injOn ((star_source_injOn g q).mono (fun z hz => hm z hz))
  have hsub : U.image Prod.fst ⊆ P.filter (fun x => (v*x).re=k) :=
    Finset.image_subset_iff.mpr (fun z hz => Finset.mem_filter.mpr ⟨hP z hz,hline z hz⟩)
  intro z hz w hw hret
  exact (not_le_of_gt hsize) (hi ▸ (Finset.card_le_card hsub).trans (hret.2 _ _ hv (hline _ hz) (hline _ hw)))

end
end Erdos1083.CayleyPlane
