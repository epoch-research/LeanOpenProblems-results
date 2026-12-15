import Mathlib

/-!
# Integral triangles and focal hyperbola strips

Independent algebraic checks for a scale-sensitive shortest-edge argument.
The hypotheses are explicit real-coordinate/distance assumptions.  These
lemmas do not assert any absolute bound on the size of a configuration.
-/

namespace Erdos213ThinStrips

/-- The excess of an integral-distance side over its horizontal projection is
small when its vertical projection is small compared with the least distance. -/
theorem projection_excess (d w a dx dy : ℝ)
    (hd : 0 < d) (ha : d ≤ a) (hx : 0 ≤ dx)
    (hy : |dy| ≤ w) (hw : 4*w^2 ≤ d)
    (hsq : a^2 = dx^2 + dy^2) : 4*(a-dx) ≤ 1 := by
  have ha0 : 0 < a := lt_of_lt_of_le hd ha
  have hysq : dy^2 ≤ w^2 := by
    have hh := abs_le.mp hy
    nlinarith [sq_nonneg (w-dy), sq_nonneg (w+dy)]
  have hdiff : 0 ≤ a-dx := by nlinarith [sq_nonneg dy]
  have haux : 0 ≤ (a-dx)*(a+dx-d) := by
    apply mul_nonneg hdiff
    linarith
  have hmul : 4*d*(a-dx) ≤ d := by
    nlinarith [haux]
  by_contra hn
  have hp : 0 < d*(4*(a-dx)-1) :=
    mul_pos hd (by linarith)
  nlinarith [hmul]

/-- Three points with integral side lengths at least `d` cannot occur in a
strip of width `w` with `4*w^2 ≤ d`, provided they form a strict triangle.
The points are ordered by their horizontal projections. -/
theorem ordered_integral_triangle_not_thin
    (d w x₀ x₁ x₂ y₀ y₁ y₂ : ℝ) (a b c : ℕ)
    (hd : 0 < d) (hw : 4*w^2 ≤ d)
    (hx₀ : x₀ ≤ x₁) (hx₁ : x₁ ≤ x₂)
    (hy₀ : |y₁-y₀| ≤ w) (hy₁ : |y₂-y₁| ≤ w)
    (ha : d ≤ (a : ℝ)) (hb : d ≤ (b : ℝ)) (hc : d ≤ (c : ℝ))
    (ha₂ : (a : ℝ)^2 = (x₁-x₀)^2+(y₁-y₀)^2)
    (hb₂ : (b : ℝ)^2 = (x₂-x₁)^2+(y₂-y₁)^2)
    (hc₂ : (c : ℝ)^2 = (x₂-x₀)^2+(y₂-y₀)^2)
    (hstrict : c < a+b) : False := by
  have h₁ := projection_excess d w (a : ℝ) (x₁-x₀) (y₁-y₀)
    hd ha (by linarith) hy₀ hw ha₂
  have h₂ := projection_excess d w (b : ℝ) (x₂-x₁) (y₂-y₁)
    hd hb (by linarith) hy₁ hw hb₂
  have hcx : x₂-x₀ ≤ (c : ℝ) := by
    have hc0 : 0 ≤ (c : ℝ) := Nat.cast_nonneg c
    have hx : 0 ≤ x₂-x₀ := by linarith
    nlinarith [sq_nonneg (y₂-y₀)]
  have hgap : (c : ℝ) + 1 ≤ (a : ℝ) + b := by
    have hg : c+1 ≤ a+b := by omega
    exact_mod_cast hg
  linarith

/-- Subtracting the focus distance equations gives the hyperbola projection. -/
theorem focus_projection (d x y r s : ℝ)
    (hr : r^2 = x^2+y^2)
    (hs : s^2 = (x-d)^2+y^2) :
    2*d*x = d^2+r^2-s^2 := by
  nlinarith [hr,hs]

/-- The exact focal identity, with no field or nondegeneracy assumptions. -/
theorem focus_heron_identity (d x y r s : ℝ)
    (hr : r^2 = x^2+y^2)
    (hs : s^2 = (x-d)^2+y^2) :
    4*d^2*y^2 = (d^2-(r-s)^2)*((r+s)^2-d^2) := by
  have hp := focus_projection d x y r s hr hs
  calc
    4*d^2*y^2 = 4*d^2*(r^2-x^2) := by rw [hr]; ring
    _ = 4*d^2*r^2-(2*d*x)^2 := by ring
    _ = 4*d^2*r^2-(d^2+r^2-s^2)^2 := by rw [hp]
    _ = (d^2-(r-s)^2)*((r+s)^2-d^2) := by ring

/-- The defect of a hyperbola point from its asymptotic ray lies in
`[0,d/2]`. -/
theorem hyperbola_defect (d t h : ℝ)
    (hd : 0 < d) (ht : d/2 ≤ t) (hh : 0 ≤ h)
    (hsq : h^2 = t^2-d^2/4) : 0 ≤ t-h ∧ t-h ≤ d/2 := by
  have ht0 : 0 < t := by linarith
  have hth : h ≤ t := by nlinarith
  have hmul : (t-h)*(t+h) = d^2/4 := by nlinarith
  have hsum : 0 < t+h := by linarith
  constructor
  · linarith
  · by_contra hn
    have hpos₁ : 0 < (t-h)-d/2 := by linarith
    have hpos₂ : 0 ≤ (t+h)-d/2 := by linarith
    have hp₁ := mul_pos hpos₁ hsum
    have hp₂ := mul_nonneg (le_of_lt hd) hpos₂
    nlinarith [hp₁,hp₂]

/-- The normalized horizontal and vertical slopes have product at most one
half. -/
theorem unit_circle_product (q beta : ℝ) (hb : 0 ≤ beta)
    (hunit : q^2+beta^2 = 1) : 2 * |q| * beta ≤ 1 := by
  have habs : |q|^2 = q^2 := sq_abs q
  nlinarith [sq_nonneg (|q|-beta)]

/-- Width bound for a single signed branch of a focal hyperbola.  In the
geometric parametrization the branch's signed normal coordinate is this
product; its range is one-sided and has width at most `d/4`. -/
theorem hyperbola_branch_width (d t h q beta : ℝ)
    (hd : 0 < d) (ht : d/2 ≤ t) (hh : 0 ≤ h)
    (hsq : h^2 = t^2-d^2/4) (hb : 0 ≤ beta)
    (hunit : q^2+beta^2 = 1) :
    0 ≤ |q| * beta*(t-h) ∧ |q| * beta*(t-h) ≤ d/4 := by
  obtain ⟨hlo,hhi⟩ := hyperbola_defect d t h hd ht hh hsq
  have hp := unit_circle_product q beta hb hunit
  have hq : 0 ≤ |q| * beta := mul_nonneg (abs_nonneg q) hb
  constructor
  · exact mul_nonneg hq hlo
  · have hmul₁ := mul_nonneg hq (sub_nonneg.mpr hhi)
    have hmul₂ := mul_nonneg (by linarith : 0 ≤ (1 : ℝ)-2 * |q| * beta) (le_of_lt hd)
    nlinarith [hmul₁,hmul₂]

/-- A focal point has the standard affine/asymptotic parametrization. -/
theorem focus_ray_parameters (d x y r s q beta : ℝ)
    (hd : 0 < d) (hb : 0 < beta) (hunit : q^2+beta^2 = 1)
    (hdelta : r-s = d*q)
    (hr : r^2 = x^2+y^2) (hs : s^2 = (x-d)^2+y^2) :
    x-d/2 = q*((r+s)/2) ∧
    (|y|/beta)^2 = ((r+s)/2)^2-d^2/4 := by
  let t := (r+s)/2
  have hprod : d*q*(r+s) = (r-s)*(r+s) := by rw [← hdelta]
  have hp := focus_projection d x y r s hr hs
  have hxmul : 2*d*(x-d/2) = 2*d*(q*t) := by dsimp [t]; nlinarith [hp,hprod]
  have hx : x-d/2 = q*t :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) (ne_of_gt hd)) hxmul
  have hrt : r = t+d*q/2 := by dsimp [t]; linarith [hdelta]
  have hxt : x = d/2+q*t := by linarith
  have hid : (t+d*q/2)^2-(d/2+q*t)^2 =
      (1-q^2)*(t^2-d^2/4) := by ring
  have hbeta : 1-q^2 = beta^2 := by linarith [hunit]
  rw [hbeta] at hid
  have hy : y^2 = beta^2*(t^2-d^2/4) := by
    rw [hrt,hxt] at hr
    nlinarith [hr,hid]
  refine ⟨by simpa [t] using hx, ?_⟩
  have hbne : beta ≠ 0 := ne_of_gt hb
  have hyabs : |y|^2 = beta^2*(t^2-d^2/4) := by simpa [sq_abs] using hy
  change (|y|/beta)^2 = t^2-d^2/4
  field_simp
  nlinarith [hyabs]

/-- Orthogonal changes of coordinates used by the signed focal branches. -/
theorem signed_direction_isometry (q beta sigma x y X Y : ℝ)
    (hunit : q^2+beta^2 = 1) (hsigma : sigma^2 = 1) :
    (q*(x-X)+sigma*beta*(y-Y))^2 +
      (beta*(x-X)-sigma*q*(y-Y))^2 = (x-X)^2+(y-Y)^2 := by
  have hi : (q^2+beta^2)*((x-X)^2+sigma^2*(y-Y)^2) =
      (x-X)^2+(y-Y)^2 := by rw [hunit,hsigma]; ring
  nlinarith [hi]

/-- Two points on the same signed focus-difference branch have normal
projections at distance at most `d/4`, regardless of their distance from the
foci. The same normalized `q`, `beta`, and `sigma` apply to both points. -/
theorem focal_branch_pair_width
    (d q beta sigma x y r s X Y R S : ℝ)
    (hd : 0 < d) (hb : 0 < beta) (hunit : q^2+beta^2 = 1)
    (hsigma : sigma^2 = 1)
    (hdiff₁ : r-s=d*q) (hdiff₂ : R-S=d*q)
    (hr₁ : r^2=x^2+y^2) (hs₁ : s^2=(x-d)^2+y^2)
    (hr₂ : R^2=X^2+Y^2) (hs₂ : S^2=(X-d)^2+Y^2)
    (hbranch₁ : y=sigma*|y|) (hbranch₂ : Y=sigma*|Y|)
    (htriangle₁ : d ≤ r+s) (htriangle₂ : d ≤ R+S) :
    |(beta*(x-d/2)-sigma*q*y) -
      (beta*(X-d/2)-sigma*q*Y)| ≤ d/4 := by
  let t₁ := (r+s)/2
  let t₂ := (R+S)/2
  let h₁ := |y|/beta
  let h₂ := |Y|/beta
  obtain ⟨hx,hhsq₁⟩ := focus_ray_parameters d x y r s q beta hd hb hunit hdiff₁ hr₁ hs₁
  obtain ⟨hX,hhsq₂⟩ := focus_ray_parameters d X Y R S q beta hd hb hunit hdiff₂ hr₂ hs₂
  have hh₁ : 0 ≤ h₁ := div_nonneg (abs_nonneg y) (le_of_lt hb)
  have hh₂ : 0 ≤ h₂ := div_nonneg (abs_nonneg Y) (le_of_lt hb)
  have ht₁ : d/2 ≤ t₁ := by dsimp [t₁]; linarith
  have ht₂ : d/2 ≤ t₂ := by dsimp [t₂]; linarith
  have he₁ := hyperbola_defect d t₁ h₁ hd ht₁ hh₁ (by simpa [t₁,h₁] using hhsq₁)
  have he₂ := hyperbola_defect d t₂ h₂ hd ht₂ hh₂ (by simpa [t₂,h₂] using hhsq₂)
  have hsg₁ : sigma*q*y = q*|y| := by
    calc
      sigma*q*y = q*|y| * sigma^2 := by
        conv_lhs => rw [hbranch₁]
        ring
      _ = q*|y| := by rw [hsigma]; ring
  have hsg₂ : sigma*q*Y = q*|Y| := by
    calc
      sigma*q*Y = q*|Y| * sigma^2 := by
        conv_lhs => rw [hbranch₂]
        ring
      _ = q*|Y| := by rw [hsigma]; ring
  have hn₁ : beta*(x-d/2)-sigma*q*y = q*beta*(t₁-h₁) := by
    rw [hsg₁]
    change beta*(x-d/2)-q*|y| = q*beta*(t₁-h₁)
    rw [show x-d/2=q*t₁ by simpa [t₁] using hx]
    dsimp [h₁]
    field_simp
  have hn₂ : beta*(X-d/2)-sigma*q*Y = q*beta*(t₂-h₂) := by
    rw [hsg₂]
    change beta*(X-d/2)-q*|Y| = q*beta*(t₂-h₂)
    rw [show X-d/2=q*t₂ by simpa [t₂] using hX]
    dsimp [h₂]
    field_simp
  have he : |(t₁-h₁)-(t₂-h₂)| ≤ d/2 := by
    apply abs_le.mpr
    constructor <;> linarith [he₁.1,he₁.2,he₂.1,he₂.2]
  have hp := unit_circle_product q beta (le_of_lt hb) hunit
  have hqb : 0 ≤ |q| * beta := mul_nonneg (abs_nonneg q) (le_of_lt hb)
  have hm₁ := mul_nonneg hqb (sub_nonneg.mpr he)
  have hm₂ := mul_nonneg (by linarith : 0 ≤ (1 : ℝ)-2 * |q| * beta) (le_of_lt hd)
  rw [hn₁,hn₂,← mul_sub,abs_mul,abs_mul,abs_of_pos hb]
  nlinarith [hm₁,hm₂]

/-- A finite collection of points with integral mutual distances and a
positive global separation has at most two points in a sufficiently narrow
strip. The functions `X,Y` are arbitrary orthonormal coordinates. -/
theorem strip_card_le_two {α : Type*} (F : Finset α)
    (X Y : α → ℝ) (L : α → α → ℕ) (d w : ℝ)
    (hd : 0 < d) (hw : 4*w^2 ≤ d)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ (L u v : ℝ))
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (X v-X u)^2+(Y v-Y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z)
    (hband : ∀ u ∈ F, ∀ v ∈ F, |Y v-Y u| ≤ w) : F.card ≤ 2 := by
  classical
  by_contra hn
  have hn' : 2 < F.card := by omega
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp hn'
  have bad (u v z : α) (hu : u ∈ F) (hv : v ∈ F) (hz : z ∈ F)
      (huv : u ≠ v) (hvz : v ≠ z) (huz : u ≠ z)
      (huvX : X u ≤ X v) (hvzX : X v ≤ X z) : False := by
    exact ordered_integral_triangle_not_thin d w (X u) (X v) (X z) (Y u) (Y v) (Y z)
      (L u v) (L v z) (L u z) hd hw huvX hvzX
      (hband u hu v hv) (hband v hv z hz)
      (hmin u hu v hv huv) (hmin v hv z hz hvz) (hmin u hu z hz huz)
      (hsq u hu v hv) (hsq v hv z hz) (hsq u hu z hz)
      (hstrict u hu v hv z hz huv hvz huz)
  rcases le_total (X a) (X b) with habX | hbaX
  · rcases le_total (X b) (X c) with hbcX | hcbX
    · exact bad a b c ha hb hc hab hbc hac habX hbcX
    · rcases le_total (X a) (X c) with hacX | hcaX
      · exact bad a c b ha hc hb hac hbc.symm hab hacX hcbX
      · exact bad c a b hc ha hb hac.symm hab hbc.symm hcaX habX
  · rcases le_total (X a) (X c) with hacX | hcaX
    · exact bad b a c hb ha hc hab.symm hac hbc hbaX hacX
    · rcases le_total (X b) (X c) with hbcX | hcbX
      · exact bad b c a hb hc ha hbc hac.symm hab.symm hbcX hcaX
      · exact bad c b a hc hb ha hbc.symm hab.symm hac.symm hcbX hbaX

/-- Partition an interval of width `N*w` into `N` narrow strips.  The
last cell includes the right endpoint. -/
theorem wide_strip_card_le {α : Type*} (F : Finset α)
    (X Y : α → ℝ) (L : α → α → ℕ) (d w : ℝ) (N : ℕ)
    (hd : 0 < d) (hwpos : 0 < w) (hw : 4*w^2 ≤ d) (hN : 0 < N)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ (L u v : ℝ))
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (X v-X u)^2+(Y v-Y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z)
    (hwidth : ∀ u ∈ F, ∀ v ∈ F, |Y v-Y u| ≤ (N : ℝ)*w) :
    F.card ≤ 2*N := by
  classical
  by_cases hF : F.Nonempty
  · obtain ⟨a,ha,ha_min⟩ := Finset.exists_min_image F Y hF
    let Q : α → ℝ := fun x => (Y x-Y a)/w
    have hQ0 (x : α) (hx : x ∈ F) : 0 ≤ Q x := by
      dsimp [Q]
      exact div_nonneg (sub_nonneg.mpr (ha_min x hx)) (le_of_lt hwpos)
    have hQN (x : α) (hx : x ∈ F) : Q x ≤ N := by
      have hbd := (abs_le.mp (hwidth a ha x hx)).2
      dsimp [Q]
      exact (div_le_iff₀ hwpos).2 hbd
    let k : α → ℕ := fun x => min ⌊Q x⌋₊ (N-1)
    have hklt (x : α) : k x < N := by
      dsimp [k]
      have hh : min ⌊Q x⌋₊ (N-1) ≤ N-1 := Nat.min_le_right _ _
      omega
    let color : α → Fin N := fun x => ⟨k x,hklt x⟩
    have hNcast : ((N-1 : ℕ) : ℝ)+1 = N := by
      exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ N by omega))
    have hlower (x : α) (hx : x ∈ F) : (k x : ℝ) ≤ Q x := by
      have hminfloor : k x ≤ ⌊Q x⌋₊ := Nat.min_le_left _ _
      have hh : (k x : ℝ) ≤ (⌊Q x⌋₊ : ℝ) := by exact_mod_cast hminfloor
      exact hh.trans (Nat.floor_le (hQ0 x hx))
    have hupper (x : α) (hx : x ∈ F) : Q x ≤ (k x : ℝ)+1 := by
      by_cases hg : N-1 ≤ ⌊Q x⌋₊
      · have he : k x = N-1 := Nat.min_eq_right hg
        rw [he,hNcast]
        exact hQN x hx
      · have he : k x = ⌊Q x⌋₊ := Nat.min_eq_left (by omega)
        rw [he]
        exact le_of_lt (Nat.lt_floor_add_one (Q x))
    have hcolor_band (u v : α) (hu : u ∈ F) (hv : v ∈ F)
        (he : color u = color v) : |Y v-Y u| ≤ w := by
      have hk : k u = k v := congrArg Fin.val he
      have hkR : (k u : ℝ) = (k v : ℝ) := by exact_mod_cast hk
      have hgap : |Q v-Q u| ≤ 1 := by
        apply abs_le.mpr
        constructor <;> linarith [hlower u hu,hlower v hv,hupper u hu,hupper v hv,hkR]
      have hmul : |Q v-Q u| * w ≤ w := by
        have hh := mul_nonneg (sub_nonneg.mpr hgap) (le_of_lt hwpos)
        nlinarith
      have hid : (Q v-Q u)*w = Y v-Y u := by
        dsimp [Q]
        field_simp
        ring
      rw [← hid,abs_mul,abs_of_pos hwpos]
      exact hmul
    let Fcol : Fin N → Finset α := fun j => F.filter (fun x => color x=j)
    have hfiber (j : Fin N) : (Fcol j).card ≤ 2 := by
      apply strip_card_le_two (Fcol j) X Y L d w hd hw
      · intro u hu v hv huv
        exact hmin u ((Finset.mem_filter.mp hu).1) v ((Finset.mem_filter.mp hv).1) huv
      · intro u hu v hv
        exact hsq u ((Finset.mem_filter.mp hu).1) v ((Finset.mem_filter.mp hv).1)
      · intro u hu v hv z hz huv hvz huz
        exact hstrict u ((Finset.mem_filter.mp hu).1) v ((Finset.mem_filter.mp hv).1)
          z ((Finset.mem_filter.mp hz).1) huv hvz huz
      · intro u hu v hv
        have huF : u ∈ F := (Finset.mem_filter.mp hu).1
        have hvF : v ∈ F := (Finset.mem_filter.mp hv).1
        have huj : color u=j := (Finset.mem_filter.mp hu).2
        have hvj : color v=j := (Finset.mem_filter.mp hv).2
        exact hcolor_band u v huF hvF (huj.trans hvj.symm)
    have hsum : F.card = ∑ j : Fin N, (Fcol j).card := by
      have hh := Finset.card_eq_sum_card_fiberwise (f := color) (s := F)
        (t := (Finset.univ : Finset (Fin N))) (by intro x hx; exact Finset.mem_univ _)
      simpa [Fcol] using hh
    rw [hsum]
    calc
      _ ≤ ∑ _j : Fin N, 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact hfiber j
      _ = 2*N := by simp [mul_comm]
  · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]

/-- A single signed, nondegenerate focus-difference class has at most
`2*N` points whenever `d ≤ 4*N²`.  `r,s` are the distances to the foci,
while `L` records the mutual integral distances. -/
theorem focal_branch_card_le {α : Type*} (F : Finset α)
    (x y r s : α → ℝ) (L : α → α → ℕ) (d q beta sigma : ℝ) (N : ℕ)
    (hd : 0 < d) (hb : 0 < beta) (hN : 0 < N)
    (hsize : d ≤ 4*(N : ℝ)^2)
    (hunit : q^2+beta^2=1) (hsigma : sigma^2=1)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ (L u v : ℝ))
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z)
    (hr : ∀ u ∈ F, (r u)^2=(x u)^2+(y u)^2)
    (hs : ∀ u ∈ F, (s u)^2=(x u-d)^2+(y u)^2)
    (hdiff : ∀ u ∈ F, r u-s u=d*q)
    (hbranch : ∀ u ∈ F, y u=sigma*|y u|)
    (htriangle : ∀ u ∈ F, d ≤ r u+s u) : F.card ≤ 2*N := by
  let U : α → ℝ := fun u => q*x u+sigma*beta*y u
  let V : α → ℝ := fun u => beta*x u-sigma*q*y u
  let w : ℝ := d/(4*(N : ℝ))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hwpos : 0 < w := by dsimp [w]; positivity
  have hwidth : (N : ℝ)*w=d/4 := by dsimp [w]; field_simp
  have hfactor : 4*w^2=d^2/(4*(N : ℝ)^2) := by
    dsimp [w]
    field_simp
  have hw : 4*w^2 ≤ d := by
    rw [hfactor]
    apply (div_le_iff₀ (by positivity : 0 < 4*(N : ℝ)^2)).2
    have hh := mul_le_mul_of_nonneg_left hsize (le_of_lt hd)
    nlinarith [hh]
  apply wide_strip_card_le F U V L d w N hd hwpos hw hN hmin
  · intro u hu v hv
    rw [hsq u hu v hv]
    dsimp [U,V]
    calc
      (x v-x u)^2+(y v-y u)^2 =
          (q*(x v-x u)+sigma*beta*(y v-y u))^2+
          (beta*(x v-x u)-sigma*q*(y v-y u))^2 :=
            (signed_direction_isometry q beta sigma (x v) (y v) (x u) (y u) hunit hsigma).symm
      _ = (q*x v+sigma*beta*y v-(q*x u+sigma*beta*y u))^2+
          (beta*x v-sigma*q*y v-(beta*x u-sigma*q*y u))^2 := by ring
  · exact hstrict
  · intro u hu v hv
    have hh := focal_branch_pair_width d q beta sigma
      (x v) (y v) (r v) (s v) (x u) (y u) (r u) (s u)
      hd hb hunit hsigma (hdiff v hv) (hdiff u hu)
      (hr v hv) (hs v hv) (hr u hu) (hs u hu)
      (hbranch v hv) (hbranch u hu) (htriangle v hv) (htriangle u hu)
    have hid : V v-V u = (beta*(x v-d/2)-sigma*q*y v)-
        (beta*(x u-d/2)-sigma*q*y u) := by dsimp [V]; ring
    rw [hwidth,hid]
    exact hh

/-- Diameter-independent bound from a globally shortest edge.  The integer
labels `L` are the actual mutual distances, `a,b` are shortest-edge foci,
and the coordinates have been normalized so `a=(0,0), b=(d,0)`.

The perpendicular-bisector class is handled separately, giving the
stronger constant `4+8*(d-1)*N`. -/
theorem normalized_short_edge_bound {α : Type*} (F : Finset α)
    (x y : α → ℝ) (L : α → α → ℕ) (a b : α) (d N : ℕ)
    (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) (hd : 0 < d) (hN : 0 < N)
    (hsize : (d : ℝ) ≤ 4*(N : ℝ)^2)
    (hax : x a=0) (hay : y a=0) (hbx : x b=d) (hby : y b=0)
    (hlen : L a b=d)
    (hsymm : ∀ u ∈ F, ∀ v ∈ F, L u v=L v u)
    (hmin : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → d ≤ L u v)
    (hsq : ∀ u ∈ F, ∀ v ∈ F,
      (L u v : ℝ)^2 = (x v-x u)^2+(y v-y u)^2)
    (hstrict : ∀ u ∈ F, ∀ v ∈ F, ∀ z ∈ F,
      u ≠ v → v ≠ z → u ≠ z → L u z < L u v+L v z) :
    F.card ≤ 4+8*(d-1)*N := by
  classical
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let G : Finset α := (F.erase a).erase b
  have hGsub : G ⊆ F := by
    intro u hu
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
  have hua (u : α) (hu : u ∈ G) : u ≠ a :=
    Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
  have hub (u : α) (hu : u ∈ G) : u ≠ b := Finset.ne_of_mem_erase hu
  let diff : α → ℤ := fun u => (L u a : ℤ)-(L u b : ℤ)
  let side : α → Bool := fun u => decide (0 ≤ y u)
  let color : α → ℤ × Bool := fun u => (diff u,side u)
  let K : Finset ℤ := Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
  have hKcard : K.card = 2*d-1 := by
    dsimp [K]
    rw [Int.card_Icc]
    have hid : (d : ℤ)-1+1-(1-(d : ℤ)) = ((2*d-1 : ℕ) : ℤ) := by omega
    rw [hid]
    simp
  have hdiff_bounds (u : α) (hu : u ∈ G) : diff u ∈ K := by
    have huF := hGsub hu
    have h₁ := hstrict u huF b hb a ha (hub u hu) hab.symm (hua u hu)
    have h₂ := hstrict u huF a ha b hb (hua u hu) hab (hub u hu)
    rw [hsymm b hb a ha,hlen] at h₁
    rw [hlen] at h₂
    change diff u ∈ Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
    rw [Finset.mem_Icc]
    dsimp [diff]
    omega
  let G₀ : Finset α := G.filter (fun u => diff u=0)
  let G₁ : Finset α := G.filter (fun u => diff u≠0)
  have hG₀sub : G₀ ⊆ F := (Finset.filter_subset _ _).trans hGsub
  have hG₁sub : G₁ ⊆ G := Finset.filter_subset _ _
  have hzeroX (u : α) (hu : u ∈ G₀) : x u=(d : ℝ)/2 := by
    have huF := hG₀sub hu
    have he : diff u=0 := (Finset.mem_filter.mp hu).2
    have hlenEq : L u a=L u b := by dsimp [diff] at he; omega
    have hr := hsq u huF a ha
    have hs := hsq u huF b hb
    rw [hlenEq,hax,hay] at hr
    rw [hbx,hby] at hs
    have hmul : (d : ℝ)*(2*x u-(d : ℝ))=0 := by nlinarith [hr,hs]
    have heq : 2*x u-(d : ℝ)=0 := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hdR)
    linarith
  have hG₀card : G₀.card ≤ 2 := by
    apply strip_card_le_two G₀ y x L (d : ℝ) 0 hdR (by norm_num)
    · intro u hu v hv huv
      exact_mod_cast hmin u (hG₀sub hu) v (hG₀sub hv) huv
    · intro u hu v hv
      have hh := hsq u (hG₀sub hu) v (hG₀sub hv)
      nlinarith [hh]
    · intro u hu v hv z hz huv hvz huz
      exact hstrict u (hG₀sub hu) v (hG₀sub hv) z (hG₀sub hz) huv hvz huz
    · intro u hu v hv
      rw [hzeroX u hu,hzeroX v hv,sub_self,abs_zero]
  have hzeroK : (0 : ℤ) ∈ K := by
    change 0 ∈ Finset.Icc (1-(d : ℤ)) ((d : ℤ)-1)
    rw [Finset.mem_Icc]
    omega
  let K₁ : Finset ℤ := K.erase 0
  have hK₁card : K₁.card=2*(d-1) := by
    dsimp [K₁]
    rw [Finset.card_erase_of_mem hzeroK,hKcard]
    omega
  let Colors : Finset (ℤ × Bool) := K₁ ×ˢ Finset.univ
  have hmaps : Set.MapsTo color (↑G₁ : Set α) (↑Colors : Set (ℤ × Bool)) := by
    intro u hu
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2, ?_⟩,Finset.mem_univ _⟩
    exact hdiff_bounds u (hG₁sub hu)
  let C : ℤ × Bool → Finset α := fun p => G₁.filter (fun u => color u=p)
  have hcell (p : ℤ × Bool) (hp : p ∈ Colors) : (C p).card ≤ 2*N := by
    rcases p with ⟨k,e⟩
    have hk : k ∈ K := Finset.mem_of_mem_erase (Finset.mem_product.mp hp).1
    have hk' := Finset.mem_Icc.mp hk
    have hklo : -(d : ℤ) < k := by omega
    have hkhi : k < (d : ℤ) := by omega
    have hkloR : -(d : ℝ) < (k : ℝ) := by exact_mod_cast hklo
    have hkhiR : (k : ℝ) < (d : ℝ) := by exact_mod_cast hkhi
    let q : ℝ := (k : ℝ)/(d : ℝ)
    have hqlo : -1 < q := by dsimp [q]; apply (lt_div_iff₀ hdR).2; linarith
    have hqhi : q < 1 := by dsimp [q]; apply (div_lt_iff₀ hdR).2; linarith
    have hqprod : 0 < (1-q)*(1+q) := mul_pos (by linarith) (by linarith)
    have hq2 : q^2 < 1 := by nlinarith [hqprod]
    let beta : ℝ := Real.sqrt (1-q^2)
    have hbpos : 0 < beta := Real.sqrt_pos.2 (by linarith)
    have hunit : q^2+beta^2=1 := by
      dsimp [beta]
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1-q^2)]
      ring
    let sigma : ℝ := if e then 1 else -1
    have hsig : sigma^2=1 := by cases e <;> norm_num [sigma]
    have hmemG (u : α) (hu : u ∈ C (k,e)) : u ∈ G :=
      hG₁sub (Finset.mem_filter.mp hu).1
    have hsub (u : α) (hu : u ∈ C (k,e)) : u ∈ F := hGsub (hmemG u hu)
    have hkey (u : α) (hu : u ∈ C (k,e)) : diff u=k :=
      congrArg Prod.fst (Finset.mem_filter.mp hu).2
    have hside (u : α) (hu : u ∈ C (k,e)) : side u=e :=
      congrArg Prod.snd (Finset.mem_filter.mp hu).2
    apply focal_branch_card_le (C (k,e)) x y (fun u => (L u a : ℝ))
      (fun u => (L u b : ℝ)) L (d : ℝ) q beta sigma N hdR hbpos hN hsize hunit hsig
    · intro u hu v hv huv
      exact_mod_cast hmin u (hsub u hu) v (hsub v hv) huv
    · intro u hu v hv
      exact hsq u (hsub u hu) v (hsub v hv)
    · intro u hu v hv z hz huv hvz huz
      exact hstrict u (hsub u hu) v (hsub v hv) z (hsub z hz) huv hvz huz
    · intro u hu
      have hh := hsq u (hsub u hu) a ha
      rw [hax,hay] at hh
      nlinarith [hh]
    · intro u hu
      have hh := hsq u (hsub u hu) b hb
      rw [hbx,hby] at hh
      nlinarith [hh]
    · intro u hu
      have hkR : (L u a : ℝ)-(L u b : ℝ) = (k : ℝ) := by
        have hh := hkey u hu
        dsimp [diff] at hh
        exact_mod_cast hh
      rw [hkR]
      dsimp [q]
      field_simp
    · intro u hu
      have hh := hside u hu
      cases e with
      | false =>
        have hy : y u < 0 := by
          have hn : ¬ 0 ≤ y u := by
            intro hhpos
            simp [side,hhpos] at hh
          linarith
        simp [sigma,abs_of_neg hy]
      | true =>
        have hy : 0 ≤ y u := by
          by_contra hn
          simp [side,hn] at hh
        simp [sigma,abs_of_nonneg hy]
    · intro u hu
      have huG := hmemG u hu
      have hh := hstrict a ha u (hsub u hu) b hb (hua u huG).symm (hub u huG) hab
      rw [hlen,hsymm a ha u (hsub u hu)] at hh
      have hn : d ≤ L u a+L u b := le_of_lt hh
      exact_mod_cast hn
  have hsum : G₁.card = ∑ p ∈ Colors, (C p).card := by
    exact Finset.card_eq_sum_card_fiberwise hmaps
  have hG₁card : G₁.card ≤ 8*(d-1)*N := by
    rw [hsum]
    calc
      _ ≤ ∑ _p ∈ Colors, 2*N := by
        apply Finset.sum_le_sum
        intro p hp
        exact hcell p hp
      _ = 8*(d-1)*N := by
        simp [Colors,Finset.card_product,hK₁card]
        ring
  have hpart : G₀.card+G₁.card=G.card :=
    Finset.card_filter_add_card_filter_not (fun u => diff u=0)
  have hGcard : G.card ≤ 2+8*(d-1)*N := by omega
  have hb' : b ∈ F.erase a := Finset.mem_erase.mpr ⟨hab.symm,hb⟩
  have hFa := Finset.card_erase_of_mem ha
  have hGab := Finset.card_erase_of_mem hb'
  change G.card = (F.erase a).card-1 at hGab
  have hFone : 1 ≤ F.card := Finset.card_pos.mpr ⟨a,ha⟩
  have hGone : 1 ≤ (F.erase a).card := Finset.card_pos.mpr ⟨b,hb'⟩
  omega

#print axioms normalized_short_edge_bound
#print axioms focal_branch_card_le
#print axioms wide_strip_card_le
#print axioms strip_card_le_two
#print axioms focal_branch_pair_width
#print axioms projection_excess
#print axioms ordered_integral_triangle_not_thin
#print axioms focus_projection
#print axioms focus_heron_identity
#print axioms hyperbola_defect
#print axioms unit_circle_product
#print axioms hyperbola_branch_width
#print axioms focus_ray_parameters
#print axioms signed_direction_isometry

end Erdos213ThinStrips
