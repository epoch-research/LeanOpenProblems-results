import FormalConjecturesUtil

/-! # Secants after recentering a split unit circle

A unit circle about `(z,w)` in split coordinates is the graph `W = w - 1/(z-X)`.
Subtracting the graph of a reference site of abscissa `s` and applying a parabolic
zoom yields affine or quadratic residue graphs, depending on the sign of the spoke.
No division by the separation of the points being compared is required. -/

namespace Erdos104.PolarSecant

section Field
variable {F : Type*} [Field F]

def graph (z w X : F) : F := w - (z-X)⁻¹

def shear (z w s h X : F) : F := graph z w X - graph s h X

def den {R : Type*} [CommRing R] (z s x y : R) : R :=
  (s-x) * (s-y) * (z-x) * (z-y)

theorem shear_difference_mul (z w s h x y : F) (hsx : s≠x) (hsy : s≠y)
    (hzx : z≠x) (hzy : z≠y) :
    (shear z w s h x - shear z w s h y) * den z s x y =
       (x-y) * (z-s) * (z+s-x-y) := by
  have h1 := sub_ne_zero.mpr hsx
  have h2 := sub_ne_zero.mpr hsy
  have h3 := sub_ne_zero.mpr hzx
  have h4 := sub_ne_zero.mpr hzy
  unfold shear graph den
  field_simp
  ring

theorem graph_difference (z w x y : F) (hzx : z≠x) (hzy : z≠y) :
    graph z w x - graph z w y = (y-x) / ((z-x)*(z-y)) := by
  have h1 := sub_ne_zero.mpr hzx
  have h2 := sub_ne_zero.mpr hzy
  unfold graph; field_simp; ring

end Field

section Ring
variable {R : Type*} [CommRing R]

/-- At the plus branch (`b=true`) abscissas tend to the reference abscissa `s`;
 at the other branch their center is `2o-s`. -/
def pole (b : Bool) (s o μ u : R) : R :=
  if b then s + μ*u else 2*o-s + μ*u

def testPoint (o μ X : R) : R := o + μ*X

/-- The numerator of the normalized secant after cancelling one power of `μ`. -/
def num (b : Bool) (s o μ u X Y : R) : R :=
  if b then u*(2*(s-o)+μ*(u-X-Y)) else (-2*(s-o)+μ*u)*(u-X-Y)

theorem mul_num (b : Bool) (s o μ u X Y : R) :
    μ * num b s o μ u X Y =
      (pole b s o μ u-s)*(pole b s o μ u+s-testPoint o μ X-testPoint o μ Y) := by
  cases b <;> simp [pole, testPoint, num] <;> ring

variable {k : Type*} [Field k] (ρ : R →+* k)

/-- Residue of the normalized secant numerator divided by `r^4`, where `r=ρ (s-o)`. -/
def slope (b : Bool) (r u X Y : k) : k :=
  if b then 2/r^3*u else 2/r^3*(X+Y-u)

private theorem map_den (b : Bool) (s o μ u X Y : R) (hμ : ρ μ=0) :
    ρ (den (pole b s o μ u) s (testPoint o μ X) (testPoint o μ Y)) = ρ (s-o)^4 := by
  have htwo : ρ (2:R) = (2:k) := by rw [show (2:R)=1+1 by norm_num, map_add, map_one]; norm_num
  cases b <;> simp [htwo, den, pole, testPoint, hμ] <;> ring

private theorem map_num (b : Bool) (s o μ u X Y : R) (hμ : ρ μ=0) (hr : ρ (s-o)≠0) :
    ρ (num b s o μ u X Y) = slope b (ρ (s-o)) (ρ u) (ρ X) (ρ Y) * ρ (s-o)^4 := by
  have hr' : ρ s - ρ o ≠ 0 := by simpa using hr
  have htwo : ρ (2:R) = (2:k) := by rw [show (2:R)=1+1 by norm_num, map_add, map_one]; norm_num
  cases b <;> simp [htwo, num, slope, hμ] <;> (field_simp <;> ring)

/-- The normalized secant coefficient can be taken in `R`. Its residue is the
 line slope in the plus branch, or the parabola secant in the minus branch. -/
theorem exists_coefficient (localUnits : ∀ d, ρ d≠0 → IsUnit d)
    (b : Bool) (s o μ u X Y : R) (hμ : ρ μ=0) (hr : ρ (s-o)≠0) :
    ∃ v : R, v * den (pole b s o μ u) s (testPoint o μ X) (testPoint o μ Y) = num b s o μ u X Y ∧
      ρ v = slope b (ρ (s-o)) (ρ u) (ρ X) (ρ Y) := by
  let D := den (pole b s o μ u) s (testPoint o μ X) (testPoint o μ Y)
  have hD : ρ D ≠ 0 := by rw [show ρ D = _ from map_den ρ b s o μ u X Y hμ]; exact pow_ne_zero _ hr
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp (localUnits _ hD)
  refine ⟨num b s o μ u X Y*d, ?_, ?_⟩
  · change _ * d * D = _
    rw [mul_assoc, mul_comm d D, hd,mul_one]
  · rw [map_mul, map_num ρ b s o μ u X Y hμ hr, ← map_den ρ b s o μ u X Y hμ, mul_assoc, ← map_mul]
    change _ * ρ (D*d) = _
    rw [hd,map_one,mul_one]

variable {F : Type*} [Field F] (ι : R →+* F)

/-- Exact form in the ambient field: after the first-coordinate zoom `μ`,
 the shear's ordinate differences are divisible by `μ²`. -/
theorem normalized_secant [IsLocalHom ρ] (b : Bool)
    (s o μ u X Y : R) (w h : F) (hμ : ρ μ=0) (hr : ρ (s-o)≠0) :
    ∃ v : R,
      shear (ι (pole b s o μ u)) w (ι s) h (ι (testPoint o μ X)) -
          shear (ι (pole b s o μ u)) w (ι s) h (ι (testPoint o μ Y)) = ι (μ^2*((X-Y)*v)) ∧
      ρ v = slope b (ρ (s-o)) (ρ u) (ρ X) (ρ Y) := by
  let z := pole b s o μ u
  let x := testPoint o μ X
  let y := testPoint o μ Y
  have loc (d : R) (hd : ρ d≠0) : IsUnit d := isUnit_of_map_unit ρ _ (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨v, hv, hvk⟩ := exists_coefficient ρ loc b s o μ u X Y hμ hr
  refine ⟨v, ?_,hvk⟩
  have hu : IsUnit (den z s x y) := loc _ (by rw [show ρ (den z s x y) = _ from map_den ρ b s o μ u X Y hμ]; exact pow_ne_zero _ hr)
  have hD : den (ι z) (ι s) (ι x) (ι y) ≠ 0 := by
    simpa only [den,map_mul,map_sub] using (hu.map ι).ne_zero
  have h1 : ι s ≠ ι x := fun e ↦ hD (by simp [den,e])
  have h2 : ι s ≠ ι y := fun e ↦ hD (by simp [den,e])
  have h3 : ι z ≠ ι x := fun e ↦ hD (by simp [den,e])
  have h4 : ι z ≠ ι y := fun e ↦ hD (by simp [den,e])
  have hm := mul_num b s o μ u X Y
  have hxy : x-y=μ*(X-Y) := by dsimp [x,y,testPoint]; ring
  have he : (x-y)*(z-s)*(z+s-x-y) = μ^2*((X-Y)*v)*den z s x y := by
    change μ * num b s o μ u X Y = (z-s)*(z+s-x-y) at hm
    change v * den z s x y = num b s o μ u X Y at hv
    rw [mul_assoc,← hm,← hv,hxy]; ring
  apply mul_right_cancel₀ hD
  rw [shear_difference_mul (ι z) w (ι s) h (ι x) (ι y) h1 h2 h3 h4]
  simpa only [den,map_mul,map_sub,map_add] using congrArg ι he


/-- Same leading site abscissa. This variant does not scale the test abscissas:
 they only need to agree in the residue field, *regardless* of the depth of `μ`.
 This is useful when each active site chooses a different scale. -/
theorem same_profile_secant [IsLocalHom ρ] (s μ u x y : R) (w h : F)
    (hμ : ρ μ=0) (hxy : ρ y=ρ x) (hr : ρ s - ρ x ≠0) :
    ∃ a : R,
      shear (ι (s+μ*u)) w (ι s) h (ι x) - shear (ι (s+μ*u)) w (ι s) h (ι y) =
        ι ((x-y)*μ*a) ∧ ρ a = 2/(ρ s-ρ x)^3*(ρ u) := by
  let z := s+μ*u
  let D := den z s x y
  let N := u*(z+s-x-y)
  have hd : ρ D = (ρ s-ρ x)^4 := by simp [D,z,den,hμ,hxy]; ring
  have hu : IsUnit D := isUnit_of_map_unit ρ _
      (isUnit_iff_ne_zero.mpr (hd ▸ pow_ne_zero _ hr))
  obtain ⟨d,hd1⟩ := isUnit_iff_exists_inv.mp hu
  have hD : den (ι z) (ι s) (ι x) (ι y) ≠ 0 := by
    simpa only [D,den,map_mul,map_sub] using (hu.map ι).ne_zero
  have hex := shear_difference_mul (ι z) w (ι s) h (ι x) (ι y)
    (fun e ↦ hD (by simp [den,e])) (fun e ↦ hD (by simp [den,e]))
    (fun e ↦ hD (by simp [den,e])) (fun e ↦ hD (by simp [den,e]))
  have hm : (x-y)*(z-s)*(z+s-x-y) = ((x-y)*μ*(N*d))*D := by
    calc (x-y)*(z-s)*(z+s-x-y) = ((x-y)*μ*N)*1 := by dsimp [z,N]; ring
         _ = _ := by nth_rw 1 [←hd1]; ring
  refine ⟨N*d, mul_right_cancel₀ hD (hex.trans ?_), ?_⟩
  · simpa only [D,den,map_mul,map_sub,map_add] using congrArg ι hm
  · have h1 := congrArg ρ hd1
    rw [map_mul,hd,map_one] at h1
    have h2 : ρ d = 1 / (ρ s-ρ x)^4 := by
      apply (eq_div_iff (pow_ne_zero _ hr)).mpr
      rwa [mul_comm]
    simp only [map_mul,h2,N,z,map_add,map_sub,hμ,zero_mul,add_zero,hxy]
    field_simp
    ring

/-- The affine (plus) and quadratic (minus) limiting ordinate scores, with
 a free vertical translation `h`. -/
def score (b : Bool) (h r u t : k) : k :=
    h + if b then (2/r^3)*(u*t) else (2/r^3)*(t^2-u*t)

theorem score_sub (b : Bool) (h r u t t' : k) :
    score b h r u t - score b h r u t' = (t-t')*slope b r u t t' := by
  cases b <;> simp [score,slope] <;> ring

/-- Center differences along a whole star are integral in the sheared, zoomed
 chart after one common subtraction for that star. The residue of their ordinates
 lies on a single affine or a single quadratic graph. -/
theorem star_graph [IsLocalHom ρ] {I : Type*} (i₀ : I) (X : I → R) (b : Bool)
    (s o μ u : R) (w h : F) (hμ : ρ μ=0) (hr : ρ (s-o)≠0) :
    ∃ C : F, ∃ H : k, ∃ Y : I → R, ∀ i,
      shear (ι (pole b s o μ u)) w (ι s) h (ι (testPoint o μ (X i))) = C + ι (μ^2 * Y i) ∧
      ρ (Y i) = score b H (ρ (s-o)) (ρ u) (ρ (X i)) := by
  have hh := fun i ↦ normalized_secant ρ ι b s o μ u (X i) (X i₀) w h hμ hr
  choose V hV hsV using hh
  let r := ρ (s-o)
  let u' := ρ u
  let τ := fun i ↦ ρ (X i)
  refine ⟨shear (ι (pole b s o μ u)) w (ι s) h (ι (testPoint o μ (X i₀))), -score b 0 r u' (τ i₀), fun i ↦ (X i-X i₀)*V i, fun i ↦ ⟨?_,?_⟩⟩
  · exact (sub_eq_iff_eq_add'.mp (hV i))
  · rw [map_mul,map_sub,hsV i]
    change (τ i-τ i₀)*slope b r u' (τ i) (τ i₀) = _
    rw [←score_sub b 0 r u' (τ i) (τ i₀)]
    unfold score
    ring

/-- In a chart already centered across several stars, its existing integral
 ordinates give the same residue graphs, with a possibly different intercept. -/
theorem chart_star_graph [IsLocalHom ρ] (inj : Function.Injective ι)
    {I : Type*} (i₀ : I) (X Y : I → R) (b : Bool)
    (s o μ u : R) (w h C : F) (hμ : ρ μ=0) (hμ' : ι μ≠0) (hr : ρ (s-o)≠0)
    (hfit : ∀ i, shear (ι (pole b s o μ u)) w (ι s) h (ι (testPoint o μ (X i))) =
      C+ι (μ^2 * Y i)) : ∃ H : k, ∀ i, ρ (Y i) = score b H (ρ (s-o)) (ρ u) (ρ (X i)) := by
  let r := ρ (s-o)
  let u' := ρ u
  let τ := fun i ↦ ρ (X i)
  refine ⟨ρ (Y i₀) - score b 0 r u' (τ i₀), fun i ↦ ?_⟩
  obtain ⟨v,hv,hbar⟩ := normalized_secant ρ ι b s o μ u (X i) (X i₀) w h hμ hr
  rw [hfit i,hfit i₀] at hv
  have hd : Y i - Y i₀ = (X i-X i₀)*v := by
    apply inj
    apply mul_left_cancel₀ (pow_ne_zero 2 hμ')
    simp only [map_sub,map_mul,map_pow] at hv ⊢
    linear_combination hv
  have hδ := congrArg ρ hd
  simp only [map_sub, map_mul] at hδ
  rw [hbar] at hδ
  change ρ (Y i) - ρ (Y i₀) = (τ i - τ i₀) * slope b r u' (τ i) (τ i₀) at hδ
  rw [←score_sub b 0 r u' (τ i) (τ i₀)] at hδ
  change ρ (Y i) = score b _ r u' (τ i)
  unfold score at hδ ⊢
  linear_combination hδ

/-- A common diagonal slope of the two signs gives an additive relation of
 all three labels. -/
theorem tangent_tags [NeZero (2:k)] {r u v t : k} (hr : r≠0) :
    slope true r u t t = slope false r v t t ↔ u+v=2*t := by
  have hκ : 2 / r^3 ≠ 0 := div_ne_zero (NeZero.ne 2) (pow_ne_zero 3 hr)
  simp only [slope, ↓reduceIte, Bool.false_eq_true, mul_right_inj' hκ]
  constructor <;> intro h <;> linear_combination h

/-- A tangent line/parabola pair has just one point in common. -/
theorem unique_tangent_hit [NeZero (2:k)] {h₁ h₂ r u v t t' : k} (hr : r≠0)
    (hslope : slope true r u t t = slope false r v t t)
    (hbase : score true h₁ r u t = score false h₂ r v t)
    (hother : score true h₁ r u t' = score false h₂ r v t') : t'=t := by
  have htag := (tangent_tags hr).1 hslope
  have hdiff : (t'-t) * slope true r u t' t = (t'-t)*slope false r v t' t := by
    rw [←score_sub true h₁, ←score_sub false h₂, hbase, hother]
  by_contra hne
  have hc := mul_left_cancel₀ (sub_ne_zero.mpr hne) hdiff
  have hκ : 2 / r^3 ≠ 0 := div_ne_zero (NeZero.ne 2) (pow_ne_zero 3 hr)
  simp only [slope, ↓reduceIte, Bool.false_eq_true, mul_right_inj' hκ] at hc
  apply hne
  linear_combination htag-hc

end Ring
section Valued

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

/-- A sheared graph in the valuation ring chart, evaluated in the ambient field. -/
def valGraph (b : Bool) (s o μ u : v.integer) (w h : F) (X : v.integer) : F :=
  shear (pole b s o μ u : v.integer) w (s:F) h (testPoint o μ X : v.integer)

/-- Comparison on the whole smaller center box in a tangent run. The same-sign
 branch with a nonzero normalized displacement has its *exact* expected
 secant size. The opposite-sign branch tangent to the reference box is strictly
 smaller. Here `v` uses Mathlib's multiplicative convention. -/
theorem spill_compare [NeZero (2 : IsLocalRing.ResidueField v.integer)]
    (s o μ uB uC X Y : v.integer) (wB wC h : F) (hne : X≠Y) (hμ0 : μ≠0)
    (hμ : IsLocalRing.residue v.integer μ=0) (hr : IsLocalRing.residue v.integer (s-o)≠0)
    (hB : IsLocalRing.residue v.integer uB ≠ 0) (hC : IsLocalRing.residue v.integer uC =0)
    (hX : IsLocalRing.residue v.integer X=0) (hY : IsLocalRing.residue v.integer Y=0) :
    v (valGraph v false s o μ uC wC h X - valGraph v false s o μ uC wC h Y) <
      v (valGraph v true s o μ uB wB h X - valGraph v true s o μ uB wB h Y) ∧
    v (valGraph v true s o μ uB wB h X - valGraph v true s o μ uB wB h Y) =
      v (μ:F)^2 * v ((X:F)-(Y:F)) := by
  let ρ := IsLocalRing.residue v.integer
  let ι := v.integer.subtype
  change ρ _ ≠ 0 at hr hB
  change ρ _ = 0 at hC hX hY
  obtain ⟨p,hp,hp'⟩ := normalized_secant ρ ι true s o μ uB X Y wB h hμ hr
  obtain ⟨q,hq,hq'⟩ := normalized_secant ρ ι false s o μ uC X Y wC h hμ hr
  have hκ : 2 / (ρ (s-o))^3 ≠ 0 := div_ne_zero (NeZero.ne 2) (pow_ne_zero 3 hr)
  have hpu : IsUnit p := (IsLocalRing.residue_ne_zero_iff_isUnit p).mp (by
    change ρ p ≠ 0
    rw [hp']; simpa only [slope,↓reduceIte] using mul_ne_zero hκ hB)
  have hqn : ¬IsUnit q := by
    rw [←IsLocalRing.residue_ne_zero_iff_isUnit q,not_ne_iff]
    change ρ q = 0
    rw [hq']; simp [slope,hX,hY,hC]
  have hqp : v (q:F) < 1 := (Valuation.Integer.not_isUnit_iff_valuation_lt_one (v:=v)).mp hqn
  have hpp : v (p:F) = 1 := (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp hpu
  let D := μ^2*(X-Y)
  have hD : 0 < v (ι D) := by
    apply v.pos_iff.mpr
    have h : D ≠ 0 := mul_ne_zero (pow_ne_zero 2 hμ0) (sub_ne_zero.mpr hne)
    intro hz; apply h; exact Subtype.ext hz
  change valGraph v true s o μ uB wB h X - valGraph v true s o μ uB wB h Y = _ at hp
  change valGraph v false s o μ uC wC h X - valGraph v false s o μ uC wC h Y = _ at hq
  have sizes (a : v.integer) : v (ι (μ^2*((X-Y)*a))) = v (ι D)*v (a:F) := by
    rw [←mul_assoc,map_mul ι,v.map_mul]; rfl
  rw [hp,hq,sizes,sizes,hpp,mul_one]
  refine ⟨?_,?_⟩
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hqp hD
  · simp only [D,map_mul,map_pow,map_sub,v.map_mul]
    rfl

/-- Secants of an aligned site stay strictly vertical after the reference
 circle shear: the latter has unit secant size in this box. -/
theorem vertical_after_shear (A B s h W W' : F) (hWW : W ≠ W')
    (hp : 1 < v (A-W)) (hp' : 1 < v (A-W'))
    (hr : v (s-graph A B W)=1) (hr' : v (s-graph A B W')=1) :
    v ((W-graph s h (graph A B W))-(W'-graph s h (graph A B W'))) = v (W-W') ∧
    v (graph A B W - graph A B W') = v (W-W') / (v (A-W)*v (A-W')) ∧
    v (graph A B W - graph A B W') < v (W-W') := by
  have hne {a b : F} (hv : 0 < v (a-b)) : a≠b := sub_ne_zero.mp (v.pos_iff.mp hv)
  have hval : v (graph A B W - graph A B W') = v (W-W') / (v (A-W)*v (A-W')) := by
    rw [graph_difference _ _ _ _ (hne (zero_lt_one.trans hp)) (hne (zero_lt_one.trans hp')),
      v.map_div, v.map_mul, v.map_sub_swap W' W]
  have hgap : v (graph A B W - graph A B W') < v (W-W') := by
    rw [hval]
    have ht : 1 < v (A-W)*v (A-W') := one_lt_mul_of_lt_of_le hp hp'.le
    apply (div_lt_iff₀ (zero_lt_one.trans ht)).mpr
    simpa only [mul_one] using mul_lt_mul_of_pos_left ht (v.pos_iff.mpr (sub_ne_zero.mpr hWW))
  refine ⟨?_,hval,hgap⟩
  have g1 := hne (hr.symm ▸ zero_lt_one)
  have g2 := hne (hr'.symm ▸ zero_lt_one)
  have hg : v (graph s h (graph A B W) - graph s h (graph A B W')) = v (graph A B W - graph A B W') := by
    rw [graph_difference s h _ _ g1 g2,v.map_div,v.map_mul,hr,hr',mul_one,div_one,v.map_sub_swap]
  rw [show (W-graph s h (graph A B W))-(W'-graph s h (graph A B W')) =
    (W-W')-(graph s h (graph A B W)-graph s h (graph A B W')) by ring]
  apply v.map_sub_eq_of_lt_left
  exact hg ▸ hgap

end Valued
end Erdos104.PolarSecant
