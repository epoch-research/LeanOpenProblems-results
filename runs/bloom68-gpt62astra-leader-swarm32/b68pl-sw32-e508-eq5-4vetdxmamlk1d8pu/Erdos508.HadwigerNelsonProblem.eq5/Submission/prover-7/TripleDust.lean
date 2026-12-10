import Mathlib

/-! # Obstruction to connected triple contacts in an open five-colour model. -/

open Set Filter
open scoped Topology

namespace HN

/-- An open colour avoiding unit distance also avoids its own closure on every unit sphere. -/
theorem noUnit_to_closure {U : Set ℂ} (hU : IsOpen U)
    (h : ∀ ⦃x y : ℂ⦄, x ∈ U → y ∈ U → dist x y ≠ 1)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ closure U) : dist x y ≠ 1 := by
  intro he
  have hO : IsOpen ((fun z : ℂ => x + (z - y)) ⁻¹' U) :=
    hU.preimage (by fun_prop)
  have hyO : y ∈ ((fun z : ℂ => x + (z - y)) ⁻¹' U) := by simpa using hx
  obtain ⟨z, hzO, hzU⟩ := mem_closure_iff.1 hy _ hO hyO
  apply h hzO hzU
  simp only [dist_eq_norm] at he ⊢
  convert he using 2
  abel

/-- The unit circle centred at an interior colour point does not cross a connected
subset of the closed support of the same hue. The open crossing locus therefore
also avoids the *closed* support. -/
theorem outside_crescent {U K : Set ℂ} (hU : IsOpen U)
    (h : ∀ ⦃x y : ℂ⦄, x ∈ U → y ∈ U → dist x y ≠ 1)
    (hK : IsPreconnected K) (hKU : K ⊆ closure U) {p q z : ℂ}
    (hp : p ∈ K) (hq : q ∈ K) (hzp : dist z p < 1) (hzq : 1 < dist z q) : z ∉ closure U := by
  intro hz
  let W := {w : ℂ | dist w p < 1 ∧ 1 < dist w q}
  have hW : IsOpen W := (isOpen_lt (f:=fun w : ℂ=>dist w p) (g:=fun _=>1) (by fun_prop) continuous_const).inter
    (isOpen_lt (f:=fun _=>1) (g:=fun w : ℂ=>dist w q) continuous_const (by fun_prop))
  obtain ⟨w, hw, hwU⟩ := mem_closure_iff.1 hz W hW ⟨hzp,hzq⟩
  obtain ⟨v,hv,hvw⟩ := hK.intermediate_value hp hq (f := fun t => dist w t) (by fun_prop)
    (show (1:ℝ) ∈ Icc (dist w p) (dist w q) from ⟨hw.1.le,hw.2.le⟩)
  exact noUnit_to_closure hU h hwU (hKU hv) hvw

theorem dist_le_of_support_connected {U K : Set ℂ} (hU : IsOpen U)
    (h : ∀ ⦃x y : ℂ⦄, x ∈ U → y ∈ U → dist x y ≠ 1)
    (hK : IsPreconnected K) (hKU : K ⊆ closure U) {p q : ℂ}
    (hp : p ∈ K) (hq : q ∈ K) : dist p q ≤ 1 := by
  by_contra! hgt
  exact outside_crescent hU h hK hKU hp hq (by simp) hgt (hKU hp)

private theorem norm_mk' (a b : ℝ) : ‖(⟨a,b⟩ : ℂ)‖ ^ 2 = a^2+b^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; change a*a+b*b=_;ring

/-- Every point on the right semicircle of radius r, r²>1/2, has a unit neighbour
on the same open semicircle. Uses rotations by both signs of one fixed angle. -/
private theorem sameSemicircle {r : ℝ} (hr : 0 < r) (hr2 : (1/2:ℝ)<r^2)
    {z : ℂ} (hz : ‖z‖=r) (hzr : 0<z.re) : ∃ w : ℂ, ‖w‖=r ∧ 0<w.re ∧ ‖z-w‖=1 := by
  let a : ℝ := 1-1/(2*r^2)
  have hden : 0<2*r^2 := by positivity
  have ha : 0<a := by dsimp [a];rw[sub_pos, div_lt_iff₀ hden];linarith
  have ha' : a < 1 := by
    dsimp [a]; linarith [one_div_pos.2 hden]
  let b := Real.sqrt (1-a^2)
  have hb : b^2=1-a^2 := Real.sq_sqrt (by nlinarith)
  let m : ℂ := ⟨a,if 0≤z.im then -b else b⟩
  have hms : m.im^2=b^2 := by simp [m]
  have hm : ‖m‖=1 := by
    have H := norm_mk' m.re m.im
    have hm' : m.re=a := rfl
    rw [hm',hms,hb] at H
    change ‖m‖^2 = _ at H
    nlinarith [norm_nonneg m]
  refine ⟨z*m, by rw [norm_mul,hz,hm,mul_one], ?_, ?_⟩
  · rw [Complex.mul_re]; change 0 < z.re*a-z.im*(if _ then -b else b)
    have hb0 : 0≤b := Real.sqrt_nonneg _
    split_ifs with h
    · nlinarith [mul_pos hzr ha, mul_nonneg h hb0]
    · nlinarith [mul_pos hzr ha, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hb0]
  · have heq : z-z*m=z*(1-m) := by ring
    rw[heq,norm_mul,hz]
    have H : ‖1-m‖^2=(1-a)^2+b^2 := by
      rw[Complex.sq_norm,Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,neg_mul_neg]
      change (1-a)*(1-a)+m.im*m.im=_;nlinarith[hms]
    have Ha : 2*r^2*(1-a)=1 := by dsimp [a];field_simp;ring
    rw [hb] at H
    nlinarith [mul_nonneg hr.le (norm_nonneg (1-m)), congrArg (fun x : ℝ => r^2*x) H]

/-- There is a connected path in the open crescent with unit-separated endpoints,
and every path point has a unit neighbour inside the crescent. Consequently the
local-constancy rule for an open binary palette rules out such a palette here. -/
theorem crescent_absurd {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (c : ℂ → α) (hc : ∀ ⦃x y : ℂ⦄, dist x y=1 → c x ≠ c y)
    {p q : ℂ} (hne : p ≠ q)
    (loc : ∀ x y : ℂ, dist x p<1 → 1<dist x q → dist y p<1 → 1<dist y q →
       dist x y = 1 → ContinuousAt c x) : False := by
  let d : ℝ := ‖p-q‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hne)
  let u : ℂ := (p-q)/d
  have Hdu : u*(d:ℂ)=p-q := by dsimp [u];field_simp [hd.ne']
  have hu : ‖u‖=1 := by change ‖(p-q)/(d:ℂ)‖=_;rw[norm_div, Complex.norm_real, Real.norm_eq_abs,abs_of_pos hd];exact div_self hd.ne'
  let r2 : ℝ := (1+max (1/2 : ℝ) (1-d^2))/2
  have h1 : r2 < 1 := by
    dsimp [r2]
    have hd' : 1-d^2 < 1 := by nlinarith
    linarith [max_lt (by norm_num : (1/2:ℝ)<1) hd']
  have h2 : (1/2:ℝ) < r2 := by dsimp [r2];linarith [le_max_left (1/2:ℝ) (1-d^2)]
  have h3 : 1 < r2+d^2 := by dsimp [r2];linarith [le_max_right (1/2:ℝ) (1-d^2), sq_pos_of_pos hd]
  let r := Real.sqrt r2
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r^2=r2 := Real.sq_sqrt (by linarith)
  let P : ℂ → ℂ := fun z => p + u*z
  have Pdist (z w : ℂ) : dist (P z) (P w) = ‖z-w‖ := by
    rw[dist_eq_norm]; change ‖p+u*z-(p+u*w)‖=_
    have h' : p+u*z-(p+u*w)=u*(z-w):=by ring
    rw[h',norm_mul,hu,one_mul]
  have W (z : ℂ) (hz : ‖z‖=r) (hzr : 0<z.re) : dist (P z) p < 1 ∧ 1<dist (P z) q := by
    constructor
    · have H := Pdist z 0;simpa [P,hz] using H.trans_lt (by simpa [hz] using (show r<1 by nlinarith))
    · have Hpq : P z-q=u*(z+d) := by dsimp [P];rw[mul_add,Hdu];ring
      rw[dist_eq_norm,Hpq,norm_mul,hu,one_mul]
      have HH := norm_mk' z.re z.im
      simp only [Complex.eta,hz,hr2] at HH
      have H := norm_mk' (z+(d:ℂ)).re (z+(d:ℂ)).im
      change ‖z + (d:ℂ)‖^2 = _ at H
      simp only [Complex.add_re, Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero] at H
      nlinarith [mul_pos hzr hd, norm_nonneg (z+d:ℂ)]
  let g : ℝ → ℂ := fun s => ⟨Real.sqrt (r2-s^2),s⟩
  have cont : Continuous (P ∘ g) := by dsimp [P,g];simp_rw [Complex.mk_eq_add_mul_I];fun_prop
  have span (s : ℝ) (hs : s ∈ Icc (-1/2:ℝ) (1/2)) : ‖g s‖=r ∧ 0<(g s).re := by
    have hss : s^2≤1/4 := by nlinarith [mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hs.2)]
    have hpos : 0<r2-s^2 := by linarith
    refine ⟨?_,Real.sqrt_pos.2 hpos⟩
    have := norm_mk' (Real.sqrt (r2-s^2)) s
    change ‖g s‖^2=_ at this
    nlinarith [Real.sq_sqrt hpos.le, norm_nonneg (g s)]
  have hcontinu : ContinuousOn (c ∘ P ∘ g) (Icc (-1/2:ℝ) (1/2)) := by
    intro s hs
    have h := span s hs
    obtain ⟨v,hv,hvr,hdist⟩ := sameSemicircle hr (by rwa[hr2]) h.1 h.2
    have H := loc (P (g s)) (P v) (W _ h.1 h.2).1 (W _ h.1 h.2).2 (W _ hv hvr).1 (W _ hv hvr).2 ((Pdist _ _).trans hdist)
    exact (H.comp (f:=P ∘ g) (x:=s) cont.continuousAt).continuousWithinAt
  have he := isPreconnected_Icc.constant hcontinu
    (left_mem_Icc.2 (by norm_num : (-1/2:ℝ)≤1/2)) (right_mem_Icc.2 (by norm_num))
  apply hc (x:=P (g (-1/2))) (y:=P (g (1/2))) _ he
  rw[Pdist]
  have gv : g (-1/2)-g (1/2) = -Complex.I := by apply Complex.ext <;> norm_num [g]
  rw [gv,norm_neg,Complex.norm_I]


/-- A finite closed cover by totally disconnected sets in a locally compact Hausdorff
space is totally disconnected. Only a relatively clopen patch in the interior of
one of the pieces is needed. -/
theorem isTotallyDisconnected_iUnion_closed {X ι : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [Finite ι]
    (F : ι → Set X) (hF : ∀ i, IsClosed (F i)) (hT : ∀ i, IsTotallyDisconnected (F i)) :
    IsTotallyDisconnected (⋃ i, F i) := by
  classical
  intro K hK hp p hpk q hqk
  let Z := closure K
  have : PreconnectedSpace Z := Subtype.preconnectedSpace hp.closure
  have : LocallyCompactSpace Z := isClosed_closure.locallyCompactSpace
  have : Nonempty Z := ⟨⟨p,subset_closure hpk⟩⟩
  let S (i : ι) := ((↑) : Z → X) ⁻¹' F i
  have hS (i : ι) : IsClosed (S i) := (hF i).preimage continuous_subtype_val
  have hSQ : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro z; rw [← preimage_iUnion]; exact closure_minimal hK (isClosed_iUnion_of_finite hF) z.prop
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hS hSQ
  have : LocallyCompactSpace (S i) := (hS i).locallyCompactSpace
  have : TotallyDisconnectedSpace (S i) := by
    apply totallyDisconnectedSpace_subtype_iff.2
    apply Topology.IsEmbedding.subtypeVal.isTotallyDisconnected_image.1
    intro W hW; exact hT i W (hW.trans (image_preimage_subset _ _))
  let xi : S i := ⟨x, interior_subset hx⟩
  -- An arbitrary other point can be avoided by a clopen neighbourhood of x.
  have allEq (y : Z) : x=y := by
    by_contra hy
    let A := (interior (S i)) \ {y}
    have hA : IsOpen A := isOpen_interior.sdiff isClosed_singleton
    have hxA : x ∈ A := ⟨hx,hy⟩
    obtain ⟨V,hV,hxV,hVA⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1
      ((hA.preimage (continuous_subtype_val (p := fun z => z ∈ S i))).mem_nhds (x:=xi) hxA)
    let B := ((↑) : S i → Z) '' V
    have hBc : IsClosed B := (hS i).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.1 hV.1
    obtain ⟨D,hD,hDV⟩ := isOpen_induced_iff.1 hV.2
    have hBo : IsOpen B := by
      have : B = D ∩ A := by
        ext z
        constructor
        · rintro ⟨v,hv,rfl⟩;exact ⟨show v ∈ ((↑) : S i → Z) ⁻¹' D from hDV.symm ▸ hv,hVA hv⟩
        · rintro ⟨hz,hzA⟩;let w : S i := ⟨z,interior_subset hzA.1⟩
          exact ⟨w,hDV ▸ show w ∈ ((↑) : S i → Z) ⁻¹' D from hz,rfl⟩
      rw[this];exact hD.inter hA
    have hBu := (show IsClopen B from ⟨hBc,hBo⟩).eq_univ ⟨x,xi,hxV,rfl⟩
    have hyB : y ∈ B := hBu.symm ▸ mem_univ y
    rcases hyB with ⟨v,hv,hvy⟩
    exact (hVA hv).2 (mem_singleton_iff.2 hvy)
  exact congrArg Subtype.val ((allEq ⟨p,subset_closure hpk⟩).symm.trans (allEq ⟨q,subset_closure hqk⟩))

/-- Parameter `binary` is the open-two-palette local constancy lemma; it makes the
logical dependence of the triple-dust conclusion explicit. -/
theorem tripleDust_subsingleton (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hcU : ∀ i x, x ∈ U i → c x = i) (hcl : ∀ x, x ∈ closure (U (c x)))
    (binary : ∀ (V : Set ℂ), IsOpen V → ∀ a b : Fin 5, (∀ z∈V, c z = a ∨ c z = b) →
       ∀ x∈V, ∀ y∈V, ‖x-y‖=1 → ContinuousAt c x)
    {a b e : Fin 5} (hab : a≠b) (hae : a≠e) (hbe : b≠e)
    (A B E : Set ℂ) (hA : IsPreconnected A) (hB : IsPreconnected B) (hE : IsPreconnected E)
    (ha : A ⊆ closure (U a)) (hb : B ⊆ closure (U b)) (he : E ⊆ closure (U e)) :
    (A ∩ B ∩ E).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  let V := {x : ℂ | dist x p < 1 ∧ 1 < dist x q}
  have hV : IsOpen V := (isOpen_lt (f:=fun x : ℂ=>dist x p) (g:=fun _=>1) (by fun_prop) continuous_const).inter
    (isOpen_lt (f:=fun _=>1) (g:=fun x : ℂ=>dist x q) continuous_const (by fun_prop))
  have noUnit (i : Fin 5) ⦃x y : ℂ⦄ (hx : x∈U i) (hy : y∈U i) : dist x y≠1 := by
    rw [dist_eq_norm]; intro h;exact hc x y h ((hcU i x hx).trans (hcU i y hy).symm)
  have hAvoid (x : ℂ) (hx : x ∈ V) : c x ≠ a ∧ c x ≠ b ∧ c x ≠ e := by
    refine ⟨fun h => outside_crescent (hO _) (noUnit _) hA ha hp.1.1 hq.1.1 hx.1 hx.2 (h ▸ hcl x),
      fun h => outside_crescent (hO _) (noUnit _) hB hb hp.1.2 hq.1.2 hx.1 hx.2 (h ▸ hcl x),
      fun h => outside_crescent (hO _) (noUnit _) hE he hp.2 hq.2 hx.1 hx.2 (h ▸ hcl x)⟩
  let palette : Finset (Fin 5) := Finset.univ \ {a,b,e}
  have hpal : palette.card=2 := by
    dsimp [palette];rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_fin];simp [hab,hae,hbe]
  obtain ⟨a',b',hne,hab'⟩ := Finset.card_eq_two.1 hpal
  have hcols (x : ℂ) (hx : x∈V) : c x=a' ∨ c x=b' := by
    have ha:=hAvoid x hx
    have hcx : c x∈palette := by simp [palette,ha.1,ha.2.1,ha.2.2]
    simpa [hab'] using hcx
  apply crescent_absurd c (fun x y h => hc x y (by simpa only [dist_eq_norm] using h)) hpq
  exact fun x y hx hx' hy hy' h => binary V hV a' b' hcols x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ (by simpa only [dist_eq_norm] using h)

/-- Points in the closed supports of at least three distinct hues. -/
def tripleLocus (U : Fin 5 → Set ℂ) : Set ℂ :=
  {x | ∃ a b e : Fin 5, a ≠ b ∧ a ≠ e ∧ b ≠ e ∧ x ∈ closure (U a) ∧ x ∈ closure (U b) ∧ x ∈ closure (U e)}

private abbrev TripleTags := { t : Fin 5 × Fin 5 × Fin 5 //
   t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 }

private theorem tripleLocus_eq (U : Fin 5 → Set ℂ) : tripleLocus U =
    ⋃ t : TripleTags, closure (U t.val.1) ∩ closure (U t.val.2.1) ∩ closure (U t.val.2.2) := by
  ext x; constructor
  · rintro ⟨a,b,e,hab,hae,hbe,ha,hb,he⟩
    exact mem_iUnion.2 ⟨⟨(a,b,e),hab,hae,hbe⟩,⟨ha,hb⟩,he⟩
  · intro h;rcases mem_iUnion.1 h with ⟨t,hx⟩
    exact ⟨_,_,_,t.prop.1,t.prop.2.1,t.prop.2.2,hx.1.1,hx.1.2,hx.2⟩

theorem isClosed_tripleLocus (U : Fin 5 → Set ℂ) : IsClosed (tripleLocus U) := by
  rw [tripleLocus_eq];exact isClosed_iUnion_of_finite fun _ => (isClosed_closure.inter isClosed_closure).inter isClosed_closure

theorem isTotallyDisconnected_tripleLocus (U : Fin 5 → Set ℂ) (hO : ∀ i, IsOpen (U i))
    (c : ℂ → Fin 5) (hc : ∀ x y : ℂ, ‖x-y‖=1 → c x ≠ c y)
    (hcU : ∀ i x, x ∈ U i → c x = i) (hcl : ∀ x, x ∈ closure (U (c x)))
    (binary : ∀ (V : Set ℂ), IsOpen V → ∀ a b : Fin 5, (∀ z∈V, c z = a ∨ c z = b) →
       ∀ x∈V, ∀ y∈V, ‖x-y‖=1 → ContinuousAt c x) : IsTotallyDisconnected (tripleLocus U) := by
  rw [tripleLocus_eq]
  refine isTotallyDisconnected_iUnion_closed _ (fun t => (isClosed_closure.inter isClosed_closure).inter isClosed_closure) ?_
  intro t W hW hcon p hp q hq
  exact tripleDust_subsingleton U hO c hc hcU hcl binary t.prop.1 t.prop.2.1 t.prop.2.2
    W W W hcon hcon hcon (fun x hx => (hW hx).1.1) (fun x hx => (hW hx).1.2) (fun x hx => (hW hx).2)
    ⟨⟨hp,hp⟩,hp⟩ ⟨⟨hq,hq⟩,hq⟩

/-- Convert the eventual constancy conclusion of `binary_locally_constant` to the
function required by `isTotallyDisconnected_tripleLocus`. -/
theorem tripleDust_binary (c : ℂ → Fin 5)
    (hev : ∀ {a b : Fin 5} {p y : ℂ}, dist y p = 1 →
      (∀ᶠ q in 𝓝 p, c q ∈ ({a,b} : Set (Fin 5))) →
      (∀ᶠ q in 𝓝 y, c q ∈ ({a,b} : Set (Fin 5))) →
      ∃ k, ∀ᶠ q in 𝓝 p, c q = k) :
    ∀ (V : Set ℂ), IsOpen V → ∀ a b : Fin 5, (∀ z∈V, c z = a ∨ c z = b) →
       ∀ x∈V, ∀ y∈V, ‖x-y‖=1 → ContinuousAt c x := by
  intro V ho a b hab x hx y hy he
  have h (z : ℂ) (hz : z∈V) : ∀ᶠ q in 𝓝 z, c q∈({a,b} : Set (Fin 5)) := by
    filter_upwards [ho.mem_nhds hz] with q hq; simpa using hab q hq
  obtain ⟨k,hk⟩ := hev (by rwa [dist_comm,dist_eq_norm]) (h x hx) (h y hy)
  exact continuousAt_const.congr_of_eventuallyEq hk

end HN
