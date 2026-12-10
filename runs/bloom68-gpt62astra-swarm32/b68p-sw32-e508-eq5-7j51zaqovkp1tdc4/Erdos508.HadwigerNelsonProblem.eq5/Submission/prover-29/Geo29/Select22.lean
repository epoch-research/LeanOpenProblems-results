import FormalConjecturesUtil
/-! Normalize intrinsic regular-open saturated circle masks to the two-selector
radian coordinates of the lens theorem. No mask regularity beyond the hypotheses. -/
namespace Select22
open Set Filter Topology
noncomputable section

abbrev step : ℝ := Real.pi / 3
abbrev turn : Circle := Circle.exp step

/-- Occupied angular arcs of a closed hue. -/
def mask (K : Set ℂ) (p : ℂ) : Set Circle := interior {u | p+(u:ℂ) ∈ K}

/-- Intrinsic interface sufficient to use a separated-hues angular contradiction. -/
structure Sat (K : Set ℂ) (p : ℂ) : Prop where
  nonempty : (mask K p).Nonempty
  double (u : Circle) : u*(turn*turn) ∈ mask K p ↔ u ∈ mask K p
  gap (u : Circle) : u ∈ mask K p → u*turn ∉ mask K p
  rise (u : Circle) : p+(u:ℂ) ∉ K → u*turn ∈ mask K p

/-- A transverse tip: the unit circle of `y` hits an occupied open subarc centered
at `p`, with distinct nontangent centers. Thus `y` must not be in that hue. -/
def Tip (K : Set ℂ) : Prop := ∀ p (u : Circle), u ∈ mask K p → ∀ y : ℂ,
    0 < ‖y-p‖ → ‖y-p‖ < 2 → ‖y-(p+(u:ℂ))‖=1 → y ∉ K

private theorem reg_mask {K : Set ℂ} (hc : IsClosed K) (p : ℂ) :
    interior (closure (mask K p)) = mask K p := by
  apply le_antisymm
  · apply interior_mono
    have hz : IsClosed {u:Circle | p+(u:ℂ)∈K} := hc.preimage (by fun_prop)
    exact closure_minimal interior_subset hz
  · exact interior_maximal subset_closure isOpen_interior

/-- A one-step equivalence with regular complement already gives all the `Sat` fields. -/
theorem sat_of_toggle {K : Set ℂ} (hc : IsClosed K) (p : ℂ)
    (hn : (mask K p).Nonempty)
    (ht : ∀ u : Circle, u*turn ∈ mask K p ↔ u ∈ interior (mask K p)ᶜ) : Sat K p := by
  let H := mask K p
  let f : Circle ≃ₜ Circle := Homeomorph.mulRight turn
  have he : f ⁻¹' H = interior Hᶜ := Set.ext ht
  have hi : f ⁻¹' interior Hᶜ = interior ((interior Hᶜ)ᶜ) := by
    rw [f.preimage_interior,Set.preimage_compl,he]
  have hr : interior ((interior Hᶜ)ᶜ) = H := by rw [← closure_eq_compl_interior_compl]; exact reg_mask hc p
  refine ⟨hn, fun u => ?_, fun u hu h => (interior_subset ((ht u).mp h)) hu, fun u hu => (ht u).mpr ?_⟩
  · rw [← mul_assoc,ht]
    change u ∈ f ⁻¹' interior Hᶜ ↔ u ∈ H
    rw [hi,hr]
  · apply interior_mono (Set.compl_subset_compl.mpr (interior_subset : mask K p ⊆ _))
    have hz : IsClosed {u:Circle | p+(u:ℂ)∈K} := hc.preimage (by fun_prop)
    exact hz.isOpen_compl.interior_eq.symm ▸ hu

/-- Equivalent input written as a forward image, useful with a rotation action. -/
theorem sat_of_image {K : Set ℂ} (hc : IsClosed K) (p : ℂ)
    (hn : (mask K p).Nonempty)
    (him : (fun u : Circle => u*turn) '' mask K p = interior (mask K p)ᶜ) : Sat K p := by
  let f : Circle ≃ₜ Circle := Homeomorph.mulRight turn
  change f '' mask K p = interior (mask K p)ᶜ at him
  have hb : f '' interior (mask K p)ᶜ = mask K p := by
    rw [f.image_interior, f.image_compl, him, ←closure_eq_compl_interior_compl, reg_mask hc p]
  apply sat_of_toggle hc p hn; intro u
  change u ∈ f ⁻¹' (mask K p) ↔ _
  exact Set.ext_iff.mp (show f ⁻¹' mask K p = interior (mask K p)ᶜ from
    (congrArg (fun S : Set Circle => f ⁻¹' S) hb.symm).trans (f.preimage_image _)) u

/-- The conclusion of the expansion theorem, expressed without a dependency on its
concrete module path (invoke `ShellLens10.interior_empty` on the packed fields). -/
def LensBound : Prop := ∀ (d : ℝ), 0<d → d<1 → ∀ A : Bool → Set ℝ,
    (∀ i, Function.Periodic (fun t => t∈A i) (2*step)) →
    (∀ i t, t ∈ A i → t+step ∉ A i) →
    (∀ i t, t ∈ A i → ∀ s : ℝ, ‖(d:ℂ) - Circle.exp t - Circle.exp s‖=1 → s+step∈A (!i)) →
    ∀ i, interior (A i) = ∅

private theorem across {K : Set ℂ} (tip : Tip K) {p q : ℂ} (hq : Sat K q)
    (a : Circle) (d : ℝ) (hd : 0<d) (hd' : d<1) (hpq : q=p+(a:ℂ)*(d:ℂ))
    (t s : ℝ) (ht : a * Circle.exp t ∈ mask K p) (he : ‖(d:ℂ)-Circle.exp t-Circle.exp s‖=1) :
    (-a)*Circle.exp (s+step) ∈ mask K q := by
  rw [Circle.exp_add, ← mul_assoc]; apply hq.rise
  apply tip p _ ht
  · rw [hpq, Circle.coe_mul, Circle.coe_neg]
    rw [show p+(a:ℂ)*(d:ℂ)+(-(a:ℂ))*(Circle.exp s:ℂ)-p = (a:ℂ)*((d:ℂ)-(Circle.exp s:ℂ)) by ring]
    rw [norm_mul, Circle.norm_coe, one_mul]
    apply norm_pos_iff.mpr; intro hz
    have e := congrArg norm (sub_eq_zero.mp hz)
    simp [Real.norm_eq_abs,abs_of_pos hd] at e; linarith
  · rw [hpq,Circle.coe_mul,Circle.coe_neg]
    rw [show p+(a:ℂ)*(d:ℂ)+(-(a:ℂ))*(Circle.exp s:ℂ)-p = (a:ℂ)*((d:ℂ)-(Circle.exp s:ℂ)) by ring]
    rw [norm_mul,Circle.norm_coe,one_mul]; calc
      _ ≤ ‖(d:ℂ)‖+‖(Circle.exp s:ℂ)‖ := norm_sub_le _ _
      _ < _ := by simp [Real.norm_eq_abs,abs_of_pos hd]; linarith
  · rw [hpq,Circle.coe_mul,Circle.coe_mul,Circle.coe_neg]
    rw [show p+(a:ℂ)*(d:ℂ)+(-(a:ℂ))*(Circle.exp s:ℂ)-(p+(a:ℂ)*(Circle.exp t:ℂ)) =
      (a:ℂ)*((d:ℂ)-Circle.exp t-Circle.exp s) by ring, norm_mul,Circle.norm_coe,one_mul,he]

/-- If both centers are saturated for this hue, either they coincide or are at
least a unit apart. The normalization handles reflection of the second copy. -/
theorem separated (L : LensBound) {K : Set ℂ} (tip : Tip K) {p q : ℂ}
    (hp : Sat K p) (hq : Sat K q) (h : dist p q < 1) : q=p := by
  by_contra hne
  let d : ℝ := ‖q-p‖
  have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hd' : d<1 := by simpa [d,dist_eq_norm,norm_sub_rev] using h
  let a : Circle := ⟨(q-p)/(d:ℂ),by
    change (q-p)/(d:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,div_self hd.ne']⟩
  have hpq : q=p+(a:ℂ)*(d:ℂ) := by
    change q=p+(q-p)/(d:ℂ)*(d:ℂ)
    rw [div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]; ring
  have hqp : p=q+(-a:Circle)*(d:ℂ) := by push_cast; linear_combination -hpq
  let A (i : Bool) : Set ℝ := if i then
      {s | (-a)*Circle.exp s ∈ mask K q} else {s | a*Circle.exp s ∈ mask K p}
  have hper (z : Circle) (x : ℂ) (hx : Sat K x) :
      Function.Periodic (fun t=> z*Circle.exp t ∈ mask K x) (2*step) := by
    intro t; apply propext
    change z*Circle.exp (t+2*step) ∈ _ ↔ _
    rw [two_mul, Circle.exp_add, Circle.exp_add, ← mul_assoc]; exact hx.double _
  have hgap (z : Circle) (x : ℂ) (hx : Sat K x) (t : ℝ) :
      z*Circle.exp t ∈ mask K x → z*Circle.exp (t+step) ∉ mask K x := by
    rw [Circle.exp_add, ← mul_assoc]; exact hx.gap _
  have h0 := L d hd hd' A (fun i => by cases i <;> [exact hper _ _ hp;exact hper _ _ hq])
    (fun i => by cases i <;> [exact hgap _ _ hp;exact hgap _ _ hq]) (fun i => by
      cases i
      · exact fun t ht s he => across tip hq a d hd hd' hpq t s ht he
      · intro t ht s he
        simpa [A] using across tip hp (-a) d hd hd' hqp t s ht he) false
  have hOpen : IsOpen (A false) := isOpen_interior.preimage (by fun_prop : Continuous (fun t:ℝ=>a*Circle.exp t))
  have hn : (A false).Nonempty := by
    obtain ⟨w,hw⟩ := hp.nonempty
    obtain ⟨t,ht⟩ := Circle.exp_surjective (a⁻¹*w)
    exact ⟨t, show a*Circle.exp t ∈ mask K p from by rw [ht]; simpa⟩
  rw [hOpen.interior_eq] at h0; exact hn.ne_empty h0

theorem isolated (L : LensBound) {K : Set ℂ} (tip : Tip K) {p : ℂ} (hp : Sat K p) :
    ∀ᶠ q in 𝓝 p, Sat K q → q=p := by
  filter_upwards [Metric.ball_mem_nhds p (show (0:ℝ)<1 by norm_num)] with q hq hs
  exact separated L tip hp hs (by rwa [dist_comm])
end
end Select22
#print axioms Select22.sat_of_toggle
#print axioms Select22.isolated
