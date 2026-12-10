import Mathlib

noncomputable section
open Set Filter Metric Topology Function
namespace Shell20

/-- An open partial coloring whose closures cover the plane. Only the independent-set
property of each open class is relevant to the shell geometry. -/
structure Cover (ι : Type*) where
  O : ι → Set ℂ
  opn : ∀ i, IsOpen (O i)
  ind : ∀ i, ∀ x ∈ O i, ∀ y ∈ O i, dist x y ≠ 1
  cov : ∀ p, ∃ i, p ∈ closure (O i)

namespace Cover
variable {ι : Type*} (C : Cover ι)
abbrev K (i : ι) : Set ℂ := closure (C.O i)
lemma Oavoid (i : ι) {x y : ℂ} (hx : x ∈ C.O i) (hy : y ∈ C.K i) : dist x y ≠ 1 := by
  intro h
  have he : ∀ᶠ z in 𝓝 y, x + (z-y) ∈ C.O i := by
    have hc : Continuous (fun z : ℂ => x + (z-y)) := by fun_prop
    exact (hc.tendsto y) (by simpa using (C.opn i).mem_nhds hx)
  have hfreq := mem_closure_iff_frequently.mp hy
  obtain ⟨z, hz1, hz2⟩ := (hfreq.and_eventually he).exists
  apply C.ind _ _ hz2 z hz1
  simpa [dist_eq_norm, show x+(z-y)-z=x-y by abel] using h

lemma interiorAvoid (i : ι) {x y : ℂ} (hx : x ∈ interior (C.K i)) (hy : y ∈ C.K i) :
    dist x y ≠ 1 := by
  intro h
  have he : ∀ᶠ z in 𝓝 y, x + (z-y) ∈ C.K i := by
    have hc : Continuous (fun z : ℂ => x + (z-y)) := by fun_prop
    exact (hc.tendsto y) (by simpa using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨z,hz1,hz2⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually he).exists
  apply C.Oavoid _ hz1 hz2
  rw [dist_comm]
  simpa [dist_eq_norm, show x+(z-y)-z=x-y by abel] using h

/-- A supported continuum crossing a unit circle strictly excludes the center. -/
theorem strictSweep (i : ι) {S : Set ℂ} (hS : IsPreconnected S) (hK : S ⊆ C.K i)
    {x y q : ℂ} (hx : x ∈ S) (hy : y ∈ S) (h₁ : dist x q < 1) (h₂ : 1 < dist y q) : q ∉ C.K i := by
  intro hq
  have e₁ : ∀ᶠ z in 𝓝 q, dist x z < 1 := (continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const h₁
  have e₂ : ∀ᶠ z in 𝓝 q, 1 < dist y z := continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt h₂
  obtain ⟨z, hz, ha, hb⟩ := ((mem_closure_iff_frequently.mp hq).and_eventually (e₁.and e₂)).exists
  obtain ⟨v, hv, he⟩ := hS.intermediate_value hx hy (f := fun w => dist w z)
    (continuous_id.dist continuous_const).continuousOn ⟨ha.le,hb.le⟩
  exact C.Oavoid i hz (hK hv) ((dist_comm z v).trans he)

lemma isReal_circle {a : Circle} (h : (a : ℂ).im = 0) : a = 1 ∨ a = -1 := by
  have H := a.normSq_coe
  rw [Complex.normSq_apply, h, zero_mul, add_zero, ← sq] at H
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (show (a : ℂ).re ^ 2 = (1 : ℝ) ^ 2 by simpa using H) with e|e
  · exact Or.inl <| Circle.ext <| Complex.ext (by simpa) (by simpa)
  · exact Or.inr <| Circle.ext <| Complex.ext (by simpa) (by simpa)

/-- The square distance profile along a rotation has a nonzero derivative whenever
its two unit directions are nonparallel. -/
private lemma crossing_deriv (a : Circle) :
    HasDerivAt (fun t : ℝ => ‖(Circle.exp t : ℂ) - 1 - (a:ℂ)‖ ^ 2) (-2 * (a:ℂ).im) 0 := by
  have hh : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
  have h := ((hh.sub_const 1).sub_const (a : ℂ)).norm_sq
  convert h using 1
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.mul_re, RCLike.re_to_complex]

/-- A supported open arc at `p+u` excludes every transverse tip `p+u+v`.
No coloring or density assumptions are made about individual arc points. -/
theorem tip (i : ι) {p : ℂ} {u v : Circle}
    (hu : ∀ᶠ w : Circle in 𝓝 u, p + (w:ℂ) ∈ C.K i)
    (h₁ : v ≠ u) (h₂ : v ≠ -u) : p + (u:ℂ) + (v:ℂ) ∉ C.K i := by
  let a := v / u
  have ha : (a : ℂ).im ≠ 0 := by
    intro hz
    rcases isReal_circle hz with e|e
    · exact h₁ (div_eq_one.mp e)
    · apply h₂
      have e' := (div_eq_iff_eq_mul.mp e)
      simpa using e'
  let D := fun t : ℝ => ‖(Circle.exp t : ℂ) - 1 - (a:ℂ)‖ ^ 2
  have hd : HasDerivAt D (-2 * (a : ℂ).im) 0 := crossing_deriv _
  have dn : -2 * (a : ℂ).im ≠ 0 := mul_ne_zero (by norm_num) ha
  have d0 : D 0 = 1 := by simp [D, Circle.norm_coe]
  have hE : ∀ᶠ t in 𝓝 (0 : ℝ), p + ((Circle.exp t * u : Circle) : ℂ) ∈ C.K i := by
    have hc := (Circle.exp.continuous.mul_const u).tendsto 0
    have hc' : Tendsto (fun t => Circle.exp t * u) (𝓝 0) (𝓝 u) := by simpa using hc
    exact hc'.eventually hu
  obtain ⟨ε, he, hsmall⟩ := Metric.mem_nhds_iff.mp hE
  let B : Set ℝ := ball 0 ε
  have h0 : B ∈ 𝓝 0 := ball_mem_nhds 0 he
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ B, D s < 1 := by
    by_contra! h
    apply dn
    exact (show IsLocalMin D 0 from Filter.mem_of_superset h0 fun s hs => d0 ▸ h s hs).hasDerivAt_eq_zero hd
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ B, 1 < D t := by
    by_contra! h
    apply dn
    exact (show IsLocalMax D 0 from Filter.mem_of_superset h0 fun s hs => d0 ▸ h s hs).hasDerivAt_eq_zero hd
  let A := fun t : ℝ => p + ((Circle.exp t * u : Circle) : ℂ)
  have heq t : dist (A t) (p + (u:ℂ) + (v:ℂ)) ^ 2 = D t := by
    have eq : A t - (p + (u:ℂ) + (v:ℂ)) = ((Circle.exp t:ℂ)-1-(a:ℂ))*(u:ℂ) := by
      dsimp [A,a]; rw [sub_mul, div_mul_cancel₀ _ (Circle.coe_ne_zero _)]; ring
    rw [dist_eq_norm, eq, norm_mul, Circle.norm_coe, mul_one]
  refine C.strictSweep i (S := A '' B) ?_ ?_ (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) ?_ ?_
  · apply (convex_ball _ _ : Convex ℝ B).isPreconnected.image
    dsimp [A]; fun_prop
  · rintro _ ⟨r, hr, rfl⟩; exact hsmall hr
  · rw [← heq] at hs'; nlinarith [show 0 ≤ dist (A s) (p+(u:ℂ)+(v:ℂ)) from dist_nonneg]
  · rw [← heq] at ht'; nlinarith [show 0 ≤ dist (A t) (p+(u:ℂ)+(v:ℂ)) from dist_nonneg]
end Cover
end Shell20

noncomputable section
open Set Filter Topology Function
namespace Shell20

/-- A sixth turn and its powers. -/
def ζ := Circle.exp (Real.pi/3)
lemma re_ζ : (ζ:ℂ).re = 1/2 := by rw [ζ, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]
lemma pow3_ζ : ζ^3 = -1 := by
  rw [ζ, ← Circle.exp_natCast_mul]; apply Circle.ext
  rw [show ((3:ℕ):ℝ)*(Real.pi/3)=Real.pi by push_cast; ring, Circle.coe_exp, Complex.exp_pi_mul_I]; simp
lemma pow6_ζ : ζ^6=1 := by rw [show 6=3*2 by decide, pow_mul, pow3_ζ]; simp
lemma sq_ζ : ((ζ^2 : Circle) : ℂ) = (ζ:ℂ)-1 := by
  have hn : (ζ:ℂ) + 1 ≠ 0 := by
    intro he; have := congrArg Complex.re he; simp [re_ζ] at this; norm_num at this
  have h : (ζ:ℂ)^3 = -1 := by simpa only [Circle.coe_pow, Circle.coe_neg, Circle.coe_one] using congrArg (fun u:Circle => (u:ℂ)) pow3_ζ
  change (ζ:ℂ)^2 = (ζ:ℂ)-1
  have he : ((ζ:ℂ)^2 - ζ + 1)*((ζ:ℂ)+1)=0 := by ring_nf at *; linear_combination h
  linear_combination (mul_eq_zero.mp he).resolve_right hn

def wheel (j : Fin 6) := ζ ^ (j:ℕ)
lemma wheel_add (j k:Fin 6) : wheel (j+k) = wheel j * wheel k := by
  change ζ^(((j:ℕ)+(k:ℕ))%6) = ζ^(j:ℕ)*ζ^(k:ℕ)
  rw [← pow_add]
  generalize (j:ℕ)+(k:ℕ)=n
  conv_rhs => rw [← Nat.mod_add_div n 6, pow_add, pow_mul, pow6_ζ, one_pow, mul_one]
@[simp] lemma wheel_zero : wheel 0=1 := rfl
@[simp] lemma wheel_one : wheel 1=ζ := by simp [wheel]
@[simp] lemma wheel_three : wheel 3 = -1 := pow3_ζ

namespace Cover
variable {ι : Type*} [Fintype ι] (C:Cover ι)

def I (x:ℂ) : Finset ι := by classical exact Finset.univ.filter fun i => x∈C.K i
@[simp] lemma mem_I {i:ι} {x:ℂ} : i∈C.I x ↔ x∈C.K i := by classical simp [I]
lemma I_nemp (x:ℂ) : (C.I x).Nonempty := by obtain ⟨i,hi⟩:=C.cov x; exact ⟨i,C.mem_I.mpr hi⟩
lemma upper (p:ℂ) : ∀ᶠ q in 𝓝 p, C.I q ⊆ C.I p := by
  classical
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi:i∈C.I p
  · exact .of_forall fun _ _ => hi
  · have he : ∀ᶠ q in 𝓝 p, q∉C.K i := isClosed_closure.isOpen_compl.mem_nhds (by simpa using hi)
    filter_upwards [he] with q hq h; exact (hq (C.mem_I.mp h)).elim

abbrev L (p:ℂ) (u:Circle) := C.I (p+(u:ℂ))
/-- Generic here always means an open dense set of directions, not full arclength. -/
def stable (p:ℂ) := {u:Circle | ∀ᶠ w in 𝓝 u, C.L p w = C.L p u}
lemma stable_open (p:ℂ) : IsOpen (C.stable p) := by
  refine isOpen_iff_eventually.mpr ?_
  intro u hu
  change ∀ᶠ w in 𝓝 u, C.L p w = C.L p u at hu
  filter_upwards [eventually_eventually_nhds.mpr hu,hu] with w hw hw'
  exact hw.mono fun z hz => hz.trans hw'.symm
lemma stable_dense (p:ℂ) : Dense (C.stable p) := by
  classical
  let F := fun i:ι => {w:Circle | p+(w:ℂ) ∈ C.K i}
  have hF i : IsClosed (F i) := isClosed_closure.preimage (show Continuous (fun w:Circle=>p+(w:ℂ)) by fun_prop)
  have de : Dense (⋂ i, (frontier (F i))ᶜ) := dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    (fun i => (interior_eq_empty_iff_dense_compl).mp (interior_frontier (hF i)))
  apply de.mono
  intro u hu
  have e (i:ι) : ∀ᶠ w in 𝓝 u, w ∈ F i ↔ u ∈ F i := by
    have h : u ∈ (frontier (F i))ᶜ := mem_iInter.mp hu i
    rw [compl_frontier_eq_union_interior] at h
    rcases h with h|h
    · exact Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp h : ∀ᶠ w in 𝓝 u, w∈F i)  fun _ hw => iff_of_true hw (interior_subset h)
    · exact Filter.Eventually.mono (mem_interior_iff_mem_nhds.mp h : ∀ᶠ w in 𝓝 u, w∉F i)  fun _ hw => iff_of_false hw (interior_subset h)
  filter_upwards [Filter.eventually_all.mpr e] with w ew
  exact Finset.ext fun i => by simpa [L,F] using ew i

def good (p:ℂ) := ⋂ j:Fin 6, (fun u=>wheel j * u) ⁻¹' C.stable p
lemma good_dense (p:ℂ) : Dense (C.good p) := dense_iInter_of_isOpen
  (fun _ => (C.stable_open p).preimage (continuous_const.mul continuous_id))
  (fun _ => (C.stable_dense p).preimage (isOpenMap_mul_left _))
lemma good_wheel {p:ℂ} {u:Circle} (hg:u∈C.good p) (j:Fin 6) : wheel j * u∈C.stable p := mem_iInter.mp hg j
lemma good_stable {p:ℂ} {u:Circle} (hg:u∈C.good p) : u∈C.stable p := by simpa using C.good_wheel hg 0
lemma stable_at {p:ℂ} {u:Circle} (hu:u∈C.stable p) {i:ι} (hi:i∈C.L p u) : ∀ᶠ w : Circle in 𝓝 u, p+(w:ℂ)∈C.K i :=
  Filter.Eventually.mono hu fun w hw => C.mem_I.mp (hw.symm ▸ hi : i∈C.L p w)

def T := {x:ℂ | 3 ≤ (C.I x).card}

lemma card_L {p:ℂ} {u:Circle} (hu:u∈C.stable p) (hT:IsTotallyDisconnected C.T) : (C.L p u).card ≤ 2 := by
  by_contra! h
  have hh : ∀ᶠ w : Circle in 𝓝 u, p+(w:ℂ)∈C.T := Filter.Eventually.mono hu fun w hw => by
    change 3 ≤ (C.L p w).card; rw [hw]; omega
  let A := fun t:ℝ => Circle.exp t * u
  have hc : Continuous A := Circle.exp.continuous.mul_const _
  have e : Tendsto A (𝓝 0) (𝓝 u) := by simpa [A] using (hc.tendsto 0)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (e.eventually hh)
  let B : Set ℝ := Metric.ball 0 r
  let f := fun t:ℝ=>p+(A t:ℂ)
  have hf : Continuous f := by dsimp [f]; exact continuous_const.add (continuous_subtype_val.comp hc)
  have ss := hT (f '' B) (by rintro z ⟨b,hb,rfl⟩; exact hsub hb) ((convex_ball _ _ : Convex ℝ B).isPreconnected.image _ hf.continuousOn)
  have l : ∀ᶠ t in 𝓝 0, (Circle.exp t:ℂ) = 1 := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with t ht
    have eq := ss (mem_image_of_mem f ht) (mem_image_of_mem f (Metric.mem_ball_self hr))
    simpa [f,A] using eq
  have der : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) Complex.I 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp)
  have : HasDerivAt (fun _ : ℝ => (1:ℂ)) Complex.I 0 := der.congr_of_eventuallyEq (Filter.Eventually.mono l fun _ he => he.symm)
  exact Complex.I_ne_zero (this.unique (hasDerivAt_const 0 (1:ℂ)))

lemma central_not_singleton {p:ℂ} {u:Circle} {i:ι} [DecidableEq ι] (hi:i∈C.I p) : C.L p u ≠ {i} := by
  intro he
  have e : ∀ᶠ q in 𝓝 (p+(u:ℂ)), q∈C.K i := by
    filter_upwards [C.upper (p+(u:ℂ))] with q hq
    obtain ⟨j,hj⟩ := C.I_nemp q
    have : j∈({i}:Finset ι) := he ▸ hq hj
    simpa [Finset.mem_singleton.mp this] using hj
  apply C.interiorAvoid i (mem_interior_iff_mem_nhds.mpr e) (C.mem_I.mp hi)
  simp [dist_eq_norm, Circle.norm_coe]

lemma tipLists {p:ℂ} {u v : Circle} (hu:u∈C.stable p) (h₁:v≠u) (h₂:v≠-u) :
    Disjoint (C.L p u) (C.I (p+(u:ℂ)+(v:ℂ))) :=
  Finset.disjoint_left.mpr fun i hi hz => C.tip i (C.stable_at hu hi) h₁ h₂ (C.mem_I.mp hz)

lemma adj_disjoint {p:ℂ} {u:Circle} (hu:u∈C.stable p) : Disjoint (C.L p u) (C.L p (ζ*u)) := by
  have h₁ : ζ^2 * u ≠ u := by
    intro e; have e' := mul_right_cancel (show ζ^2*u=1*u by simpa using e)
    have : ((ζ^2:Circle):ℂ) = 1 := by simp [e']
    rw [sq_ζ] at this; have hf:=congrArg Complex.re this; norm_num [re_ζ] at hf
  have h₂ : ζ^2 * u ≠ -u := by
    intro e
    have e' := mul_right_cancel (b:=u) (show ζ^2*u=(-1)*u by simpa using e)
    have he : ((ζ^2:Circle):ℂ) = -1 := by simp [e']
    rw [sq_ζ] at he; have hf:=congrArg Complex.re he; norm_num [re_ζ] at hf
  have hh:=C.tipLists hu h₁ h₂
  have he : p + (u:ℂ) + ((ζ^2*u:Circle):ℂ) = p+((ζ*u:Circle):ℂ) := by rw [Circle.coe_mul, Circle.coe_mul, sq_ζ]; ring
  rwa [he] at hh
end Cover
end Shell20

noncomputable section
open Set Filter Topology Function
namespace Shell20
-- These local instances only supply generic nonempty small arcs on the unit circle.
local instance circ_nontrivial : Nontrivial Circle := ⟨_,_, Circle.exp_pi_ne_one⟩

lemma turn_ne (u:Circle) : ζ*u ≠ u ∧ ζ*u ≠ -u := by
  constructor <;> intro e
  · have ee := mul_right_cancel (show ζ*u=1*u by simpa using e)
    have he : (ζ:ℂ) = 1 := by simp [ee]
    have := congrArg Complex.re he; norm_num [re_ζ] at this
  · have ee := mul_right_cancel (show ζ*u=(-1)*u by simpa using e)
    have he : (ζ:ℂ) = -1 := by simp [ee]
    have := congrArg Complex.re he; norm_num [re_ζ] at this

lemma exhausted {a b : Finset (Fin 5)} {i : Fin 5} (ha:a.card=2)(hb:b.card=2)(hab:Disjoint a b)
    (hia:i∉a)(hib:i∉b) : a ∪ b = {i}ᶜ := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; rw [Finset.mem_compl,Finset.mem_singleton]; rintro rfl
    exact (Finset.mem_union.mp hx).elim hia hib
  · rw [Finset.card_union_of_disjoint hab, ha,hb, Finset.card_compl]; simp

namespace Cover
variable (C:Cover (Fin 5)) {p:ℂ}
lemma rank5_two (hT:IsTotallyDisconnected C.T) (hp:C.I p=Finset.univ) {u:Circle} (hu:u∈C.stable p) : (C.L p u).card=2 := by
  have h1 := (C.I_nemp (p+(u:ℂ))).card_pos
  have h2 := C.card_L hu hT
  by_contra he
  have h1': (C.L p u).card=1 := by change 0<(C.L p u).card at h1; omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1'
  exact C.central_not_singleton (u:=u) (i:=i) (by simp [hp]) hi

/-- Every hue meets the shell of a full-rank center. Otherwise the tips of a dense
set of adjacent pairs force a large monochromatic circle in its closure. -/
lemma rank5_hue (hT:IsTotallyDisconnected C.T) (hp:C.I p=Finset.univ) (i : Fin 5) : ∃u:Circle,i∈C.L p u := by
  by_contra! h
  let tip := fun u:Circle=>p+(u:ℂ)+((ζ*u:Circle):ℂ)
  have hc:Continuous tip := by dsimp [tip]; fun_prop
  have gd : ∀u∈C.good p,tip u∈C.K i := by
    intro u hu
    have hs := C.good_stable hu
    have ht : ζ*u∈C.stable p := by simpa using C.good_wheel hu 1
    have hj:=exhausted (C.rank5_two hT hp hs) (C.rank5_two hT hp ht) (C.adj_disjoint hs) (h _) (h _)
    obtain ⟨j,hj'⟩:=C.cov (tip u)
    have he₁ := Finset.disjoint_left.mp (C.tipLists hs (turn_ne u).1 (turn_ne u).2)
    have he₂ := Finset.disjoint_left.mp (C.tipLists (v:=u) ht (turn_ne u).1.symm (fun h => (turn_ne u).2 ((neg_eq_iff_eq_neg).mp h.symm)))
    have hj₁:j∉C.L p u := fun hh=>he₁ hh (C.mem_I.mpr hj')
    have hj₂:j∉C.L p (ζ*u) := fun hh=>he₂ hh (C.mem_I.mpr (by simpa [tip,add_right_comm] using hj'))
    have : j=i := by
      by_contra ne
      have hh:j∈C.L p u ∪ C.L p (ζ*u) := by rw [hj]; simpa using ne
      exact (Finset.mem_union.mp hh).elim hj₁ hj₂
    exact this ▸ hj'
  have allu : ∀ u:Circle, tip u ∈ C.K i := by
    have eq : closure (C.good p) = univ := (C.good_dense p).closure_eq
    intro u
    exact (closure_minimal (show C.good p ⊆ tip ⁻¹' C.K i from gd) (isClosed_closure.preimage hc)) (eq ▸ mem_univ u)
  have dst : 1 < dist (tip (-1)) (tip 1) := by
    rw [dist_eq_norm]; dsimp [tip]; simp only [Circle.coe_mul, Circle.coe_one, Circle.coe_neg, mul_neg, mul_one]
    have he : p+ -1 + -(ζ:ℂ) - (p+1+(ζ:ℂ)) = -2*(1+(ζ:ℂ)) := by ring
    rw [he]; have bound:=Complex.abs_re_le_norm (-2*(1+(ζ:ℂ)))
    norm_num [Complex.mul_re,re_ζ] at bound ⊢; linarith
  exact C.strictSweep i (isPreconnected_range hc) (Set.range_subset_iff.mpr allu) (mem_range_self (1:Circle))
    (mem_range_self (-1:Circle)) (by simp) dst (allu _)

/-- Two opposite stable lists at a full-rank center must meet. The second use of
`tip` at a translated base eliminates the entire remaining shell hue. -/
lemma rank5_opp (hT:IsTotallyDisconnected C.T) (hp:C.I p=Finset.univ) {u:Circle}
    (hu:u∈C.stable p) (hv:-u∈C.stable p) : ¬ Disjoint (C.L p u) (C.L p (-u)) := by
  intro hd
  let A := C.L p u
  let B := C.L p (-u)
  have hc : ((A ∪ B)ᶜ).card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hd,C.rank5_two hT hp hu,C.rank5_two hT hp hv]; decide
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hc
  obtain ⟨k,hk⟩ := C.rank5_hue hT hp i
  have ha : ∀ᶠ w:Circle in 𝓝 u, w∈C.stable p ∧ C.L p w=A := Filter.Eventually.and ((C.stable_open _).mem_nhds hu) hu
  have hb : ∀ᶠ w:Circle in 𝓝 u, -w∈C.stable p ∧ C.L p (-w)=B := by
    exact (continuous_neg.tendsto u).eventually (Filter.Eventually.and ((C.stable_open _).mem_nhds hv) hv)
  have dd : Dense (({k}ᶜ : Set Circle) ∩ {-k}ᶜ) := (dense_compl_singleton k).inter_of_isOpen_right (dense_compl_singleton _) isOpen_compl_singleton
  obtain ⟨w,⟨wk₁,wk₂⟩,⟨ws,wa⟩,wbs,wb⟩:=dd.inter_nhds_nonempty (ha.and hb)
  have ex : ∀ᶠ z:Circle in 𝓝 w,p-(w:ℂ)+(z:ℂ)∈C.K i := by
    have wq : ∀ᶠ z:Circle in 𝓝 w, z ≠ -w := isOpen_compl_singleton.mem_nhds (Ne.symm (Circle.neg_ne_self _))
    filter_upwards [ws,(C.stable_open _).mem_nhds ws,wq] with z hz hs hn
    by_cases hzw : z=w
    · subst z; simpa using (C.mem_I (i:=i) (x:=p)).mp (by simp [hp])
    · let m:=p-(w:ℂ)+(z:ℂ)
      obtain ⟨j,hj⟩:=C.cov m
      have hj':j∉A ∪ B := by
        rw [←wa,←hz,←wb,Finset.mem_union]
        rintro (hh|hh)
        · exact Finset.disjoint_left.mp (C.tipLists hs hn.symm (by simpa using Ne.symm hzw)) hh (C.mem_I.mpr (by simpa [m,sub_eq_add_neg,add_right_comm] using hj))
        · exact Finset.disjoint_left.mp (C.tipLists wbs hn (by simpa using hzw)) hh (C.mem_I.mpr (by simpa [m,sub_eq_add_neg] using hj))
      have hij : j=i := Finset.mem_singleton.mp (hi ▸ Finset.mem_compl.mpr hj')
      exact hij ▸ hj
  have wt₁ : k≠w := Ne.symm (fun e => wk₁ e)
  have wt₂ : k≠-w := fun e=> wk₂ (show w= -k from by simp [e])
  have ff:=C.tip i ex wt₁ wt₂
  apply ff
  simpa using C.mem_I.mp hk

end Cover
end Shell20

noncomputable section
open Set Filter Topology Function SimpleGraph
namespace Shell20

/-- Combinatorics of the six fixed directions at a fivefold junction. -/
lemma six_injective (W:Fin 6 → Finset (Fin 5))
    (hc:∀ k,(W k).card=2) (had:∀ k,Disjoint (W k) (W (k+1)))
    (hop:∀ k, ¬Disjoint (W k) (W (k+3))) : Injective W := by
  have h₁ (k:Fin 6) : W k ≠ W (k+1) := by
    intro e; have h:=had k; rw [←e, disjoint_self] at h; have := hc k; simp [h] at this
  have h₂ (k:Fin 6) : W k ≠ W (k+2) := by
    intro e; apply hop k; rw [e]; simpa [(show ∀t:Fin 6,t+2+1=t+3 by decide) k] using had (k+2)
  have h₃ (k:Fin 6) : W k ≠ W (k+3) := by
    intro e
    have d₁ := had k
    have d₂ := had (k+2); rw [(show ∀t:Fin 6,t+2+1=t+3 by decide) k, ←e] at d₂
    have d₁₂ := had (k+1); rw [(show ∀t:Fin 6,t+1+1=t+2 by decide) k] at d₁₂
    have inc : W (k+1) ∪ W (k+2) ⊆ (W k)ᶜ := by
      intro x hx; rw [Finset.mem_compl]
      rcases Finset.mem_union.mp hx with hx|hx
      · exact fun h => Finset.disjoint_left.mp d₁ h hx
      · exact Finset.disjoint_left.mp d₂ hx
    have := Finset.card_le_card inc; rw [Finset.card_union_of_disjoint d₁₂,Finset.card_compl,hc,hc,hc] at this; norm_num at this
  intro x y hxy
  have cas : ∀s t:Fin 6, s=t ∨ t=s+1 ∨ t=s+2 ∨ t=s+3 ∨ s=t+1 ∨ s=t+2 := by decide
  rcases cas x y with e|e|e|e|e|e
  · exact e
  · exact (h₁ x (e ▸ hxy)).elim
  · exact (h₂ x (e ▸ hxy)).elim
  · exact (h₃ x (e ▸ hxy)).elim
  · exact (h₁ y (e ▸ hxy.symm)).elim
  · exact (h₂ y (e ▸ hxy.symm)).elim

namespace Cover
variable (C:Cover (Fin 5)) {p:ℂ}
/-- All actual stable pair types are missing edges of the local graph. -/
def TTnonedges (p:ℂ) (G:SimpleGraph (Fin 5)) : Prop := ∀u∈C.stable p, ∀a b:Fin 5,
  a≠b → C.L p u={a,b} → ¬G.Adj a b

/-- At full rank the six different generic pair types forbid six graph edges, so
any connected link is acyclic. -/
theorem rank5_tree (hT:IsTotallyDisconnected C.T) (hp:C.I p=Finset.univ)
    (G:SimpleGraph (Fin 5)) (hG:G.Connected) (hTT:C.TTnonedges p G) : G.IsTree := by
  classical
  obtain ⟨u,hu⟩:= (C.good_dense p).nonempty
  let W := fun k : Fin 6=>C.L p (wheel k * u)
  have hs k := C.good_wheel hu k
  have hc k : (W k).card=2 := C.rank5_two hT hp (hs k)
  have hin : Injective W := six_injective W hc (fun k => by simpa [W,wheel_add,mul_assoc,mul_left_comm,mul_comm] using C.adj_disjoint (hs k))
    (fun k => by simpa [W,wheel_add] using C.rank5_opp hT hp (hs k) (by simpa [wheel_add] using hs (k+3)))
  choose a b hab he using fun k=>Finset.card_eq_two.mp (hc k)
  let g (k:Fin 6) : Gᶜ.edgeSet := ⟨s(a k,b k), hab k, hTT _ (hs k) _ _ (hab k) (he k)⟩
  have gin : Injective g := by
    intro i j h; apply hin
    have e := congrArg (fun x:Gᶜ.edgeSet => x.val.toFinset) h
    simpa [g, Sym2.toFinset_mk_eq,←he] using e
  have H := Fintype.card_le_of_injective _ gin
  rw [Fintype.card_fin, ← Gᶜ.edgeFinset_card] at H
  have hsup : (G ⊔ Gᶜ).edgeFinset.card ≤ 10 := (G ⊔ Gᶜ).card_edgeFinset_le_card_choose_two
  rw [SimpleGraph.edgeFinset_sup, Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right)] at hsup
  have H' := hG.card_vert_le_card_edgeSet_add_one
  rw [isTree_iff_connected_and_card]
  refine ⟨hG,?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← G.edgeFinset_card] at H' ⊢
  omega
end Cover
end Shell20

noncomputable section
open Set Filter Topology Function SimpleGraph
namespace Shell20

private lemma int_closed_regular {X:Type*} [TopologicalSpace X] {A : Set X} (ha:IsClosed A) :
    interior (closure (interior A))=interior A :=
  Subset.antisymm (interior_mono (closure_minimal interior_subset ha)) (interior_maximal subset_closure isOpen_interior)
private lemma complement_pair {X:Type*} [TopologicalSpace X] {A B:Set X} (ao:IsOpen A)
    (reg:interior (closure A)=A) (di:Disjoint A B) (den:Dense (A ∪ B)) : A = interior Bᶜ := by
  apply Subset.antisymm (interior_maximal (disjoint_left.mp di) ao)
  have hl := den.open_subset_closure_inter (isOpen_interior (s := Bᶜ))
  have inc : interior Bᶜ ∩ (A ∪ B) ⊆ A := by rintro x ⟨hx,(ha|hb)⟩; exact ha; exact ((interior_subset hx) hb).elim
  rw [←reg]; exact interior_maximal (hl.trans (closure_mono inc)) isOpen_interior

namespace Cover
variable (C:Cover (Fin 5)) {p:ℂ} (G:SimpleGraph (Fin 5))
lemma triangle_hit (hT:IsTotallyDisconnected C.T) (hTT:C.TTnonedges p G)
    {s:Finset (Fin 5)} (hs:s⊆C.I p) (hcl:G.IsClique s) {u:Circle} (hu:u∈C.stable p) : ∃ i∈C.L p u, i∉s := by
  by_contra! he
  have h2:=C.card_L hu hT
  have h1:(C.L p u).card>0:=(C.I_nemp _).card_pos
  rcases (show (C.L p u).card=1 ∨ (C.L p u).card=2 by omega) with hc|hc
  · obtain ⟨i,hi⟩:=Finset.card_eq_one.mp hc
    apply C.central_not_singleton (u:=u) (i:=i) (hs (he _ (by simp [hi]))) hi
  · obtain ⟨i,j,hij,eq⟩:=Finset.card_eq_two.mp hc
    exact hTT _ hu _ _ hij eq (hcl (he _ (by simp [eq])) (he _ (by simp [eq])) hij)

/-- From two distinct stable lists on the turn edge and the triangle in the link,
any hue not on the triangle must toggle. -/
lemma triangle_flip (hT:IsTotallyDisconnected C.T) (hTT:C.TTnonedges p G)
    {s:Finset (Fin 5)} (hs:s⊆C.I p) (h3:s.card=3) (hcl:G.IsClique s) {i:Fin 5} (hi:i∉s)
    {u:Circle} (hu:u∈C.good p) : i∈C.L p (ζ*u) ↔ i∉C.L p u := by
  have st:=C.good_stable hu
  have st' : ζ*u∈C.stable p := by simpa using C.good_wheel hu 1
  have di:=C.adj_disjoint st
  refine ⟨fun ht h=>Finset.disjoint_left.mp di h ht,?_⟩
  intro w
  by_contra! w'
  obtain ⟨j,hj,sj⟩:=C.triangle_hit G hT hTT hs hcl st
  obtain ⟨k,hk,sk⟩:=C.triangle_hit G hT hTT hs hcl st'
  have hc : (sᶜ.erase i).card=1 := by rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hi), Finset.card_compl,h3,Fintype.card_fin]
  obtain ⟨b,e⟩ := Finset.card_eq_one.mp hc
  have uu:j∈sᶜ.erase i := Finset.mem_erase.mpr ⟨fun eq => w (eq ▸ hj),Finset.mem_compl.mpr sj⟩
  have vv:k∈sᶜ.erase i := Finset.mem_erase.mpr ⟨fun eq => w' (eq ▸ hk),Finset.mem_compl.mpr sk⟩
  rw [e,Finset.mem_singleton] at uu vv
  exact Finset.disjoint_left.mp di (uu ▸ hj) (vv ▸ hk)

/-- Relatively open support of a hue on a unit shell. -/
def H (p:ℂ) (i:Fin 5) : Set Circle := interior {u:Circle | p+(u:ℂ)∈C.K i}
lemma mem_H_stable {i : Fin 5} {u:Circle} (hu:u∈C.stable p) : u∈C.H p i ↔ i∈C.L p u := by
  refine ⟨fun h=>C.mem_I.mpr (interior_subset (s:={u:Circle | p+(u:ℂ)∈C.K i}) h), fun h=>?_⟩
  exact mem_interior_iff_mem_nhds.mpr (C.stable_at hu h)
lemma regular_H (p:ℂ) (i:Fin 5) : interior (closure (C.H p i))=C.H p i := int_closed_regular
  (isClosed_closure.preimage (show Continuous (fun u:Circle=>p+(u:ℂ)) by fun_prop))

def Sat (p:ℂ) (i:Fin 5) := (C.H p i).Nonempty ∧ (fun u => ζ*u) '' (C.H p i) = interior (C.H p i)ᶜ

/-- A triangle in the local graph makes each of the other two hues saturated,
without any assumption excluding quadruple or fivefold centers. -/
theorem triangle_sat (hT:IsTotallyDisconnected C.T) (hTT:C.TTnonedges p G)
    {s:Finset (Fin 5)} (hs:s⊆C.I p) (h3:s.card=3) (hcl:G.IsClique s) {i:Fin 5} (hi:i∉s) : C.Sat p i := by
  let A:=C.H p i
  let f:=Homeomorph.mulLeft ζ
  let B:=f ⁻¹' A
  have ao:IsOpen A:=isOpen_interior
  have bo:IsOpen B:=ao.preimage f.continuous
  have flip : ∀u∈C.good p,u∈B ↔ u∉A := by
    intro u hu
    change ζ*u∈C.H p i ↔ u∉C.H p i
    rw [C.mem_H_stable (C.good_stable hu), C.mem_H_stable (by simpa using C.good_wheel hu 1)]
    exact C.triangle_flip G hT hTT hs h3 hcl hi hu
  have di : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro u ua ub
    obtain ⟨y,yg,ya,yb⟩ := (C.good_dense p).inter_nhds_nonempty ((ao.inter bo).mem_nhds ⟨ua,ub⟩)
    exact (flip y yg).mp yb ya
  have den : Dense (A ∪ B) := (C.good_dense p).mono fun u hu=> or_iff_not_imp_left.mpr (fun h=>(flip u hu).mpr h)
  have eq:=complement_pair ao (C.regular_H p i) di den
  refine ⟨?_,?_⟩
  · obtain ⟨u,hu⟩:=(C.good_dense p).nonempty
    by_cases h:u∈A
    · exact ⟨_,h⟩
    · exact ⟨f u,(flip _ hu).mpr h⟩
  · change f '' A = interior Aᶜ
    apply f.surjective.preimage_injective
    rw [preimage_image_eq _ f.injective, f.isOpenMap.preimage_interior_eq_interior_preimage f.continuous]
    exact eq

end Cover
end Shell20
#print axioms Shell20.Cover.rank5_tree
#print axioms Shell20.Cover.triangle_sat
