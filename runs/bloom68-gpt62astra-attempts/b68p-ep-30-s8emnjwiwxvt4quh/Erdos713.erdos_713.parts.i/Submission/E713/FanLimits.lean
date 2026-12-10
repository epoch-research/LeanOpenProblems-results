import Submission.E713.FanEquality

/-! # Localized asymptotic equality

Take the codegree cutoff a little above the fourth root, and the reference
degree to be the ceiling of the sharp asymptotic average degree. -/
namespace E713.Fan
open SimpleGraph Finset Filter
open scoped Classical Topology

abbrev order (V : Type*) [Fintype V] : ℝ := Fintype.card V
noncomputable def root (V : Type*) [Fintype V] := Real.sqrt (order V)
noncomputable def height (V : Type*) [Fintype V] := ⌈Real.sqrt 5 * root V⌉₊
noncomputable def level (V : Type*) [Fintype V] := 20 + ⌈Real.sqrt (root V)⌉₊

theorem root_sq {V : Type*} [Fintype V] : root V ^ 2 = order V := Real.sq_sqrt (Nat.cast_nonneg _)
theorem level_ge (V : Type*) [Fintype V] : 20 ≤ level V := Nat.le_add_right _ _

theorem rate_vol {V : Type*} [Fintype V] (G : SimpleGraph V) : rate G = (volume G:ℝ)/(order V * root V) := by
  simp only [rate,volume,G.sum_degrees_eq_twice_card_edges,root,order,Nat.cast_mul,Nat.cast_ofNat]

variable {V : ℕ → Type*} [∀ i, Fintype (V i)]

theorem order_top (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) : Tendsto (fun i => order (V i)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn

theorem root_top (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) : Tendsto (fun i => root (V i)) atTop atTop := Real.tendsto_sqrt_atTop.comp (order_top hn)

theorem height_top (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) : Tendsto (fun i => (height (V i):ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun i => Nat.le_ceil _) (Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<5)) (root_top hn))

theorem height_ratio (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) :
    Tendsto (fun i => (height (V i):ℝ)/root (V i)) atTop (𝓝 (Real.sqrt 5)) :=
  (tendsto_nat_ceil_mul_div_atTop (Real.sqrt_nonneg 5)).comp (root_top hn)

theorem level_top (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) : Tendsto (fun i => (level (V i):ℝ)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun i => Real.sqrt (root (V i)))
  · intro i; exact (Nat.le_ceil _).trans (by simp [level])
  · exact Real.tendsto_sqrt_atTop.comp (root_top hn)

theorem level_ratio (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) :
    Tendsto (fun i => (level (V i):ℝ)/root (V i)) atTop (𝓝 0) := by
  have qr := root_top hn
  have sr := Real.tendsto_sqrt_atTop.comp qr
  have small := (tendsto_nat_ceil_div_atTop (R:=ℝ)).comp sr |>.div_atTop sr
  have ht := (qr.const_div_atTop 20).add small
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [qr.eventually_gt_atTop 0] with i hi
  let r := root (V i)
  change 20/r + (⌈Real.sqrt r⌉₊:ℝ)/Real.sqrt r/Real.sqrt r = _
  rw [div_div,← sq,Real.sq_sqrt hi.le]; simp [level,add_div,r]

variable {U : Type*} [Fintype U] (G : SimpleGraph U)

/-- Total equality remainder on a marked graph. -/
noncomputable def errorMass (A : Finset U) : ℝ :=
  variance G (height U) + badTotal G A (level U) + (height U:ℝ)*outsideArcs G A

theorem variance_nonneg (q : ℝ) : 0 ≤ variance G q := sum_nonneg fun _ _ => sq_nonneg _
theorem errorMass_nonneg (A : Finset U) : 0 ≤ errorMass G A :=
  add_nonneg (add_nonneg (variance_nonneg G _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private noncomputable def bound (short scaled invL tall r o : ℝ) :=
  1000*(5*(1+2*((short+16*scaled)*r+o)) + (tall/5)*((5+invL)*r) - 3*tall*r + tall^2)

private theorem normalized (A : Finset U) (hf : FreeOn G A 9) (hn : 0 < order U) :
    errorMass G A/(order U)^2 ≤ bound (17/root U) ((level U:ℝ)/root U) (32/(level U:ℝ))
      ((height U:ℝ)/root U) (rate G) (outsideWedges G A/(order U)^2) := by
  have he := equality_bound G hf (level_ge U) (q:= (height U:ℝ)) (Nat.cast_nonneg _)
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr; refine he.trans (le_of_eq ?_)
  rw [bound,rate_vol, ← root_sq]
  have hr : 0 < root U := Real.sqrt_pos.mpr hn
  have hl : 0 < (level U:ℝ) := by exact_mod_cast (show 0 < level U by have := level_ge U; omega)
  change (1000:ℝ)*(5*((order U)^2 + _) + _ - _ + order U*_) = _
  rw [← root_sq]; field_simp [hr.ne',hl.ne']

/-- An affine bound on the rate itself, usable without any a priori bound
on the edge count. Its left coefficient tends to `2 * sqrt 5`. -/
theorem normalized_ceiling (A : Finset U) (hf : FreeOn G A 9) (hn : 0 < order U) :
    (3*((height U:ℝ)/root U) - ((height U:ℝ)/root U/5)*(5+32/(level U:ℝ)) -
       10*(17/root U + 16*((level U:ℝ)/root U))) * rate G ≤
    5 + 10*((outsideWedges G A:ℝ)/(order U)^2) + ((height U:ℝ)/root U)^2 := by
  have nn := (div_nonneg (errorMass_nonneg G A) (sq_nonneg _)).trans (normalized G A hf hn)
  dsimp only [bound] at nn; linarith only [nn]

/-- Near equality in the localized budget: the squared-degree deviation,
wrong full-witness wedges, and scaled outside-edge count are simultaneously
`o(n²)`. -/
theorem errorMass_tendsto (G : ∀ i, SimpleGraph (V i)) (A : ∀ i, Finset (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) (hf : ∀ i, FreeOn (G i) (A i) 9)
    (ho : Tendsto (fun i => (outsideWedges (G i) (A i):ℝ)/(order (V i))^2) atTop (𝓝 0))
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    Tendsto (fun i => errorMass (G i) (A i)/(order (V i))^2) atTop (𝓝 0) := by
  let s := Real.sqrt 5
  have ts := height_ratio hn
  have hshort := ((root_top hn).const_div_atTop 17).add ((level_ratio hn).const_mul 16)
  have hb := (hshort.mul hr).add ho |>.const_mul 2 |>.const_add 1 |>.const_mul 5
  have hden := (((level_top hn).const_div_atTop 32).const_add 5).mul hr
  have hbud := (ts.div_const 5).mul hden
  have hu := (hb.add hbud).sub ((ts.const_mul 3).mul hr) |>.add (ts.pow 2) |>.const_mul 1000
  have val : 1000*(5*(1+2*((0+16*0)*s+0)) + (s/5)*((5+0)*s) - 3*s*s + s^2) = 0 := by
    have h : s^2 = 5 := Real.sq_sqrt (by norm_num); nlinarith only [h]
  rw [val] at hu
  apply squeeze_zero' (Eventually.of_forall (fun i => div_nonneg (errorMass_nonneg _ _) (sq_nonneg _))) _ hu
  filter_upwards [(order_top hn).eventually_gt_atTop 0] with i hi using normalized (G i) (A i) (hf i) hi

@[simp] theorem outsideArcs_univ : outsideArcs G univ = 0 := by simp [outsideArcs,arcs]

/-- The free case, in the precise form needed to recover the five-element blocks. -/
theorem free_error_tendsto (G : ∀ i, SimpleGraph (V i))
    (hn : Tendsto (fun i => Fintype.card (V i)) atTop atTop) (hf : ∀ i, FanFree (G i) 9)
    (hr : Tendsto (fun i => rate (G i)) atTop (𝓝 (Real.sqrt 5))) :
    Tendsto (fun i => (variance (G i) (height (V i)) + badTotal (G i) univ (level (V i)))/(order (V i))^2) atTop (𝓝 0) := by
  simpa only [errorMass,outsideArcs_univ,Nat.cast_zero,mul_zero,add_zero] using
    errorMass_tendsto G (fun _ => univ) hn (fun i => freeOn_of_free _ (hf i) _) (by simp) hr
end E713.Fan
