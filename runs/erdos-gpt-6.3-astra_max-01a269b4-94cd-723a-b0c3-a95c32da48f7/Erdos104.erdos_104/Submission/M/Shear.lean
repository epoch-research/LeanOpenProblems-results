import Submission.M.Raw

/-! A finite choice of shears for separated tangent triples, with uniform
slope and chord estimates on each part. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu Face

namespace ShearAux
open ConeAux

variable {K L s q η ε : ℝ} {p t a : Pt} {d : Draw} {E F : System} {T : Regime}

abbrev Triple := R → Pt

def hor (s : ℝ) (x : Pt) := x.1 + s*x.2
def rate (s : ℝ) (x : Pt) := x.2 / hor s x

/-- These inequalities apply across two triples in the same neighborhood. -/
def Aligned (L s : ℝ) (x y : Triple) : Prop :=
  ∀ i, |rate s (x i)| < L ∧ 1 < L * |hor s (x i)| ∧ 0 < hor s (x i) * hor s (y i) ∧
    ∀ j, i ≠ j → 1 < L * |rate s (x i) - rate s (y j)|

lemma Aligned.mono {B : ℝ} {x y : Triple} (h : Aligned B s x y) (hle : B ≤ L) :
    Aligned L s x y := by
  intro i
  obtain ⟨hb,hh,hp,hs⟩ := h i
  exact ⟨hb.trans_le hle, hh.trans_le (mul_le_mul_of_nonneg_right hle (abs_nonneg _)), hp,
    fun j hij => (hs j hij).trans_le (mul_le_mul_of_nonneg_right hle (abs_nonneg _))⟩

section Cover
open Filter Topology

def family (K : ℝ) : Set Triple :=
  {x | ‖x‖ ≤ 1} ∩ {x | ∀ i j, i ≠ j → sep K ≤ |det (x i) (x j)|}

lemma compact (K : ℝ) : IsCompact (family K) := by
  apply (isCompact_closedBall (0 : Triple) 1).of_isClosed_subset
  · refine IsClosed.inter (isClosed_le continuous_norm continuous_const) ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (by unfold det; fun_prop)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.1

/-- Avoid the finitely many forbidden shears. -/
lemma transverse (hk : 1 ≤ K) (x : Triple) (hx : x ∈ family K) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, hor s (x i) ≠ 0) ∧
      ∀ i j, i ≠ j → rate s (x i) ≠ rate s (x j) := by
  have hd (i j : R) (h : i ≠ j) : det (x i) (x j) ≠ 0 :=
    abs_pos.mp ((sep_pos hk).trans_le (hx.2 i j h))
  obtain ⟨b,hb⟩ := (Set.finite_range fun i => -(x i).1 / (x i).2).bddAbove
  obtain ⟨s,hs⟩ := exists_gt (max 0 b)
  have hn (i : R) : hor s (x i) ≠ 0 := by
    intro h
    unfold hor at h
    by_cases hy : (x i).2 = 0
    · obtain ⟨j,hj⟩ := exists_ne i
      apply hd i j hj.symm
      rw [hy, mul_zero, add_zero] at h
      simp only [det, h, hy, zero_mul, sub_zero]
    · have hlt : -(x i).1 / (x i).2 < s :=
        (hb (Set.mem_range_self i)).trans_lt ((le_max_right _ _).trans_lt hs)
      exact hlt.ne ((div_eq_iff hy).mpr (by linarith only [h]))
  refine ⟨s, (le_max_left _ _).trans_lt hs, hn, ?_⟩
  intro i j hij he
  apply hd i j hij
  have eq := (div_eq_div_iff (hn i) (hn j)).mp he
  unfold hor at eq
  unfold det
  linarith only [eq]

lemma large {z : ℝ} (hz : z ≠ 0) : ∀ᶠ L : ℝ in atTop, 1 < L * |z| := by
  simp_rw [← div_lt_iff₀ (abs_pos.mpr hz)]
  exact eventually_gt_atTop _

lemma tile (hk : 1 ≤ K) (x : Triple) (hx : x ∈ family K) :
    ∃ (U : Set Triple) (s B : ℝ), U ∈ 𝓝 x ∧ 0 < s ∧
      ∀ y ∈ U, ∀ z ∈ U, Aligned B s y z := by
  obtain ⟨s,hs,hn,hd⟩ := transverse hk x hx
  have h : ∀ᶠ B : ℝ in atTop, Aligned B s x x := by
    unfold Aligned
    refine eventually_all.mpr fun i => (eventually_gt_atTop _).and ((large (hn i)).and ?_)
    refine (Eventually.of_forall fun _ => mul_self_pos.mpr (hn i)).and ?_
    exact eventually_all.mpr fun j => eventually_all.mpr fun hij => large (sub_ne_zero.mpr (hd i j hij))
  obtain ⟨B,hB⟩ := h.exists
  have ha : ∀ᶠ p : Triple × Triple in 𝓝 (x,x), Aligned B s p.1 p.2 := by
    unfold Aligned
    refine eventually_all.mpr fun i => ?_
    obtain ⟨hb,hh,hp,hsep⟩ := hB i
    have h₁ (j : R) : ContinuousAt (fun p : Triple × Triple => rate s (p.1 j)) (x,x) := by
      unfold rate hor; fun_prop (disch := exact hn j)
    have h₂ (j : R) : ContinuousAt (fun p : Triple × Triple => rate s (p.2 j)) (x,x) := by
      unfold rate hor; fun_prop (disch := exact hn j)
    refine ((h₁ i).abs.eventually_lt continuousAt_const hb).and ?_
    have h₃ : ContinuousAt (fun p : Triple × Triple => hor s (p.1 i)) (x,x) := by
      unfold hor; fun_prop
    have h₄ : ContinuousAt (fun p : Triple × Triple => hor s (p.2 i)) (x,x) := by
      unfold hor; fun_prop
    refine (continuousAt_const.eventually_lt (continuousAt_const.mul h₃.abs) hh).and ?_
    refine (continuousAt_const.eventually_lt (h₃.mul h₄) hp).and ?_
    refine eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    exact continuousAt_const.eventually_lt
      (continuousAt_const.mul ((h₁ i).sub (h₂ j)).abs) (hsep j hij)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp ha
  exact ⟨U ∩ V,s,B,inter_mem hU hV,hs,fun y hy z hz => hUV (a := (y,z)) ⟨hy.1,hz.2⟩⟩

/-- Add a default label for triples outside the compact set. -/
lemma palette (hk : 1 ≤ K) : ∃ (J : ℕ) (L : ℝ) (S : Fin J → ℝ) (c : Triple → Fin J),
    K ≤ L ∧ (∀ i, 0 < S i) ∧ ∀ x ∈ family K, ∀ y ∈ family K, c x = c y →
      Aligned L (S (c x)) x y := by
  classical
  choose! U S B h using tile hk
  obtain ⟨t,ht,hcover⟩ := (compact K).elim_nhds_subcover U fun x hx => (h x hx).1
  obtain ⟨L,hL⟩ := (t.finite_toSet.image B).bddAbove
  have hmem (x : Triple) (hx : x ∈ family K) : ∃ i : t, x ∈ U i := by
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (hcover hx)
    exact ⟨⟨z,hz⟩,hxz⟩
  choose p hp using hmem
  let label (x : Triple) : Option t := if hx : x ∈ family K then some (p x hx) else none
  let sh (j : Option t) : ℝ := j.elim 1 (fun i => S i)
  let e := Fintype.equivFin (Option t)
  have pos (j : Option t) : 0 < sh j := by
    cases j with
    | none => exact zero_lt_one
    | some i => exact (h i (ht i i.property)).2.1
  refine ⟨_,max K L,sh ∘ e.symm,e ∘ label,le_max_left _ _,fun j => pos _,?_⟩
  intro x hx y hy hxy
  have he : label x = label y := e.injective hxy
  simp only [label, dif_pos hx, dif_pos hy, Option.some.injEq] at he
  have hy' : y ∈ U (p x hx) := by rw [he]; exact hp y hy
  simp only [Function.comp_apply, e.symm_apply_apply, label, dif_pos hx, sh, Option.elim_some]
  have hi := (p x hx).property
  exact ((h _ (ht _ hi)).2.2 x (hp x hx) y hy').mono
    ((hL (Set.mem_image_of_mem B hi)).trans (le_max_right _ _))

end Cover

/-- Homogeneous horizontal component in sheared coordinates. -/
def H (q s : ℝ) (a p : Pt) := q*(a.2-p.2) + s*w a p

lemma hor_dir (q s : ℝ) (a p : Pt) : hor s (dir q a p) = H q s a p / denom q a p := by
  simp only [hor, dir, H, add_div, mul_div_assoc]

lemma rate_dir (hq : 0 < q) (s : ℝ) (a p : Pt) : rate s (dir q a p) = Slope q s a p := by
  rw [rate, hor_dir]
  exact div_div_div_cancel_right₀ (denom_pos hq a p).ne' _ _

def triple (q : ℝ) (d : Draw) (e : Edge) : Triple := fun i => dir q (u d e i) (d.p e)

lemma triple_mem (hk : 1 ≤ K) (hg : Good d E) (hr : Rough K q d E) {e : Edge} (he : e ∈ E) :
    triple q d e ∈ family K :=
  ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => dir_norm hr.pos (incident hg he i),
    fun _ _ hij => apart hk hg hr he hij⟩

lemma lower (hq : 0 < q) (h : 1 < L * |hor s (dir q a p)|) :
    denom q a p ≤ L * |H q s a p| := by
  have hd := denom_pos hq a p
  rw [hor_dir, abs_div, abs_of_pos hd, ← mul_div_assoc, lt_div_iff₀ hd, one_mul] at h
  exact h.le

lemma sign {b : Pt} (hq : 0 < q)
    (h : 0 < hor s (dir q a p) * hor s (dir q b t)) : 0 < H q s a p * H q s b t := by
  rw [hor_dir, hor_dir, div_mul_div_comm, lt_div_iff₀
    (mul_pos (denom_pos hq a p) (denom_pos hq b t)), zero_mul] at h
  exact h

/-! ### Variation on a single circle -/

lemma small_coords (hq : 0 < q) (hq' : q ≤ 1) (hp : len p ≤ 1/100)
    (hz : ‖z q p‖ ≤ η) : |p.1| ≤ η ∧ |p.2| ≤ 3*η := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hz
  have hx : |p.1| ≤ η := hz.1
  have hy : |2*p.2 - p.1^2 - p.2^2| ≤ 2*η := by
    have h : |(2*p.2 - p.1^2 - p.2^2)/(2*q)| ≤ η := hz.2
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*q), div_le_iff₀ (by positivity)] at h
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hq' ((abs_nonneg _).trans hx)])
  have hsq (r : ℝ) (hr : |r| ≤ len p) : r^2 ≤ |r| := by
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hp,hr])
  refine ⟨hx,?_⟩
  have h₁ := (hsq _ (fst_abs p)).trans hx
  have h₂ := hsq _ (snd_abs p)
  rcases le_total 0 p.2 with h|h
  · rw [abs_of_nonneg h] at h₂ ⊢
    linarith only [h₁,h₂,(abs_le.mp hy).2]
  · rw [abs_of_nonpos h]
    linarith only [(abs_le.mp hy).1,sq_nonneg p.1,sq_nonneg p.2,(abs_nonneg _).trans hx]

/-- In the three non-escaping cases, `w` is close to `-a.1`, with an error
small even after division by `q`. -/
def Narrow (K η q : ℝ) (a p : Pt) := |w a p + a.1| ≤ 12*K*η*q

lemma narrow (hk : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (hp : len p ≤ 1/100) (hz : ‖z q p‖ ≤ η) (ha : eqOne a p)
    (h : 1 ≤ K*q ∨ len (a-pole) ≤ K*q ∨ (len (pole+a-2•p) ≤ K*q ∧ |p.1| ≤ η*q)) :
    Narrow K η q a p := by
  have hK := zero_lt_one.trans_le hk
  obtain ⟨hx,hy⟩ := small_coords hq hq' hp hz
  have hb : len a ≤ 2 := by
    have h := tri a p 0
    rw [sub_zero, sub_zero, len_sub a p, len_unit ha] at h
    linarith only [h,hp]
  have hb' : |1-a.2| ≤ 3 := by
    linarith only [abs_sub 1 a.2,snd_abs a,hb,abs_one (α := ℝ)]
  have hh : |p.1| * |1-a.2| ≤ 3*K*η*q ∧ |a.1| ≤ 3*K*q := by
    rcases h with h|h|⟨h,hx'⟩
    · refine ⟨(mul_le_mul hx hb' (abs_nonneg _) hη.le).trans ?_, ?_⟩
      · linarith only [mul_le_mul_of_nonneg_right h hη.le]
      · linarith only [h,hb,fst_abs a]
    · have ha₁ : |a.1| ≤ K*q := by
        simpa only [pole,Prod.fst_sub,sub_zero] using (fst_abs _).trans h
      have ha₂ : |1-a.2| ≤ K*q := by rw [abs_sub_comm]; exact (snd_abs _).trans h
      refine ⟨(mul_le_mul hx ha₂ (abs_nonneg _) hη.le).trans ?_, ?_⟩
      · linarith only [show 0 < K*η*q by positivity]
      · linarith only [ha₁,mul_pos hK hq]
    · have ha₁ := abs_le.mp ((fst_abs _).trans h)
      simp only [pole,two_smul,Prod.fst_sub,Prod.fst_add,zero_add] at ha₁
      have hm := abs_le.mp (hx'.trans (mul_le_of_le_one_left hq.le hη'))
      refine ⟨(mul_le_mul hx' hb' (abs_nonneg _) (by positivity)).trans ?_,abs_le.mpr ?_⟩
      · linarith only [mul_le_mul_of_nonneg_right hk (mul_pos hη hq).le]
      · constructor <;> linarith only [ha₁,hm,mul_le_mul_of_nonneg_right hk hq.le]
  rw [Narrow, show w a p + a.1 = p.1*(1-a.2) + a.1*p.2 by unfold w; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add hh.1 (mul_le_mul hh.2 hy (abs_nonneg _) (by positivity))).trans_eq (by ring)

lemma behavior (hk : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1)
    (hg : Good d E) (ha : Arc K η q d E T) (i : R) :
    (∀ e ∈ E, Narrow K η q (u d e i) (d.p e)) ∨
    (∀ e ∈ E, q ≤ η * |w (u d e i) (d.p e)|) := by
  have near (e : Edge) (he : e ∈ E) := narrow hk hη hη' ha.base.pos ha.base.le
    (ha.base.small e he) (ha.tiny e he) (incident hg he i)
  cases T with
  | none => exact Or.inl (fun e he => near e he (.inl ha.kind))
  | some r =>
    obtain ⟨_,_,_,hm,hc⟩ := ha.kind
    cases hi : r i with
    | top =>
      left; intro e he
      have h := hc e he i
      rw [hi] at h
      exact near e he (.inr (.inl h))
    | bot =>
      left; intro e he
      have h := hc e he i
      rw [hi] at h
      exact near e he (.inr (.inr ⟨h,hm ⟨i,hi⟩ e he⟩))
    | steep =>
      right; intro e he
      have h := hc e he i
      rw [hi] at h
      exact h

/-- In the steep case both directions are almost vertical. The same estimate
as for narrow arcs holds after weighting by both normalizing factors. -/
lemma vertical_diff (hk : 1 ≤ K) (hη : 0 < η) (hq : 0 < q)
    (hv : (Narrow K η q a p ∧ Narrow K η q a t) ∨
      (q ≤ η * |w a p| ∧ q ≤ η * |w a t|)) :
    |w a p - w a t| * q ≤ 24*K*η * (denom q a p * denom q a t) := by
  have hK := zero_lt_one.trans_le hk
  have hd := denom_pos hq a p
  rcases hv with ⟨hp,ht⟩|⟨hp,ht⟩
  · have h : |w a p - w a t| ≤ 24*K*η*q := by
      rw [← add_sub_add_right_eq_sub (w a p) (w a t) a.1]
      exact ((abs_sub _ _).trans (add_le_add hp ht)).trans_eq (by ring)
    calc
      _ ≤ 24*K*η * (q*q) := (mul_le_mul_of_nonneg_right h hq.le).trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (le_max_left _ _) (le_max_left _ _)
          hq.le hd.le) (by positivity)
  · have hh : |w a p - w a t| * q ≤ 2*η * (|w a p| * |w a t|) := by
      apply (mul_le_mul_of_nonneg_right (abs_sub _ _) hq.le).trans
      linarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg (w a p)),
        mul_le_mul_of_nonneg_left hp (abs_nonneg (w a t))]
    exact hh.trans (mul_le_mul (by linarith only [mul_le_mul_of_nonneg_right hk hη.le,hη])
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) hd.le)
      (by positivity) (by positivity))

lemma det_small (hk : 1 ≤ K) (hη : 0 < η) (hq : 0 < q) (ha : eqOne a p)
    (hp : |p.2| ≤ 3*η) (ht : |t.2| ≤ 3*η)
    (hv : |w a p - w a t| * q ≤ 24*K*η * (denom q a p * denom q a t)) :
    |w a p * H q s a t - H q s a p * w a t| ≤ 30*K*η * (denom q a p * denom q a t) := by
  have hK := zero_lt_one.trans_le hk
  have h : |a.2-p.2| ≤ 1 := (snd_abs (a-p)).trans_eq ((len_sub _ _).trans (len_unit ha))
  have h' : |p.2-t.2| ≤ 6*K*η := by
    linarith only [abs_sub p.2 t.2,hp,ht,mul_le_mul_of_nonneg_right hk hη.le]
  rw [show w a p * H q s a t - H q s a p * w a t =
      (w a p - w a t)*q*(a.2-p.2) + (p.2-t.2)*(w a p*q) by unfold H; ring]
  apply (abs_add_le _ _).trans
  simp only [abs_mul, abs_of_pos hq]
  have h₁ := (mul_le_of_le_one_right (by positivity : 0 ≤ |w a p - w a t| * q) h).trans hv
  have h₂ : |w a p| * q ≤ denom q a p * denom q a t :=
    mul_le_mul (le_max_right _ _) (le_max_left _ _) hq.le (denom_pos hq a p).le
  exact (add_le_add h₁ (mul_le_mul h' h₂ (by positivity) (by positivity))).trans_eq (by ring)

lemma H_ne (hq : 0 < q) (h : denom q a p ≤ L * |H q s a p|) : H q s a p ≠ 0 := by
  intro hh
  rw [hh,abs_zero,mul_zero] at h
  exact (denom_pos hq a p).not_ge h

/-- The shear terms cancel in the determinant, so this estimate only needs
the two lower bounds on horizontal components, not a bound on the shear. -/
lemma slope_diff (hk : 1 ≤ K) (hη : 0 < η) (hq : 0 < q) (hε : 30*K*η*L^2 ≤ ε)
    (hp : denom q a p ≤ L * |H q s a p|) (ht : denom q a t ≤ L * |H q s a t|)
    (hdet : |w a p * H q s a t - H q s a p * w a t| ≤
      30*K*η * (denom q a p * denom q a t)) : |Slope q s a p - Slope q s a t| ≤ ε := by
  have hK := zero_lt_one.trans_le hk
  have hn := H_ne hq hp
  have hm := H_ne hq ht
  change |w a p / H q s a p - w a t / H q s a t| ≤ _
  rw [div_sub_div _ _ hn hm, abs_div, div_le_iff₀ (abs_pos.mpr (mul_ne_zero hn hm)), abs_mul]
  calc
    _ ≤ 30*K*η * ((L * |H q s a p|) * (L * |H q s a t|)) := hdet.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul hp ht (denom_pos hq a t).le
        ((denom_pos hq a p).le.trans hp)) (by positivity))
    _ = 30*K*η*L^2 * (|H q s a p| * |H q s a t|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hε (by positivity)

lemma same_slope (hk : 1 ≤ K) (hη : 0 < η) (hη' : η ≤ 1) (hε : 30*K*η*L^2 ≤ ε)
    (hg : Good d E) (ha : Arc K η q d E T) {e f : Edge} {i : R}
    (he : e ∈ E) (hf : f ∈ E) (hv : v e i = v f i)
    (hp : denom q (u d e i) (d.p e) ≤ L * |H q s (u d e i) (d.p e)|)
    (ht : denom q (u d f i) (d.p f) ≤ L * |H q s (u d f i) (d.p f)|) :
    |Slope q s (u d e i) (d.p e) - Slope q s (u d f i) (d.p f)| ≤ ε := by
  have hh : u d e i = u d f i := congrArg (ctr d) hv
  rw [← hh] at ht ⊢
  have hq := ha.base.pos
  have hy (l : Edge) (hl : l ∈ E) := (small_coords hq ha.base.le (ha.base.small l hl)
    (ha.tiny l hl)).2
  refine slope_diff hk hη hq hε hp ht (det_small hk hη hq (incident hg he i)
    (hy e he) (hy f hf) (vertical_diff hk hη hq ?_))
  rcases behavior hk hη hη' hg ha i with h|h
  · exact .inl ⟨h e he, by rw [hh]; exact h f hf⟩
  · exact .inr ⟨h e he, by rw [hh]; exact h f hf⟩

/-! ### Passing to chords -/

/-- An error bound on slopes passes to a parallel chord when the two
horizontal components have the same sign. -/
lemma combine {m x y r b c z : ℝ} (hs : 0 < r*z) (hr : |b/r-m| ≤ ε) (hz : |c/z-m| ≤ ε)
    (hpar : y*(r+z) = x*(b+c)) : |y-m*x| ≤ ε * |x| := by
  have hr' := left_ne_zero_of_mul hs.ne'
  have hz' := right_ne_zero_of_mul hs.ne'
  have sum : |r+z| = |r|+|z| := by
    apply (abs_add_eq_add_abs_iff _ _).mpr
    rcases mul_pos_iff.mp hs with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact .inl ⟨h₁.le,h₂.le⟩
    · exact .inr ⟨h₁.le,h₂.le⟩
  have scale {v w : ℝ} (hw : w ≠ 0) (h : |v/w-m| ≤ ε) : |v-m*w| ≤ ε * |w| := by
    rw [show v-m*w = (v/w-m)*w by rw [sub_mul, div_mul_cancel₀ _ hw], abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have hb : |(b-m*r)+(c-m*z)| ≤ ε * (|r|+|z|) := by
    rw [mul_add]
    exact (abs_add_le _ _).trans (add_le_add (scale hr' hr) (scale hz' hz))
  have hp : 0 < |r+z| := sum.symm ▸ add_pos (abs_pos.mpr hr') (abs_pos.mpr hz')
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = |((b-m*r)+(c-m*z))*x| := by
      rw [← abs_mul, sub_mul, hpar]
      congr 1
      ring
    _ ≤ ε * (|r|+|z|) * |x| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = _ := by rw [sum]; ring

lemma chord {m : ℝ} (hq : 0 < q) (hp : eqOne a p) (ht : eqOne a t)
    (hs : 0 < H q s a p * H q s a t)
    (he : |Slope q s a p - m| ≤ ε) (hf : |Slope q s a t - m| ≤ ε) :
    |(shear s (z q p)).2 - (shear s (z q t)).2 -
      m * ((shear s (z q p)).1 - (shear s (z q t)).1)| ≤
      ε * |(shear s (z q p)).1 - (shear s (z q t)).1| := by
  refine combine (b := w a p) (c := w a t) hs he hf ?_
  have h := chord_parallel hq hp ht
  simp only [det, tang, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, ← add_div] at h
  field_simp at h
  simp only [shear,H]
  linarith only [h]

/-! ### One part of the coloring -/

lemma restrict (hg : Good d E) (ha : Arc K η q d E T) (hF : F ⊆ E) (hkl : K ≤ L)
    (hηε : η ≤ ε) : Arc L ε q d F T := by
  have hr := ha.base
  have hl := mul_le_mul_of_nonneg_right hkl hr.pos.le
  have he := mul_le_mul_of_nonneg_right hηε hr.pos.le
  refine ⟨⟨hr.pos,hr.le,fun e h => hr.small e (hF h),?_,
    fun e h => (hr.left e (hF h)).trans hl,?_⟩,fun e h => (ha.tiny e (hF h)).trans hηε,?_⟩
  · intro e h
    exact (hr.wide e (hF h)).trans
      (mul_le_mul_of_nonneg_right hkl (gap_pos (hg.reg e (hF h))).le)
  · intro e h
    obtain ⟨b,hb⟩ := hr.pair e (hF h)
    exact ⟨b,by cases b <;> exact le_trans hb hl⟩
  · cases T with
    | none => exact le_trans ha.kind hl
    | some r =>
      obtain ⟨h,h₀,h₁,hm,hc⟩ := ha.kind
      refine ⟨h.trans hηε,h₀,h₁,fun m e he' => (hm m e (hF he')).trans he,?_⟩
      intro e he' i
      have h := hc e (hF he') i
      cases hi : r i <;> rw [hi] at h
      · exact le_trans h hl
      · exact le_trans h hl
      · exact le_trans h (mul_le_mul_of_nonneg_right hηε (abs_nonneg _))

lemma representative (F : System) : ∃ r : V → Edge, ∀ l ∈ verts F,
    r l ∈ F ∧ v (r l) l.1 = l := by
  classical
  have h (l : V) (hl : l ∈ verts F) : ∃ e ∈ F, v e l.1 = l := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨e,he,rfl⟩
  choose! r hr using h
  exact ⟨r,hr⟩

/-- Take the slope of one representative incidence at each vertex. The
choice of representatives need not be coordinated across vertices. -/
lemma stage (hk : 1 ≤ K) (hkl : K ≤ L) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (hηε : η ≤ ε) (hsmall : 30*K*η*L^2 ≤ ε) (hg : Good d E) (ha : Arc K η q d E T)
    (hF : F ⊆ E) (hc : ∀ e ∈ F, ∀ f ∈ F, Aligned L s (triple q d e) (triple q d f)) :
    ∃ b : Stage L s T, b.E = F ∧ b.ε ≤ ε := by
  obtain ⟨r,hr⟩ := representative F
  let m (l : V) := rate s (triple q d (r l) l.1)
  have hq := ha.base.pos
  have bd (e : Edge) (he : e ∈ F) (i : R) :
      denom q (u d e i) (d.p e) ≤ L * |H q s (u d e i) (d.p e)| :=
    lower hq (hc e he e he i).2.1
  have hs (e : Edge) (he : e ∈ F) (f : Edge) (hf : f ∈ F) (i : R) :
      0 < H q s (u d e i) (d.p e) * H q s (u d f i) (d.p f) :=
    sign hq (hc e he f hf i).2.2.1
  have hm (e : Edge) (he : e ∈ F) (i : R) :
      |Slope q s (u d e i) (d.p e) - m (v e i)| ≤ ε := by
    obtain ⟨hf,hv⟩ := hr (v e i) (vertex he i)
    change v (r (v e i)) i = v e i at hv
    dsimp only [m,triple]
    rw [rate_dir hq]
    exact same_slope hk hη hη' hsmall hg ha (hF he) (hF hf) hv.symm (bd e he i) (bd _ hf i)
  refine ⟨⟨F,d,q,m,ε,hε,hg.sub hF,restrict hg ha hF hkl hηε,?_,?_,
    fun e he i => ⟨hm e he i,bd e he i⟩,?_,hs⟩,rfl,le_rfl⟩
  · intro l hl
    exact (hc _ (hr l hl).1 _ (hr l hl).1 l.1).1.le
  · intro l hl k hk' hlk
    exact ((hc _ (hr l hl).1 _ (hr k hk').1 l.1).2.2.2 k.1 hlk).le
  · intro i e he f hf hv
    have hh : u d e i = u d f i := congrArg (ctr d) hv
    have hp := hs e he f hf i
    have ht := incident hg (hF hf) i
    have hm' := hm f hf i
    rw [← hh] at ht hp hm'
    rw [← hv] at hm'
    exact chord hq (incident hg (hF he) i) ht hp (hm e he i) hm'

end ShearAux

open ShearAux in
theorem pick {K : ℝ} (hk : 1 ≤ K) : ∃ (J : ℕ) (L : ℝ) (S : Fin J → ℝ), 1 ≤ L ∧
    (∀ i, 0 < S i) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ {q d E T}, Good d E → Arc K η q d E T → ∃ c : Edge → Fin J,
      ∀ F ⊆ E, ∀ j, (∀ e ∈ F, c e = j) →
        ∃ b : Stage L (S j) T, b.E = F ∧ b.ε ≤ ε := by
  obtain ⟨J,L,S,c,hkl,hs,hc⟩ := palette hk
  refine ⟨J,L,S,hk.trans hkl,hs,?_⟩
  intro ε hε
  have hK := zero_lt_one.trans_le hk
  have hL := hK.trans_le hkl
  have hC : 0 < 30*K*L^2 := by positivity
  let η := min 1 (min ε (ε / (30*K*L^2)))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have hb : η ≤ min ε (ε / (30*K*L^2)) := min_le_right _ _
  have hsmall : 30*K*η*L^2 ≤ ε := by
    linarith only [(le_div_iff₀ hC).mp (hb.trans (min_le_right _ _))]
  refine ⟨η,hη,?_⟩
  intro q d E T hg ha
  refine ⟨c ∘ triple q d,?_⟩
  intro F hF j hj
  apply stage hk hkl hε hη hη' (hb.trans (min_le_left _ _)) hsmall hg ha hF
  intro e he f hf
  have hce : c (triple q d e) = j := hj e he
  rw [← hce]
  exact hc _ (triple_mem hk hg ha.base (hF he)) _ (triple_mem hk hg ha.base (hF hf))
    (hce.trans (hj f hf).symm)

end Erdos104.M
