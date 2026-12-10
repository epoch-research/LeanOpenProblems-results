import Mathlib

/-! Rational circle factors, and the quadratic jets of their finite products. -/
namespace TokenJet
open Complex Filter
open scoped Topology
set_option maxHeartbeats 1200000
noncomputable section

/-- `n = 1 - i*s` is the common inward normal axis. The factor normalizes a
circle parameterized by its Cayley coordinate `w`. -/
def factor (n : ℂ) (η lam e x : ℝ) : ℂ :=
  let w : ℂ := ↑(e*x/(2*η))
  (1 - ↑(lam*η)*n*(e:ℂ)^2
    + (2*(η:ℂ)*n - 1 - ↑(lam*η)*n*(e:ℂ)^2)*(I*w))/(1-I*w)

/-- Exact, not merely asymptotic, second-order remainder of `factor`. -/
def rem2 (n : ℂ) (η lam e x : ℝ) : ℂ :=
  let w : ℂ := ↑(e*x/(2*η))
  ((-n)*(x:ℂ)^2/(2*η) - ↑(lam*η)*n*(1+I*w))/(1-I*w)

private theorem den_ne (w : ℝ) : 1 - I*(w:ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem factor_expand (n : ℂ) {η : ℝ} (hη : η ≠ 0) (lam e x : ℝ) :
    factor n η lam e x = 1 + (e:ℂ)*(I*n)*(x:ℂ) + (e:ℂ)^2 * rem2 n η lam e x := by
  have den := den_ne (e*x/(2*η))
  have hη' : (η:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  unfold factor rem2
  dsimp only
  rw [div_eq_iff den, add_mul, mul_assoc ((e:ℂ)^2), div_mul_cancel₀ _ den]
  push_cast
  field_simp [hη']
  ring_nf
  rw [I_sq]
  ring

theorem rem2_zero (n : ℂ) (η lam x : ℝ) : rem2 n η lam 0 x = -n*(x:ℂ)^2/(2*η) - ↑(lam*η)*n := by
  simp [rem2]

variable {α : Type*} {L : Filter α}

theorem rem2_lim (n : ℂ) (η lam : ℝ) {e x : α → ℝ} {d : ℝ}
    (he : Tendsto e L (𝓝 0)) (hx : Tendsto x L (𝓝 d)) :
    Tendsto (fun t => rem2 n η lam (e t) (x t)) L (𝓝 (-n*(d:ℂ)^2/(2*η) - ↑(lam*η)*n)) := by
  let emb := @Complex.continuous_ofReal

  have hx' := emb.continuousAt.tendsto.comp hx
  have hw : Tendsto (fun t => (((e t*x t/(2*η)):ℝ):ℂ)) L (𝓝 0) := by
    have h := emb.continuousAt.tendsto.comp ((he.mul hx).div_const (2*η))
    simpa [Function.comp_def] using h
  have hiw := (tendsto_const_nhds (x := I) (f := L)).mul hw
  have hden := (tendsto_const_nhds (x:=(1:ℂ)) (f := L)).sub hiw
  have h1 := ((tendsto_const_nhds (x := -n) (f := L)).mul (hx'.pow 2)).div_const (2*(η:ℂ))
  have h2 := (tendsto_const_nhds (x := ((lam*η:ℝ):ℂ)*n) (f := L)).mul ((tendsto_const_nhds (x:=(1:ℂ)) (f := L)).add hiw)
  have h := (h1.sub h2).div hden (by simp)
  simpa [rem2, Function.comp_def, Pi.div_def] using h


/-- A jet is specified by its exact first-order displacement (which itself can
vary in the perturbation) and the limit of the exact quadratic remainder. -/
def Jet (L : Filter α) (e : α → ℝ) (n : ℂ) (f : α → ℂ) (x : α → ℝ) (b : ℂ) : Prop :=
  ∃ R : α → ℂ, (∀ t, f t = 1 + (e t:ℂ)*(I*n)*(x t:ℂ) + (e t:ℂ)^2 * R t) ∧
    Tendsto R L (𝓝 b)

theorem factor_jet (n : ℂ) {η : ℝ} (hη : η ≠ 0) (lam : ℝ) {e x : α → ℝ} {d : ℝ}
    (he : Tendsto e L (𝓝 0)) (hx : Tendsto x L (𝓝 d)) :
    Jet L e n (fun t => factor n η lam (e t) (x t)) x (-n*(d:ℂ)^2/(2*η) - ↑(lam*η)*n) :=
  ⟨_, fun _ => factor_expand _ hη _ _ _, rem2_lim _ _ _ he hx⟩

/-- Exact quadratic product rule for rational near-identity factors. -/
theorem Jet.mul {e x y : α → ℝ} {n b c : ℂ} {f g : α → ℂ} {d k : ℝ}
    (hf : Jet L e n f x b) (hg : Jet L e n g y c) (he : Tendsto e L (𝓝 0))
    (hx : Tendsto x L (𝓝 d)) (hy : Tendsto y L (𝓝 k)) :
    Jet L e n (fun t => f t*g t) (fun t => x t+y t) (b+c-n^2*(d:ℂ)*(k:ℂ)) := by
  rcases hf with ⟨r,hr,hrl⟩
  rcases hg with ⟨q,hq,hql⟩
  let R := fun t => r t+q t-n^2*(x t:ℂ)*(y t:ℂ) + (e t:ℂ)*(I*n)*((x t:ℂ)*q t+(y t:ℂ)*r t) + (e t:ℂ)^2*r t*q t
  refine ⟨R, ?_, ?_⟩
  · intro t
    dsimp only
    rw [hr,hq]
    simp only [R, ofReal_add]
    ring_nf
    rw [I_sq]
    ring
  · have e' : Tendsto (fun t => (e t:ℂ)) L (𝓝 0) := by simpa [Function.comp_def] using continuous_ofReal.continuousAt.tendsto.comp he
    have x' : Tendsto (fun t => (x t:ℂ)) L (𝓝 (d:ℂ)) := continuous_ofReal.continuousAt.tendsto.comp hx
    have y' : Tendsto (fun t => (y t:ℂ)) L (𝓝 (k:ℂ)) := continuous_ofReal.continuousAt.tendsto.comp hy
    have h₁ := (hrl.add hql).sub (((tendsto_const_nhds (x:=n^2)).mul x').mul y')
    have h₂ := (e'.mul (tendsto_const_nhds (x := I*n))).mul ((x'.mul hql).add (y'.mul hrl))
    have h₃ := ((e'.pow 2).mul hrl).mul hql
    have h := (h₁.add h₂).add h₃
    simpa [R] using h

theorem jet_one (e : α → ℝ) (n : ℂ) : Jet L e n (fun _ => 1) (fun _ => 0) 0 :=
  ⟨fun _ => 0, by simp, tendsto_const_nhds⟩

variable {ι : Type*}

/-- Quadratic jet of a finite product. The term involving the cross products
is written in terms of the total first displacement and the sum of squares. -/
theorem jet_prod (S : Finset ι) (e : α → ℝ) (n : ℂ) (f : ι → α → ℂ) (x : ι → α → ℝ)
    (d : ι → ℝ) (b : ι → ℂ) (he : Tendsto e L (𝓝 0))
    (hx : ∀ i ∈ S, Tendsto (x i) L (𝓝 (d i))) (hf : ∀ i ∈ S, Jet L e n (f i) (x i) (b i)) :
    Jet L e n (fun t => ∏ i ∈ S, f i t) (fun t => ∑ i ∈ S, x i t)
      ((∑ i ∈ S, b i) - n^2/2 * (((∑ i ∈ S, d i):ℂ)^2 - ↑(∑ i ∈ S, (d i)^2))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (jet_one (L:=L) e n)
  | @insert i S hi ih =>
    have hxS : ∀ j ∈ S, Tendsto (x j) L (𝓝 (d j)) := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hfS := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : Tendsto (fun t => ∑ j ∈ S, x j t) L (𝓝 (∑ j ∈ S, d j)) := tendsto_finsetSum S hxS
    have h := (hf i (Finset.mem_insert_self ..)).mul (ih hxS hfS) he (hx i (Finset.mem_insert_self ..)) hsum
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ofReal_add]
    convert h using 1
    push_cast
    ring


/-- A chart-normalized jet, with a real height coefficient `h`. Here `d` is
expected to be the limit of `x`. For `f = ∏ᵢ fᵢ`, the real heights add. -/
def JetN (L : Filter α) (e : α → ℝ) (n : ℂ) (f : α → ℂ) (x : α → ℝ) (d h : ℝ) : Prop :=
  ∃ b : ℂ, Jet L e n f x b ∧ (b/n).re = (h-d^2)/2

private theorem normal_ne {n : ℂ} (hn : n.re = 1) : n ≠ 0 := by
  intro h; rw [h,zero_re] at hn; exact zero_ne_one hn

theorem factor_jetN {n : ℂ} (hn : n.re = 1) {η : ℝ} (hη : η ≠ 0) (lam : ℝ)
    {e x : α → ℝ} {d : ℝ} (he : Tendsto e L (𝓝 0)) (hx : Tendsto x L (𝓝 d)) :
    JetN L e n (fun t => factor n η lam (e t) (x t)) x d ((1 - 1/η)*d^2 - 2*lam*η) := by
  refine ⟨_, factor_jet n hη lam he hx, ?_⟩
  rw [show (-n * (d:ℂ)^2 / (2*η) - ↑(lam*η)*n)/n = ((-d^2/(2*η)-lam*η : ℝ):ℂ) by
        rw [div_eq_iff (normal_ne hn)]; push_cast; ring, ofReal_re]
  ring

theorem JetN.mul {e x y : α → ℝ} {n : ℂ} {d k h l : ℝ} {f g : α → ℂ}
    (hf : JetN L e n f x d h) (hg : JetN L e n g y k l) (hn : n.re = 1)
    (he : Tendsto e L (𝓝 0)) (hx : Tendsto x L (𝓝 d)) (hy : Tendsto y L (𝓝 k)) :
    JetN L e n (fun t => f t*g t) (fun t => x t+y t) (d+k) (h+l) := by
  rcases hf with ⟨b, hb, eb⟩
  rcases hg with ⟨c, hc, ec⟩
  refine ⟨_, hb.mul hc he hx hy, ?_⟩
  rw [show (b+c-n^2*(d:ℂ)*(k:ℂ))/n = b/n+c/n-n*(d:ℂ)*(k:ℂ) by field_simp [normal_ne hn]]
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, eb, ec, hn, one_mul]
  ring

theorem jetN_prod (S : Finset ι) (e : α → ℝ) (n : ℂ) (f : ι → α → ℂ) (x : ι → α → ℝ)
    (d h : ι → ℝ) (hn : n.re = 1) (he : Tendsto e L (𝓝 0))
    (hx : ∀ i ∈ S, Tendsto (x i) L (𝓝 (d i))) (hf : ∀ i ∈ S, JetN L e n (f i) (x i) (d i) (h i)) :
    JetN L e n (fun t => ∏ i ∈ S, f i t) (fun t => ∑ i ∈ S, x i t) (∑ i ∈ S, d i) (∑ i ∈ S, h i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨0, jet_one (L:=L) e n, by simp⟩
  | @insert i S hi ih =>
    have hxS : ∀ j ∈ S, Tendsto (x j) L (𝓝 (d j)) := fun j hj => hx j (Finset.mem_insert_of_mem hj)
    have hfS := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : Tendsto (fun t => ∑ j ∈ S, x j t) L (𝓝 (∑ j ∈ S, d j)) := tendsto_finsetSum S hxS
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self ..)).mul (ih hxS hfS) hn he (hx i (Finset.mem_insert_self ..)) hsum

/-- The exact product of all normalized perturbation factors at all prefixes
of a label has the chart required by `TokenPhysicalRat`. The sums and products
here are definitionally equal to the corresponding `TokenProduct.jet/eval`. -/
theorem prefix_chart [Fintype ι] {m : ℕ} (σ : ι → Fin m) (e : α → ℝ) (n : ℂ)
    (g : Fin m → ℂ) (η lam : Fin m → ℝ) (x : α → ι → Fin m → ℝ) (d : ι → Fin m → ℝ)
    (hn : n.re = 1) (hη : ∀ l, η l ≠ 0) (he : Tendsto e L (𝓝 0))
    (hx : ∀ j l, Tendsto (fun t => x t j l) L (𝓝 (d j l))) :
    let T := ∑ j, ∑ l ∈ Finset.Iio (σ j), d j l
    let H := ∑ j, ∑ l ∈ Finset.Iio (σ j), ((1 - 1/η l)*(d j l)^2 - 2*lam l*η l)
    let B := ∏ j, ∏ l ∈ Finset.Iio (σ j), g l
    ∃ (u : α → ℝ) (v : α → ℂ) (V : ℂ), Tendsto u L (𝓝 T) ∧ Tendsto v L (𝓝 V) ∧
      (V / n).re = (H - T^2)/2 ∧ ∀ t,
      (∏ j, ∏ l ∈ Finset.Iio (σ j), (g l * factor n (η l) (lam l) (e t) (x t j l))) =
        B * (1 + (e t:ℂ)*(I*n)*(u t:ℂ) + (e t:ℂ)^2 * v t) := by
  dsimp only
  let f := fun (j : ι) (l : Fin m) (t : α) => factor n (η l) (lam l) (e t) (x t j l)
  let h := fun (j : ι) (l : Fin m) => (1-1/η l)*(d j l)^2 - 2*lam l*η l
  let u := fun (j : ι) (t : α) => ∑ l ∈ Finset.Iio (σ j), x t j l
  let D := fun j => ∑ l ∈ Finset.Iio (σ j), d j l
  let F := fun j t => ∏ l ∈ Finset.Iio (σ j), f j l t
  let H := fun j => ∑ l ∈ Finset.Iio (σ j), h j l
  have hu (j : ι) : Tendsto (u j) L (𝓝 (D j)) := tendsto_finsetSum _ (fun l _ => hx j l)
  have hj (j : ι) : JetN L e n (F j) (u j) (D j) (H j) :=
    jetN_prod (Finset.Iio (σ j)) e n (f j) (fun l t => x t j l) (d j) (h j) hn he
      (fun l _ => hx j l) (fun l _ => factor_jetN hn (hη l) _ he (hx j l))
  obtain ⟨V, ⟨v,equiv,hv⟩,hV⟩ := jetN_prod Finset.univ e n F u D H hn he (fun j _ => hu j) (fun j _ => hj j)
  refine ⟨fun t => ∑ j, u j t, v, V, tendsto_finsetSum _ (fun j _ => hu j), hv, hV, ?_⟩
  intro t
  simp only [Finset.prod_mul_distrib]
  rw [←equiv t]

end
end TokenJet
