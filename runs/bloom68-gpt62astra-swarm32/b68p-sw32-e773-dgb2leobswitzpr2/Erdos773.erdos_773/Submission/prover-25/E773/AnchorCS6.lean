import Submission.E773.Defs
import Mathlib


/-! Exact integer parametrization used by the anchor Cauchy--Schwarz.
No assumptions on the signs of the integer inputs. Not a formalization of the analytic estimates. -/
namespace IntegerBox773

theorem norm_identity (d e x y : ℤ) :
    (d*x+e*y)^2 + (-(e*x)+d*y)^2 = (d*x-e*y)^2 + (e*x+d*y)^2 := by ring

theorem saturated {d e a b c : ℤ}
    (hd : d ≠ 0) (he : e ≠ 0)
    (hc1 : IsCoprime (2*e) (d^2+e^2)) (hc2 : IsCoprime (2*d) (d^2+e^2)) :
    (d^2+e^2)*a-(d^2-e^2)*b-2*d*e*c=0 ↔
    ∃ x y : ℤ, a=e*x+d*y ∧ b= -(e*x)+d*y ∧ c=d*x+e*y := by
  constructor
  · intro h
    have h₁ : 2*e ∣ a-b := hc1.dvd_of_dvd_mul_left
      ⟨d*c-e*b, by linear_combination h⟩
    have h₂ : 2*d ∣ a+b := hc2.dvd_of_dvd_mul_left
      ⟨e*c+d*b, by linear_combination h⟩
    obtain ⟨x, hx⟩ := h₁
    obtain ⟨y, hy⟩ := h₂
    have ha : a=e*x+d*y := by linarith
    have hb : b= -(e*x)+d*y := by linarith
    refine ⟨x, y, ha, hb, ?_⟩
    rw [ha,hb] at h
    have hh : (2*d*e)*(c-(d*x+e*y))=0 := by linear_combination -h
    rcases mul_eq_zero.mp hh with hde | hxy
    · exact False.elim ((mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) hd) he) hde)
    · exact sub_eq_zero.mp hxy
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    ring

theorem kernel_step (d e x y k : ℤ) :
    d*(x+e*k)-e*(y+d*k) = d*x-e*y ∧
    e*(x+e*k)+d*(y+d*k) = (e*x+d*y)+(d^2+e^2)*k ∧
    -(e*(x+e*k))+d*(y+d*k) = (-(e*x)+d*y)+(d^2-e^2)*k ∧
    d*(x+e*k)+e*(y+d*k) = (d*x+e*y)+(2*d*e)*k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end IntegerBox773


/-! Finite real anchor Cauchy--Schwarz, with the full signed pair sum on the right.
The integer kernel reindex has precisely one k per ordered pair, not a divisor weight. -/
namespace IntegerBox773
open Finset
open scoped BigOperators
noncomputable section

/-- The right side is a full square expansion over all anchor fibers; only the first factor
uses the restricted support S. No termwise inequality for a signed product is needed. -/
theorem fiberCS {ι κ : Type*} [DecidableEq κ] (W : Finset ι) (S : Finset κ)
    (p : ι → κ) (f : κ → ℝ) (g : ι → ℝ) (hs : ∀ s ∉ S, f s = 0) :
    (∑ w ∈ W, f (p w)*g w)^2 ≤ (∑ z ∈ S, (f z)^2) *
      ∑ a ∈ (W ×ˢ W).filter (fun a => p a.1=p a.2), g a.1*g a.2 := by
  classical
  let T := W.image p ∪ S
  let u (z : κ) (w : ι) := if p w=z then g w else 0
  let t (z : κ) := ∑ w ∈ W, u z w
  have hm (w : ι) (hw : w ∈ W) : p w ∈ T := mem_union_left _ (mem_image_of_mem p hw)
  have hf : ∑ z ∈ S, (f z)^2 = ∑ z ∈ T, (f z)^2 := by
    exact sum_subset subset_union_right (fun x _ hx => by simp [hs _ hx])
  have hfirst : ∑ z ∈ T, f z * t z = ∑ w ∈ W, f (p w)*g w := by
    simp only [t, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro w hw
    rw [sum_eq_single (p w)]
    · simp [u]
    · intro z _ hz; simp [u, Ne.symm hz]
    · intro h; exact (h (hm _ hw)).elim
  have hsecond : ∑ z ∈ T, (t z)^2 =
      ∑ a ∈ (W ×ˢ W).filter (fun a => p a.1=p a.2), g a.1*g a.2 := by
    rw [sum_filter, sum_product]
    simp only [t, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro w hw
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    rw [sum_eq_single (p w)]
    · by_cases h : p w=p v <;> simp [u, h, eq_comm, mul_comm]
    · intro z _ hz; simp [u, Ne.symm hz]
    · intro h; exact (h (hm _ hw)).elim
  rw [←hfirst, hf, ←hsecond]
  exact sum_mul_sq_le_sq_mul_sq T f t

abbrev ZP := ℤ × ℤ

def anch (d e : ℤ) (w : ZP) := d*w.1-e*w.2
def step (d e : ℤ) (w : ZP) (k : ℤ) : ZP := (w.1+e*k,w.2+d*k)
def lag (e : ℤ) (ww : ZP × ZP) := (ww.2.1-ww.1.1)/e

lemma step_lag {d e : ℤ} (hc : IsCoprime e d) (he : e≠0) {w w' : ZP}
    (h : anch d e w=anch d e w') : step d e w (lag e (w,w')) = w' := by
  obtain ⟨x,y⟩ := w; obtain ⟨x',y'⟩ := w'
  change d*x-e*y=d*x'-e*y' at h
  have hdiv : e ∣ x'-x := hc.dvd_of_dvd_mul_left ⟨y'-y, by linear_combination -h⟩
  obtain ⟨k,hk⟩ := hdiv
  have hh : x'=x+e*k := by linarith
  have hy : y'=y+d*k := by
    apply mul_left_cancel₀ he
    rw [hh] at h
    linear_combination h
  simp [hh,hy,lag,step,Int.mul_ediv_cancel_left _ he]

/-- Any finite K including all actual lags works, even if enlarged: the second 'endpoint in W'
condition in the target precisely cuts out fake extra indices. -/
lemma kernel_reindex (d e : ℤ) (hc : IsCoprime e d) (he : e≠0)
    (W : Finset ZP) (K : Finset ℤ) (G : ZP → ℝ)
    (hK : ∀ u ∈ W, ∀ v ∈ W, anch d e u=anch d e v → lag e (u,v) ∈ K) :
    (∑ ww ∈ (W ×ˢ W).filter (fun ww => anch d e ww.1=anch d e ww.2), G ww.1*G ww.2) =
     ∑ uk ∈ (W ×ˢ K).filter (fun uk => step d e uk.1 uk.2 ∈ W), G uk.1*G (step d e uk.1 uk.2) := by
  classical
  apply sum_nbij' (fun ww => (ww.1, lag e ww)) (fun uk => (uk.1,step d e uk.1 uk.2))
  · rintro ⟨u,v⟩ hv
    obtain ⟨hw,h⟩ := mem_filter.mp hv
    obtain ⟨hu,hv⟩ := mem_product.mp hw
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,hK _ hu _ hv h⟩, by simpa [step_lag hc he h] using hv⟩
  · rintro ⟨u,k⟩ hk
    obtain ⟨h, hs⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h).1,hs⟩, by simp [anch,step]; ring⟩
  · rintro ⟨u,v⟩ hv
    simp only [step_lag hc he (mem_filter.mp hv).2]
  · rintro ⟨u,k⟩ _
    simp [lag, step, Int.mul_ediv_cancel_left _ he]
  · rintro ⟨u,v⟩ hv
    simp only [step_lag hc he (mem_filter.mp hv).2]

end
end IntegerBox773


/-! Finite signed anchor reduction on [-N,N].  Everything is summed on explicit boxes. -/
namespace IntegerBox773
open Finset
open scoped BigOperators
noncomputable section

abbrev Tr := ℤ × ℤ × ℤ
def roots (N : ℕ) : Finset ℤ := Icc (- (N:ℤ)) (N:ℤ)
def params (N : ℕ) : Finset ZP := roots N ×ˢ roots N
def ctr (d e : ℤ) (w : ZP) : Tr :=
  (e*w.1+d*w.2, -(e*w.1)+d*w.2, d*w.1+e*w.2)
def sft (d e k : ℤ) (t : Tr) : Tr :=
  (t.1+(d^2+e^2)*k, t.2.1+(d^2-e^2)*k, t.2.2+(2*d*e)*k)
def planeOK (d e : ℤ) (t : Tr) := (d^2+e^2)*t.1-(d^2-e^2)*t.2.1-2*d*e*t.2.2=0
def triBox (N : ℕ) := roots N ×ˢ (roots N ×ˢ roots N)
noncomputable def planeSet (N : ℕ) (d e : ℤ) : Finset Tr :=
  (triBox N).filter (fun t => (d^2+e^2)*t.1-(d^2-e^2)*t.2.1-2*d*e*t.2.2=0)

theorem ctr_step (d e k : ℤ) (w : ZP) :
    ctr d e (step d e w k) = sft d e k (ctr d e w) := by
  ext <;> simp [ctr,sft,step] <;> ring

theorem runs_in_box {c x B : ℤ} (_hB : 0≤B) (hc : 1≤c) (hi : -(c*x)≤B ∧ c*x≤B) :
    -B≤x ∧ x≤B := by
  constructor
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0≤ -x by omega)]
  · by_contra h; push Not at h
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0≤x by omega)]

theorem mem_params {d e : ℤ} (hd : 0<d) (he : 0<e) (N : ℕ) (w : ZP)
    (h₁ : (ctr d e w).1 ∈ roots N) (h₂ : (ctr d e w).2.1 ∈ roots N) : w ∈ params N := by
  obtain ⟨x,y⟩ := w
  simp only [ctr, roots, mem_Icc] at h₁ h₂
  refine mem_product.mpr ⟨mem_Icc.mpr ?_, mem_Icc.mpr ?_⟩
  · apply runs_in_box (by positivity) (show 1≤e by omega); constructor <;> linarith
  · apply runs_in_box (by positivity) (show 1≤d by omega); constructor <;> linarith

def reverseCtr (d e : ℤ) (t : Tr) : ZP := ((t.1-t.2.1)/(2*e),(t.1+t.2.1)/(2*d))

theorem reverse_ctr {d e : ℤ} (hd : d≠0) (he : e≠0) (w : ZP) :
    reverseCtr d e (ctr d e w) = w := by
  obtain ⟨x,y⟩ := w
  apply Prod.ext
  · change ((e*x+d*y)-(- (e*x)+d*y))/(2*e)=x
    rw [show (e*x+d*y)-(- (e*x)+d*y)=(2*e)*x by ring,Int.mul_ediv_cancel_left _ (by exact mul_ne_zero (by decide) he)]
  · change ((e*x+d*y)+(- (e*x)+d*y))/(2*d)=y
    rw [show (e*x+d*y)+(- (e*x)+d*y)=(2*d)*y by ring,Int.mul_ediv_cancel_left _ (by exact mul_ne_zero (by decide) hd)]

theorem ctr_reverse {d e : ℤ} (hd : d≠0) (he : e≠0)
    (hc1 : IsCoprime (2*e) (d^2+e^2)) (hc2 : IsCoprime (2*d) (d^2+e^2))
    (t : Tr) (ht : planeOK d e t) : ctr d e (reverseCtr d e t)=t := by
  obtain ⟨a,b,c⟩ := t
  obtain ⟨x,y,ha,hb,hc⟩ := (saturated hd he hc1 hc2).1 ht
  have eq : (a,b,c)=ctr d e (x,y) := by
    simp only [ctr,Prod.mk.injEq]; exact ⟨ha,hb,hc⟩
  rw [eq,reverse_ctr hd he]

/-- Exact expansion of the physical square with the anchor removed. R stands for the
product of the three other functions in order (L3,L4,L1), allowing arbitrary signs. -/
theorem physicalFiberCS (N : ℕ) (d e : ℤ) (hd : 0<d) (he : 0<e) (hc : IsCoprime e d)
    (hc1 : IsCoprime (2*e) (d^2+e^2)) (hc2 : IsCoprime (2*d) (d^2+e^2))
    (F : ℤ → ℝ) (R : Tr → ℝ)
    (hF : ∀ z ∉ roots N, F z=0) (hR : ∀ t ∉ triBox N, R t=0) :
    (∑ w ∈ params N, F (anch d e w) * R (ctr d e w))^2 ≤
    (∑ z ∈ roots N, (F z)^2) *
      ∑ k ∈ roots (2*N), ∑ t ∈ planeSet N d e, R t * R (sft d e k t) := by
  classical
  let W := params N
  let K := roots (2*N)
  let G := fun w => R (ctr d e w)
  have hlag (u : ZP) (hu : u∈W) (v : ZP) (hv : v∈W) (ha : anch d e u=anch d e v) : lag e (u,v)∈K := by
    have eq := congrArg Prod.fst (step_lag hc he.ne' ha)
    change u.1+e*lag e (u,v)=v.1 at eq
    have hu' := mem_Icc.mp (mem_product.mp hu).1
    have hv' := mem_Icc.mp (mem_product.mp hv).1
    apply mem_Icc.mpr; push_cast
    apply runs_in_box (by positivity) (show 1≤e by omega); constructor <;> linarith
  have act (w : ZP) (hw : G w≠0) : w∈W := by
    have h : ctr d e w ∈ triBox N := by_contra fun hs => hw (hR _ hs)
    exact mem_params hd he N w (mem_product.mp h).1 (mem_product.mp (mem_product.mp h).2).1
  have base := fiberCS W (roots N) (anch d e) F G hF
  refine le_trans base (le_of_eq (congrArg (fun v : ℝ => (∑ z ∈ roots N, (F z)^2)*v) ?_))
  rw [kernel_reindex d e hc he.ne' W K G hlag]
  calc
    _ = ∑ uk ∈ W ×ˢ K, G uk.1 * G (step d e uk.1 uk.2) := by
      apply sum_subset (filter_subset _ _); intro uk hu hn
      have hzero : G (step d e uk.1 uk.2)=0 := by_contra fun h => hn (mem_filter.mpr ⟨hu,act _ h⟩)
      simp [hzero]
    _ = ∑ k ∈ K, ∑ w ∈ W, R (ctr d e w)*R (sft d e k (ctr d e w)) := by
      rw [sum_product, sum_comm]; simp [G,ctr_step]
    _ = _ := by
      apply sum_congr rfl; intro k _
      have no (w : ZP) (hw : ctr d e w ∉ planeSet N d e) : R (ctr d e w)=0 := by
        apply hR; intro h
        apply hw; refine mem_filter.mpr ⟨h,?_⟩; simp [ctr]; ring
      rw [←sum_subset (s₁ := W.filter (fun w => ctr d e w∈planeSet N d e)) (s₂:=W)
        (f:=fun w => R (ctr d e w)*R (sft d e k (ctr d e w))) (filter_subset _ _) (by
          intro w hw hn
          have h : ctr d e w∉planeSet N d e := by intro h; exact hn (mem_filter.mpr ⟨hw,h⟩)
          simp [no w h])]
      apply sum_nbij' (ctr d e) (reverseCtr d e)
      · intro w hw; exact (mem_filter.mp hw).2
      · intro t ht
        obtain ⟨hbox, hplane⟩ := mem_filter.mp ht
        have eq := ctr_reverse hd.ne' he.ne' hc1 hc2 t hplane
        refine mem_filter.mpr ⟨?_,by rw [eq]; exact ht⟩
        apply mem_params hd he N
        · rw [eq]; exact (mem_product.mp hbox).1
        · rw [eq]; exact (mem_product.mp (mem_product.mp hbox).2).1
      · intro w _; exact reverse_ctr hd.ne' he.ne' w
      · intro t ht; exact ctr_reverse hd.ne' he.ne' hc1 hc2 t (mem_filter.mp ht).2
      · intro w _; rfl

/-- The one projective coprimality suffices for primitiveness, saturation and kernel. -/
theorem from_UV {d e : ℤ} (hc : IsCoprime (d^2-e^2) (2*d*e)) :
    IsCoprime e d ∧ IsCoprime (2*e) (d^2+e^2) ∧ IsCoprime (2*d) (d^2+e^2) := by
  obtain ⟨s,t,h⟩:= hc
  refine ⟨⟨t*d-s*e,s*d+t*e,?_⟩,⟨t*d-s*e,s,?_⟩,⟨s*d+t*e,-s,?_⟩⟩ <;>
    linear_combination h

def dlt (f : ℤ → ℝ) (h n : ℤ) := f (n+h)*f n

/-- Normalizations are exactly D/N² for each physical form, D/N for the outer lag sum,
and 1/N for the anchor L² norm. The input functions may be signed. -/
theorem normalizedPhysicalCS (N : ℕ) (_hN : 0<N) (d e : ℤ) (hd : 0<d) (he : 0<e)
    (hc : IsCoprime (d^2-e^2) (2*d*e)) (f1 f2 f3 f4 : ℤ → ℝ)
    (hf1 : ∀ n ∉ roots N, f1 n=0) (hf2 : ∀ n ∉ roots N, f2 n=0)
    (hf3 : ∀ n ∉ roots N, f3 n=0) (hf4 : ∀ n ∉ roots N, f4 n=0) :
    let D := d^2+e^2
    let U := d^2-e^2
    let V := 2*d*e
    (((D:ℝ) / (N:ℝ)^2) * ∑ w ∈ params N, f1 (d*w.1+e*w.2)*f2 (anch d e w)*
      f3 (e*w.1+d*w.2)*f4 (-(e*w.1)+d*w.2))^2 ≤
    ((∑ n ∈ roots N, (f2 n)^2)/(N:ℝ)) * (((D:ℝ)/(N:ℝ)) *
      ∑ k ∈ roots (2*N), ((D:ℝ)/(N:ℝ)^2) * ∑ t ∈ planeSet N d e,
        dlt f3 (D*k) t.1 * dlt f4 (U*k) t.2.1 * dlt f1 (V*k) t.2.2) := by
  classical
  dsimp only
  let R (t : Tr) := f3 t.1*f4 t.2.1*f1 t.2.2
  have hr : ∀ t ∉ triBox N, R t=0 := by
    intro t h; by_cases ha : t.1∈roots N
    · by_cases hb : t.2.1∈roots N
      · have hc' : t.2.2∉roots N := fun h' => h (mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,h'⟩⟩)
        simp [R,hf1 _ hc']
      · simp [R,hf4 _ hb]
    · simp [R,hf3 _ ha]
  obtain ⟨hcop,hc1,hc2⟩ := from_UV hc
  have base := physicalFiberCS N d e hd he hcop hc1 hc2 f2 R hf2 hr
  have input_eq (w : ZP) : f2 (anch d e w)*R (ctr d e w) =
      f1 (d*w.1+e*w.2)*f2 (anch d e w)*f3 (e*w.1+d*w.2)*f4 (-(e*w.1)+d*w.2) := by
    simp [ctr,R]; ring
  have out_eq (t : Tr) (k : ℤ) : R t * R (sft d e k t)=
      dlt f3 ((d^2+e^2)*k) t.1 * dlt f4 ((d^2-e^2)*k) t.2.1 * dlt f1 ((2*d*e)*k) t.2.2 := by
    simp [R,sft,dlt]; ring
  simp_rw [input_eq, out_eq] at base
  rw [mul_pow, ← mul_sum]
  convert! mul_le_mul_of_nonneg_left base (sq_nonneg (((d^2+e^2:ℤ):ℝ)/(N:ℝ)^2)) using 1
  ring

end
end IntegerBox773
#print axioms IntegerBox773.normalizedPhysicalCS


/-! Adapter to the common E773 definitions. -/
namespace E773
open Finset IntegerBox773
open scoped BigOperators
noncomputable section

/-- Unrestricted in the integer parameter w but exact on the saturated triple plane. -/
def signedLag6 (N : ℕ) (a : Ang) (k : ℤ) (f₃ f₄ f₁ : RF) : ℝ :=
  ((D a:ℝ)/(N:ℝ)^2) * ∑ t ∈ planeSet N a.1 a.2,
    dlt f₃ (D a*k) t.1 * dlt f₄ (U a*k) t.2.1 * dlt f₁ (V a*k) t.2.2

/-- For the actual E773 physical form and signed inputs, without an anchor-mask error.
The double sum is on actual integer roots (including k=0, easy to subtract before Fourier). -/
theorem anchorCS6 {N : ℕ} (hN : 0<N) (a : Ang) (ha : 0<a.2 ∧ a.2<a.1)
    (hc : IsCoprime (U a) (V a)) (f₁ f₂ f₃ f₄ : RF)
    (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (pos N) f₃) (hf₄ : supp (pos N) f₄) :
    (form N a f₁ f₂ f₃ f₄)^2 ≤ l2sq N f₂ * (((D a:ℝ)/(N:ℝ)) *
      ∑ k ∈ (box (2*N)).filter (fun k => |D a*k|<(N:ℤ)), signedLag6 N a k f₃ f₄ f₁) := by
  classical
  have bf (f : RF) (hf : supp (pos N) f) (z : ℤ) (hz : z ∉ roots N) : f z=0 := by
    apply hf; intro hh; apply hz
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hh; exact mem_Icc.mpr ⟨by omega,h₂⟩
  have g := normalizedPhysicalCS N hN a.1 a.2 (lt_trans ha.1 ha.2) ha.1 hc
    f₁ f₂ f₃ f₄ (bf _ hf₁) (bf _ hf₂) (bf _ hf₃) (bf _ hf₄)
  have lag0 (k : ℤ) (h : ¬ |D a*k|<(N:ℤ)) : signedLag6 N a k f₃ f₄ f₁=0 := by
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro t _
    suffices hh : dlt f₃ (D a*k) t.1=0 by rw [hh]; ring
    dsimp [dlt]
    by_cases hh : t.1 ∈ pos N
    · have hh' : t.1+D a*k ∉ pos N := by
        intro hx; apply h; rw [abs_lt]
        obtain ⟨a₁,a₂⟩ := mem_Icc.mp hh; obtain ⟨b₁,b₂⟩ := mem_Icc.mp hx
        omega
      rw [hf₃ _ hh',zero_mul]
    · rw [hf₃ _ hh,mul_zero]
  have cut : (∑ k ∈ (box (2*N)).filter (fun k => |D a*k|<(N:ℤ)), signedLag6 N a k f₃ f₄ f₁) =
      ∑ k ∈ box (2*N), signedLag6 N a k f₃ f₄ f₁ := by
    apply sum_subset (filter_subset _ _); intro k hk hn
    exact lag0 k (fun hf => hn (mem_filter.mpr ⟨hk,hf⟩))
  rw [cut]
  simpa only [form, l2sq, mean, params, sum_product, signedLag6, L₁,L₂,L₃,L₄,
    anch,D,U,V,roots,box,Tr] using g

end
end E773
#print axioms E773.anchorCS6
