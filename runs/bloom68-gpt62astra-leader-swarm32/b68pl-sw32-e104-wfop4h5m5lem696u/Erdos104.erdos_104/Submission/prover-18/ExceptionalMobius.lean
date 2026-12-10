import Submission.AngularGrid
import Submission.RelEnergy

/-! Incidence estimate for the exceptional normalized family on complementary concentric circles. -/
namespace Erdos104.ExceptionalMobius

noncomputable section
open Finset AngularGrid RelEnergy Asymptotics Filter

/-- Squared-input relation; it is symmetric in the two site labels `x,y`. -/
def rel (R S u x y : ℂ) : Prop := S*(u^2+x*y) = R*u*(x+y)

/-- Normalized Möbius code for composing at the parameters `u,v`, `u ≠ v`. -/
def comp (R S u v : ℂ) : MobCode where
  a := (S^2*v^2-R^2*(u*v))/(R*S*(v-u))
  b := (S^2*u^2-R^2*(u*v))/(R*S*(v-u))
  c := u*v

private lemma comp_sum {R S u v : ℂ} (hR : R≠0) (hS : S≠0) (he : u≠v) :
    (comp R S u v).a - (comp R S u v).b = (S/R)*(u+v) := by
  dsimp [comp]; field_simp [hR,hS,sub_ne_zero.mpr he.symm]; ring

lemma comp_det_ne {R S u v : ℂ} (hR : R≠0) (hS : S≠0) (hu : u≠0) (hv : v≠0)
    (he : u≠v) (hr : R^2≠S^2) :
    (comp R S u v).a*(comp R S u v).b + (comp R S u v).c ≠ 0 := by
  have det : (comp R S u v).a*(comp R S u v).b + (comp R S u v).c =
      (u*v*(R^2-S^2)/(R*S*(v-u)))^2 := by
    dsimp [comp]; field_simp [hR,hS,sub_ne_zero.mpr he.symm]; ring
  rw [det]; exact pow_ne_zero _ (div_ne_zero (mul_ne_zero (mul_ne_zero hu hv) (sub_ne_zero.mpr hr))
    (mul_ne_zero (mul_ne_zero hR hS) (sub_ne_zero.mpr he.symm)))

lemma comp_rel {R S u v t x y : ℂ} (hR : R≠0) (hS : S≠0) (he : u≠v)
    (hx : rel R S u t x) (hy : rel R S v t y) : (comp R S u v).Rel x y := by
  unfold rel at hx hy
  dsimp [comp,MobCode.Rel]
  field_simp [hR,hS,sub_ne_zero.mpr he.symm]
  linear_combination (R*u-S*x)*hy - (R*v-S*y)*hx

lemma rel_unique {R S u t x y : ℂ} (hu : u≠0) (hr : R^2≠S^2)
    (hx : rel R S u t x) (hy : rel R S u t y) : x=y := by
  unfold rel at hx hy
  have hk : S*t-R*u ≠ 0 := by
    intro he
    have h : (S^2-R^2)*u^2=0 := by linear_combination S*hx-(S*x-R*u)*he
    exact ((mul_ne_zero (sub_ne_zero.mpr hr.symm) (pow_ne_zero 2 hu)) h)
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (S*t-R*u)*(x-y)=0 by linear_combination hx - hy)).resolve_left hk

lemma rel_comm {R S u t x : ℂ} : rel R S u t x ↔ rel R S u x t := by
  dsimp [rel]; rw [mul_comm t x, add_comm t x]

private lemma eq_or_swap {u v w z : ℂ} (hs : u+v=w+z) (hp : u*v=w*z) :
    (u,v)=(w,z) ∨ (u,v)=(z,w) := by
  have h : (u-w)*(u-z)=0 := by linear_combination u*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · have := sub_eq_zero.mp h; left; exact Prod.ext this (by linear_combination hs - this)
  · have := sub_eq_zero.mp h; right; exact Prod.ext this (by linear_combination hs - this)

lemma comp_fiber (U : Finset ℂ) (R S : ℂ) (hR : R≠0) (hS : S≠0) (h : MobCode) :
    (U.offDiag.filter fun p : ℂ × ℂ ↦ comp R S p.1 p.2=h).card ≤ 2 := by
  classical
  let F := U.offDiag.filter fun p : ℂ × ℂ ↦ comp R S p.1 p.2 = h
  change F.card ≤ 2
  obtain ha|ha := F.eq_empty_or_nonempty
  · simp [ha]
  obtain ⟨q,hq⟩ := ha
  apply (card_le_card (t:={q,(q.2,q.1)}) ?_).trans Finset.card_le_two
  intro p hp
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  obtain ⟨hq',he'⟩ := mem_filter.mp hq
  have hcomp := he.trans he'.symm
  have hsum : p.1+p.2=q.1+q.2 := by
    apply mul_left_cancel₀ (div_ne_zero hS hR)
    rw [← comp_sum hR hS (mem_offDiag.mp hp').2.2, ← comp_sum hR hS (mem_offDiag.mp hq').2.2, hcomp]
  have hprod : p.1*p.2=q.1*q.2 := congrArg MobCode.c hcomp
  rcases eq_or_swap hsum hprod with he|he <;> simp_all

open Classical in
private def row (R S : ℂ) (A : Finset ℂ) (u t : ℂ) : Finset ℂ :=
  A.filter (rel R S u t)

open Classical in
def squareEdges (R S : ℂ) (A U : Finset ℂ) : Finset (ℂ × ℂ × ℂ) :=
  (A ×ˢ U ×ˢ A).filter (fun p ↦ rel R S p.2.1 p.1 p.2.2)

/-- Actual exceptional triples in unsquared normalization `(a,e,b)` on the unit circle. -/
def edges (R S : ℂ) (A U : Finset ℂ) : Finset (ℂ × ℂ × ℂ) :=
  (A ×ˢ U ×ˢ A).filter (fun p ↦ S*(p.2.1^4+p.1^2*p.2.2^2)-R*p.2.1^2*(p.1^2+p.2.2^2)=0)

private lemma le_littleO_const (f g : ℕ → ℕ) (C : ℕ) (B : ℕ → ℝ) (hle : ∀ n, f n ≤ C*g n)
    (hg : (fun n ↦ (g n:ℝ)) =o[atTop] B) : (fun n ↦ (f n:ℝ)) =o[atTop] B := by
  apply IsBigO.trans_isLittleO _ (hg.const_mul_left (C:ℝ))
  apply isBigO_of_le; intro n
  simp only [Real.norm_natCast, norm_mul]
  exact_mod_cast hle n

theorem squareEdges_isLittleO (A U : ℕ → Finset ℂ) (R S : ℕ → ℂ)
    (hA : ∀ n, (A n).card ≤ n) (hU : ∀ n, (U n).card ≤ n)
    (huA : ∀ n, ∀ z ∈ A n, ‖z‖ = 1) (huU : ∀ n, ∀ u∈U n, u≠0)
    (hR : ∀ n, R n≠0) (hS : ∀ n, S n≠0) (hr : ∀ n, R n^2 ≠ S n^2) :
    (fun n ↦ ((squareEdges (R n) (S n) (A n) (U n)).card:ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := by
  classical
  let c (n : ℕ) (p : ℂ × ℂ) := comp (R n) (S n) p.1 p.2
  let H (n : ℕ) := (U n).offDiag.image (c n)
  have hH (n : ℕ) : (H n).card ≤ n^2 := by
    apply card_image_le.trans
    calc
      _ ≤ ((U n) ×ˢ (U n)).card := card_le_card (by intro x hx; obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hx; exact mem_product.mpr ⟨h1,h2⟩)
      _ ≤ n^2 := by simp only [card_product,sq]; gcongr <;> exact hU n
  have hdet (n : ℕ) : ∀ h∈H n, h.a*h.b+h.c ≠ 0 := by
    intro h hh; obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    obtain ⟨hp,hq,hne⟩ := mem_offDiag.mp hp
    exact comp_det_ne (hR n) (hS n) (huU n _ hp) (huU n _ hq) hne (hr n)
  let T (n : ℕ) (p : ℂ × ℂ) := trace (A n) (c n p)
  have hT (n : ℕ) : traceTotal (U n) (T n) ≤ 2 * ∑ h∈H n, (trace (A n) h).card := by
    have hf : ∀ u ∈ (U n).offDiag, c n u ∈ H n := fun _ hu ↦ mem_image_of_mem _ hu
    rw [traceTotal, mul_sum, ← sum_fiberwise_of_maps_to hf]
    apply sum_le_sum; intro h hh
    calc
      _ = ∑ _u ∈ (U n).offDiag.filter (c n · = h), (trace (A n) h).card := by
        apply sum_congr rfl; intro u hu; dsimp [T]; rw [(mem_filter.mp hu).2]
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (trace (A n) h).card (comp_fiber (U n) (R n) (S n) (hR n) (hS n) h)
  have heq (n : ℕ) : (squareEdges (R n) (S n) (A n) (U n)).card = triples (A n) (U n) (row (R n) (S n) (A n)) :=
    card_edges_eq_triples (A n) (U n) (A n) (fun t u x ↦ rel (R n) (S n) u t x)
  simp_rw [heq]
  apply triples_isLittleO A U _ T 1 1 hA hU
  · intro n u hu t _; apply card_le_one.mpr; intro x hx y hy
    exact rel_unique (huU n u hu) (hr n) (mem_filter.mp hx).2 (mem_filter.mp hy).2
  · intro n u hu x; apply card_le_one.mpr; intro t ht s hs
    exact rel_unique (huU n u hu) (hr n) (rel_comm.mp (mem_filter.mp (mem_filter.mp ht).2).2)
      (rel_comm.mp (mem_filter.mp (mem_filter.mp hs).2).2)
  · intro n p hp t _ w hw
    obtain ⟨hx,hy⟩ := mem_product.mp hw
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx; obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact mem_trace.mpr ⟨mem_product.mpr ⟨hx,hy⟩,comp_rel (hR n) (hS n) (mem_offDiag.mp hp).2.2 hx' hy'⟩
  · exact le_littleO_const _ _ 2 _ hT (sum_trace_isLittleO A H hA hH huA hdet)

private lemma sqFiber (A : Finset ℂ) (z : ℂ) : (A.filter (·^2=z)).card ≤ 2 := by
  classical
  obtain h|⟨x,hx⟩ := (A.filter (·^2=z)).eq_empty_or_nonempty
  · simp [h]
  apply (card_le_card (t:={x,-x}) ?_).trans Finset.card_le_two
  intro y hy
  exact (Finset.mem_insert.trans (or_congr Iff.rfl mem_singleton)).mpr
    (sq_eq_sq_iff_eq_or_eq_neg.mp ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm))

/-- Pulling a triple back through coordinate-wise squaring costs at most eight. -/
theorem edges_le (R S : ℂ) (A U : Finset ℂ) :
    (edges R S A U).card ≤ 8*(squareEdges R S (A.image (·^2)) (U.image (·^2))).card := by
  classical
  let f (p : ℂ × ℂ × ℂ) := (p.1^2,p.2.1^2,p.2.2^2)
  let E := edges R S A U; let T := squareEdges R S (A.image (·^2)) (U.image (·^2))
  have hf : Set.MapsTo f (↑E) (↑T) := by
    intro p hp; obtain ⟨hp,hr⟩ := mem_filter.mp hp
    obtain ⟨ha,hu,hb⟩ := Finset.mem_product.mp hp |>.imp_right Finset.mem_product.mp
    apply mem_filter.mpr; refine ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hb⟩⟩,?_⟩
    dsimp [f,rel]; linear_combination hr
  have hk (p : ℂ × ℂ × ℂ) : (E.filter (f · = p)).card ≤ 8 := by
    apply (card_le_card (t:=(A.filter (·^2=p.1)) ×ˢ (U.filter (·^2=p.2.1)) ×ˢ (A.filter (·^2=p.2.2))) ?_).trans
    · simp only [card_product]; exact Nat.mul_le_mul (sqFiber A _) (Nat.mul_le_mul (sqFiber U _) (sqFiber A _))
    · intro q hq; obtain ⟨hq,he⟩ := mem_filter.mp hq
      obtain ⟨ha,hu,hb⟩ := Finset.mem_product.mp (mem_filter.mp hq).1 |>.imp_right Finset.mem_product.mp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst he⟩, mem_product.mpr
        ⟨mem_filter.mpr ⟨hu,congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.1) he⟩,mem_filter.mpr ⟨hb,congrArg (fun p : ℂ × ℂ × ℂ ↦ p.2.2) he⟩⟩⟩
  change E.card ≤ 8*T.card
  rw [card_eq_sum_card_fiberwise hf]; simpa [Nat.mul_comm] using sum_le_sum (s:=T) (fun p _ ↦ hk p)

/-- The exceptional relation on unit site labels contributes subquadratically many ordered triples.
The positive complementary radii parameters are allowed to vary with `n`. -/
theorem edges_isLittleO (A U : ℕ → Finset ℂ) (R S : ℕ → ℝ)
    (hA : ∀ n, (A n).card ≤ n) (hU : ∀ n, (U n).card ≤ n)
    (huA : ∀ n, ∀ z ∈ A n, ‖z‖=1) (huU : ∀ n, ∀ e∈U n, ‖e‖=1)
    (hR : ∀ n, 0<R n) (hS : ∀ n, 0<S n) (hne : ∀ n, R n≠S n) :
    (fun n ↦ ((edges (R n) (S n) (A n) (U n)).card:ℝ)) =o[atTop] (fun n : ℕ ↦ (n:ℝ)^2) := by
  classical
  apply le_littleO_const _ _ 8 _ (fun n ↦ edges_le (R n) (S n) (A n) (U n))
  apply squareEdges_isLittleO
  · exact fun n ↦ card_image_le.trans (hA n)
  · exact fun n ↦ card_image_le.trans (hU n)
  · intro n z hz; obtain ⟨a,ha,rfl⟩ := mem_image.mp hz; simp [norm_pow,huA n a ha]
  · intro n u hu; obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    apply pow_ne_zero; intro hz; simpa [hz] using huU n e he
  · exact fun n ↦ Complex.ofReal_ne_zero.mpr (hR n).ne'
  · exact fun n ↦ Complex.ofReal_ne_zero.mpr (hS n).ne'
  · intro n h; norm_cast at h
    exact hne n (by simpa only [sq_eq_sq₀ (hR n).le (hS n).le] using h)

end
end Erdos104.ExceptionalMobius
