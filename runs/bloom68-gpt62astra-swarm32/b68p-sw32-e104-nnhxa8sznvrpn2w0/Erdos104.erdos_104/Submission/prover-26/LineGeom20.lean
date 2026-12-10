import Submission.SameLine20
import FormalConjecturesUtil

/-! # Unit centers through two primaries on a common affine line -/

noncomputable section
namespace Erdos104.LineGeom20
open Finset Filter AffineMap
open scoped Affine EuclideanGeometry

private lemma dist_sq {q x : ℂ} (h : dist q x = 1) :
    (x.re-q.re)^2+(x.im-q.im)^2 = 1 := by
  have hn : ‖x-q‖ = 1 := by simpa [dist_eq_norm] using (dist_comm _ _).trans h
  have hq := Complex.sq_norm (x-q)
  rw [hn] at hq
  simpa [Complex.normSq_apply,sq] using hq.symm

private lemma mid (r s a b : ℝ) (hab : a ≠ b)
    (h₁ : (a-r)^2+s^2=1) (h₂ : (b-r)^2+s^2=1) : 2*r=a+b := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (a-b)*(2*r-(a+b))=0 by linear_combination h₂ - h₁)).resolve_left
  exact sub_ne_zero.mpr hab

private lemma eqns {q c : ℂ} {a b : ℝ} (hab : a ≠ b)
    (ha : dist q (a:ℂ) = 1) (hb : dist q (b:ℂ) = 1) (hc : dist q c = 1) :
    2*q.re = a+b ∧ 2*q.im*c.im = (c.re-a)*(c.re-b)+c.im^2 ∧ (a-b)^2+4*q.im^2=4 := by
  have h₁ : (a-q.re)^2+q.im^2=1 := by simpa using dist_sq ha
  have h₂ : (b-q.re)^2+q.im^2=1 := by simpa using dist_sq hb
  have h₃ := dist_sq hc
  have hr := mid q.re q.im a b hab h₁ h₂
  refine ⟨hr,?_,?_⟩
  · linear_combination h₁-h₃+(a-c.re)*hr
  · linear_combination 4*h₁+(-3*a+b+2*q.re)*(-hr)

lemma rel_of_centers {q c : ℂ} {a b : ℝ} (hab : a ≠ b)
    (ha : dist q (a:ℂ) = 1) (hb : dist q (b:ℂ) = 1) (hc : dist q c = 1) :
    LineWord20.Rel c a b := by
  obtain ⟨_,hy,hl⟩ := eqns hab ha hb hc
  unfold LineWord20.Rel
  calc _ = ((c.re-a)*(c.re-b)+c.im^2)^2+(a-b)^2*c.im^2 := by ring
       _ = _ := by rw [←hy]; linear_combination (c.im)^2*hl

lemma height_mem {q c : ℂ} {a b : ℝ} (hab : a ≠ b) (hac : (a:ℂ) ≠ c) (hbc : (b:ℂ) ≠ c)
    (ha : dist q (a:ℂ) = 1) (hb : dist q (b:ℂ) = 1) (hc : dist q c = 1) :
    0<c.im^2 ∧ c.im^2<4 := by
  obtain ⟨_,hy,hl⟩ := eqns hab ha hb hc
  constructor
  · apply sq_pos_of_ne_zero
    intro he
    have hprod : (c.re-a)*(c.re-b)=0 := by simpa [he] using hy.symm
    rcases mul_eq_zero.mp hprod with h | h
    · exact hac (Complex.ext (by simpa using (sub_eq_zero.mp h).symm) (by simpa using he.symm))
    · exact hbc (Complex.ext (by simpa using (sub_eq_zero.mp h).symm) (by simpa using he.symm))
  · have hq : q.im^2<1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hab)]
    have hq' : q.im ∈ Set.Ioo (-1) 1 := by constructor <;> nlinarith
    have hc' : (c.im-q.im)^2 ≤ 1 := by nlinarith [dist_sq hc, sq_nonneg (c.re-q.re)]
    have h₁ : -2<c.im := by nlinarith [hq'.1]
    have h₂ : c.im<2 := by nlinarith [hq'.2]
    nlinarith [mul_pos (sub_pos.mpr h₂) (show 0<c.im+2 by linarith)]

lemma center_unique {p q c : ℂ} {a b : ℝ} (hab : a ≠ b) (hv : c.im ≠ 0)
    (ha : dist p (a:ℂ) = 1) (hb : dist p (b:ℂ) = 1) (hc : dist p c = 1)
    (ha' : dist q (a:ℂ) = 1) (hb' : dist q (b:ℂ) = 1) (hc' : dist q c = 1) : p=q := by
  obtain ⟨hr,hy,_⟩ := eqns hab ha hb hc
  obtain ⟨hr',hy',_⟩ := eqns hab ha' hb' hc'
  apply Complex.ext
  · linarith
  · have hh := mul_right_cancel₀ hv (hy.trans hy'.symm)
    linarith


/-- Uniform count of distinct genuine centers with two primaries on the real
axis. The third input finset can be anywhere in the complex plane. -/
theorem real_axis (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (A B : Finset ℝ) (C Q : Finset ℂ),
    A.card ≤ n → B.card ≤ n → C.card ≤ n →
    (∀ q ∈ Q, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ (a:ℂ) ≠ c ∧ (b:ℂ) ≠ c ∧
      dist q (a:ℂ) = 1 ∧ dist q (b:ℂ) = 1 ∧ dist q c = 1) → K * Q.card ≤ n^2 := by
  filter_upwards [SameLine20.triples_littleO K] with n hn
  intro A B C Q hA hB hC hq
  let S := C.filter fun c => 0<c.im^2 ∧ c.im^2<4
  have hT := hn A B S hA hB ((card_filter_le ..).trans hC) (fun c hc => (mem_filter.mp hc).2)
  apply (Nat.mul_le_mul_left K _).trans hT
  apply card_le_card_of_forall_subsingleton (fun q (p : SameLine20.Triple) => p.1≠p.2.1 ∧ p.2.2.im≠0 ∧
    dist q (p.1:ℂ)=1 ∧ dist q (p.2.1:ℂ)=1 ∧ dist q p.2.2=1)
  · intro q hq'
    obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hh,hi,hj⟩ := hq q hq'
    have hz := height_mem hab hac hbc hh hi hj
    exact ⟨(a,b,c),SameLine20.mem_triples.mpr ⟨ha,hb,mem_filter.mpr ⟨hc,hz⟩,
      rel_of_centers hab hh hi hj⟩,hab,(show c.im ≠ 0 from fun e => (by simpa [e] using hz.1 : False)),hh,hi,hj⟩
  · intro t _ p hp q hq'
    obtain ⟨_,hab,hv,ha,hb,hc⟩ := hp; obtain ⟨_,_,_,ha',hb',hc'⟩ := hq'
    exact center_unique hab hv ha hb hc ha' hb' hc'

/-- A convenient equivariant version for secondary incidence arguments. Any
isometric coordinate change making the two sets real is allowed. -/
theorem isometric_axis (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ {P : Type*} [MetricSpace P]
    (e : P → ℂ), Isometry e → ∀ (A B C Q : Finset P),
    A.card ≤ n → B.card ≤ n → C.card ≤ n →
    (∀ a ∈ A, (e a).im = 0) → (∀ b ∈ B, (e b).im = 0) →
    (∀ q ∈ Q, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist q a = 1 ∧ dist q b = 1 ∧ dist q c = 1) → K * Q.card ≤ n^2 := by
  classical
  filter_upwards [real_axis K] with n hn
  intro P _ e he A B C Q hA hB hC hAi hBi hq
  rw [← card_image_of_injective Q he.injective]
  apply hn (A.image fun p => (e p).re) (B.image fun p => (e p).re) (C.image e) (Q.image e)
    (card_image_le.trans hA) (card_image_le.trans hB) (card_image_le.trans hC)
  intro y hy
  obtain ⟨q,hq',rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,h₁,h₂,h₃⟩ := hq _ hq'
  have ea : ((e a).re : ℂ) = e a := Complex.ext rfl (hAi _ ha).symm
  have eb : ((e b).re : ℂ) = e b := Complex.ext rfl (hBi _ hb).symm
  refine ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,_,mem_image_of_mem _ hc,?_,?_,?_,?_,?_,?_⟩
  · exact fun h => (he.injective.ne hab) (ea.symm.trans ((congrArg Complex.ofReal h).trans eb))
  · rw [ea]; exact he.injective.ne hac
  · rw [eb]; exact he.injective.ne hbc
  · rwa [ea,he.dist_eq]
  · rwa [eb,he.dist_eq]
  · rwa [he.dist_eq]

/-- Isometrically align any (nondegenerate) Euclidean line with the real axis. -/
lemma align {a b : ℂ} (hab : a ≠ b) : ∃ f : ℂ → ℂ, Isometry f ∧
    ∀ x ∈ line[ℝ, a,b], (f x).im = 0 := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let f (x : ℂ) := ((‖d‖:ℝ) : ℂ) * ((x-a)/d)
  refine ⟨f, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · simp only [f,dist_eq_norm,←mul_sub,←sub_div,norm_mul,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_norm,sub_sub_sub_cancel_right]
    field_simp [norm_ne_zero_iff.mpr hd]
  · intro x hx
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    simp [f,AffineMap.lineMap_apply,Complex.real_smul, d,sub_ne_zero.mpr hab.symm]

/-- Two arbitrary sets on one common affine line in the Euclidean plane,
with proper distinct witnesses and no restriction on the third family. -/
theorem plane_line (K : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ (A B C Q : Finset ℝ²) (x y : ℝ²), x ≠ y →
    A.card ≤ n → B.card ≤ n → C.card ≤ n →
    (∀ a ∈ A, a ∈ line[ℝ, x,y]) → (∀ b ∈ B, b ∈ line[ℝ, x,y]) →
    (∀ q ∈ Q, ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      dist q a=1 ∧ dist q b=1 ∧ dist q c=1) → K * Q.card ≤ n^2 := by
  filter_upwards [isometric_axis K] with n hn
  intro A B C Q x y hxy hA hB hC ha hb hq
  let e := Complex.orthonormalBasisOneI.repr.symm
  obtain ⟨f,hf,hz⟩ := align (e.injective.ne hxy)
  have hm (p : ℝ²) (hp : p ∈ line[ℝ, x,y]) : (f (e p)).im = 0 := by
    obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    apply hz
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    exact ⟨t,by simp [AffineMap.lineMap_apply]⟩
  exact hn (f ∘ e) (hf.comp e.isometry) A B C Q hA hB hC (fun a hh => hm a (ha a hh))
    (fun b hh => hm b (hb b hh)) hq

end Erdos104.LineGeom20
