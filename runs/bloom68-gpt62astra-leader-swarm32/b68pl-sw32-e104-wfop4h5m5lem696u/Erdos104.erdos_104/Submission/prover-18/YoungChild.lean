import Submission.YoungOrder
import Submission.YoungOverlap

/-! # Young overlap to an actual retained child -/

noncomputable section
namespace Erdos104.YoungOrder.Frame
open Finset YoungOverlap
variable {X Y Z R : Type*} (F : Frame X Y Z R)

lemma subμ : ∑ e∈F.S,F.μ e ≤ 1 := (F.a.prod F.b).restrict_sum_le _ _ F.ij
    (fun e he => mem_product.mpr ⟨F.xmem e he,F.ymem e he⟩)
lemma subν : ∑ e∈F.S,F.ν e ≤ 1 := (F.a.prod F.c).restrict_sum_le _ _ F.ik
    (fun e he => mem_product.mpr ⟨F.xmem e he,F.zmem e he⟩)
lemma subξ : ∑ e∈F.S,F.ξ e ≤ 1 := (F.b.prod F.c).restrict_sum_le _ _ F.jk
    (fun e he => mem_product.mpr ⟨F.ymem e he,F.zmem e he⟩)

lemma super (P : Pattern F.S) (hμ : ∀e∈F.S, P.a e≤F.μ e) (hν : ∀e∈F.S,P.b e≤F.ν e)
    (hξ : ∀e∈F.S,P.c e≤F.ξ e) {κ ρ : ℝ} (ht : 1-κ ≤ ∑e∈F.S,P.w e) (hr : 0≤ρ) (hκ : 12*κ≤ρ^2) :
    F.err ≤ 9*κ+3*ρ := by
  let Q : Pattern F.S := {
    a:=F.μ,b:=F.ν,c:=F.ξ,w:=P.w,
    a0:=fun e he => (P.a0 _ he).trans (hμ e he), b0:=fun e he => (P.b0 _ he).trans (hν e he),
    c0:=fun e he => (P.c0 _ he).trans (hξ e he),sub_a:=F.subμ,sub_b:=F.subν,sub_c:=F.subξ,
    cube:=fun e he => (P.cube e he).trans (mul_le_mul (mul_le_mul (hμ e he) (hν e he)
      (P.b0 _ he) ((P.a0 _ he).trans (hμ e he))) (hξ e he) (P.c0 _ he)
      (mul_nonneg ((P.a0 _ he).trans (hμ e he)) ((P.b0 _ he).trans (hν e he)))) }
  have h (Q : Pattern F.S) (hq : 1-κ ≤ ∑ e∈F.S,Q.w e) : ∑ e∈F.S,|Q.a e-Q.b e|≤ρ :=
    (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) hr).mp ((Q.tv_sq hq).trans hκ)
  obtain ⟨hm,hn,hx⟩ := Q.marginals ht
  have h1 := h Q ht; have h2 := h Q.rot ht; have h3 := h Q.rot.rot ht
  dsimp only [Q,Pattern.rot] at hm hn hx h1 h2 h3; unfold err; linarith

/-- A uniform tolerance for the presence of an actual near-full child. Neither the
ambient class-product (`μ`,`ν`,`ξ`) nor the true child-volume product is silently
identified with the mark mass `w`. Both occurrences of the overlap lemma matter. -/
theorem tolerance (ε : ℝ) (hε : 0<ε) : ∃ κ, 0<κ ∧ κ<1 ∧
    ∀ (X Y Z R : Type*) [LinearOrder X] [LinearOrder Y] (F : Frame X Y Z R),
      F.Ordered → ∀ P : Pattern F.S,
      (∀ e∈F.S,P.a e≤F.μ e) → (∀ e∈F.S,P.b e≤F.ν e) → (∀ e∈F.S,P.c e≤F.ξ e) →
      1-κ ≤ ∑ e∈F.S,P.w e → ∃ e∈F.S, 1-ε ≤ P.a e ∧ 1-ε ≤ P.b e ∧ 1-ε ≤ P.c e := by
  let η := min (ε/8) (1/4)
  let ρ := η^2/24
  let κ := ρ^2/12
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hη1 : η≤1/4 := min_le_right ..
  have hηe : η≤ε/8 := min_le_left ..
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρ' : ρ≤η/24 := by dsimp [ρ]; nlinarith [mul_le_mul_of_nonneg_left hη1 hη.le]
  have hκ : 0<κ := by dsimp [κ]; positivity
  have hκ' : κ≤ρ/12 := by dsimp [κ]; nlinarith [mul_le_mul_of_nonneg_right (show ρ≤1 by linarith) hρ.le]
  have herr : 9*κ+3*ρ<η^2/2 := by dsimp [ρ] at hκ' ⊢; nlinarith [sq_pos_of_pos hη]
  refine ⟨κ,hκ,by linarith,?_⟩
  intro X Y Z R _ _ F hF P ha hb hc ht
  have hr : 12*κ≤ρ^2 := by dsimp [κ]; linarith
  obtain ⟨e,he,hp⟩ := F.heavy_pair hF hη hη1 ((F.super P ha hb hc ht hρ.le hr).trans_lt herr)
  obtain ⟨h1,h2,h3⟩ := P.extract_actual ht hρ.le hr ha F.subμ e he hp.le
  exact ⟨e,he,by linarith,by linarith,by linarith⟩
end Erdos104.YoungOrder.Frame
