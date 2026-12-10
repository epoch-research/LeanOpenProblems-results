import Submission.Proof.MateGateBisector

/-! Soundness and completeness of the polynomial masks, including exclusion
of collinear centers and pivots which are themselves input pins. -/
namespace MateGate.Solve
noncomputable section
open Finset SeedAmplify
open scoped Classical
variable {v : Fin 6 → ℂ} {p : ℂ} {c : Fin 3 → ℂ}

structure Frame (v : Fin 6 → ℂ) (p : ℂ) (c : Fin 3 → ℂ) : Prop where
  inj : Function.Injective c
  off : ∀ k, p ≠ v k
  pairs : ∀ i, v (first i) ≠ v (second i)
  unit : ∀ i, dist (c i) p=1
  bars : ∀ i, dist (c i) (v (first i))=1 ∧ dist (c i) (v (second i))=1

theorem frame_iff : Completes v p ↔ ∃ c, Frame v p c := by
  constructor
  · rintro ⟨c,h,g⟩; refine ⟨c,h,?_,fun i => (g i).2.2.1,fun i => (g i).2.2.2.1,fun i => (g i).2.2.2.2⟩
    intro k; fin_cases k <;> first | exact (g 0).1 | exact (g 1).1 | exact (g 2).1 | exact (g 0).2.1 | exact (g 1).2.1 | exact (g 2).2.1
  · rintro ⟨c,H⟩; exact ⟨c,H.inj,fun i => ⟨H.off _,H.off _,H.pairs i,H.unit i,H.bars i⟩⟩

/-- Cleared linear bisectors, without imposing nonsingularity yet. -/
theorem unit_num {K : Type*} [CommRing K] {s : Fin 3 → V K} {q : V K}
    (h : ∀ i, sqdist (s i) q=1) (b : Bool) : num s b=q b*den s := by
  have eq (i : Fin 3) : norm2 (s i)-norm2 (s 0) =
      2*q false*(s i false-s 0 false)+2*q true*(s i true-s 0 true) := by
    have hi := h i; have h0 := h 0; dsimp [norm2,sqdist] at *; linear_combination hi-h0
  cases b <;> dsimp [num,vec,den] <;> rw [eq 1,eq 2] <;> ring

theorem frame_num (H : Frame v p c) (b : Bool) : num (xy3 c) b=xy p b*den (xy3 c) :=
  unit_num (fun i => (unit_iff ..).mp (H.unit i)) b

private theorem gap_scale {s : Fin 3 → V ℝ} {p : ℂ} (h : ∀ b, num s b=xy p b*den s) (x : V ℝ) :
    gap s x = den s^2 * sqdist (xy p) x := by simp only [gap,sqdist,h]; ring

theorem side_product {K : Type*} [CommRing K] (s : Fin 3 → V K) : gap s (s 0) = sqdist (s 1) (s 0)*sqdist (s 2) (s 0)*sqdist (s 1) (s 2) := by
  dsimp [gap,sqdist,num,den,norm2,vec]; ring

theorem unit_den (inj : Function.Injective c) (unit : ∀ i, dist (c i) p=1) : den (xy3 c) ≠ 0 := by
  have gs := gap_scale (p := p) (s := xy3 c) (unit_num (fun i => (unit_iff ..).mp (unit i)))
  have nz {i j : Fin 3} (h : i ≠ j) : sqdist (xy (c i)) (xy (c j)) ≠ 0 := by rw [sqdist_eq]; exact pow_ne_zero _ (dist_ne_zero.mpr (inj.ne h))
  intro he
  have eq := (side_product (xy3 c)).symm.trans (gs _); rw [he] at eq
  exact (mul_ne_zero (mul_ne_zero (nz (by decide : (1:Fin 3)≠0)) (nz (by decide : (2:Fin 3)≠0))) (nz (by decide : (1:Fin 3)≠2))) (by simpa using eq)

theorem frame_tests (H : Frame v p c) : den (xy3 c) ≠ 0 ∧ defect (xy3 c)=0 ∧ avoid (xy6 v) (xy3 c) ≠ 0 := by
  have gs := gap_scale (frame_num H)
  have hd := unit_den H.inj H.unit
  refine ⟨hd,sum_eq_zero fun i _ => ?_,prod_ne_zero_iff.mpr (fun j _ => ?_)⟩
  · rw [gs,(unit_iff ..).mp ((dist_comm p (c i)).trans (H.unit i))]; ring
  · rw [gs,sqdist_eq]; exact mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (dist_ne_zero.mpr (H.off j)))

theorem inj_of_den (hd : den (xy3 c) ≠ 0) : Function.Injective c := by
  intro i j he; fin_cases i <;> fin_cases j <;> first | rfl | exfalso; apply hd; simp only [Fin.isValue,Fin.reduceFinMk] at he; simp [den,xy3,he] <;> ring

def decoded (s : Fin 3 → V ℝ) := cx fun b => num s b / den s

theorem decoded_num {s : Fin 3 → V ℝ} (hd : den s ≠ 0) (b : Bool) : num s b=xy (decoded s) b*den s := by
  simp [decoded,hd]

theorem tests_complete (pairs : ∀ i, v (first i) ≠ v (second i))
    (bars : ∀ i, dist (c i) (v (first i))=1 ∧ dist (c i) (v (second i))=1)
    (hd : den (xy3 c) ≠ 0) (hz : defect (xy3 c)=0) (ha : avoid (xy6 v) (xy3 c) ≠ 0) :
    Completes v (decoded (xy3 c)) := by
  let s := xy3 c; let q := decoded s
  have gs (x : V ℝ) : gap s x = den s^2*sqdist (xy q) x := gap_scale (decoded_num hd) x
  apply frame_iff.mpr; refine ⟨c,inj_of_den hd,?_,pairs,?_,bars⟩
  · intro j h; change q=v j at h; have hn := prod_ne_zero_iff.mp ha j (mem_univ _)
    apply hn; rw [gs,sqdist_eq,h,dist_self]; ring
  · intro i; apply (unit_iff ..).mpr
    have hi := (sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ (univ : Finset (Fin 3))) => sq_nonneg (gap s (s j)-den s^2))).mp hz i (mem_univ _)
    have eq := sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have e : sqdist (xy q) (s i)=1 := mul_left_cancel₀ (pow_ne_zero 2 hd) (by rw [gs] at eq; simpa using eq : den s^2*sqdist (xy q) (s i) = den s^2*1)
    rw [sqdist_eq,dist_comm]; exact (sqdist_eq ..).symm.trans e
end
end MateGate.Solve
