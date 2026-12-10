import Submission.D713LatinTable
import Submission.D713LatinRounding

/-! Approximate closure from approximate commutation **and** the Latin column
test. At a reference column `x`, the predicted product index is obtained by
conjugating `f i` by the column completion `p x`. This is exactly bijective in
`j`, even though the row and column completions need not agree everywhere. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [Nonempty X]

private theorem err_chain {Z : Type*} (a b c d e f g h : Z) : err a h ≤
    err a b + err b c + err c d + err d e + err e f + err f g + err g h := by
  linarith only [err_tri a b c,err_tri a c d,err_tri a d e,err_tri a e f,err_tri a f g,err_tri a g h]

/-- The propagation bound, before trimming any rows. -/
theorem Tests.predict {f p : X → Equiv.Perm X} {δ : ℝ} (H : Tests f p δ) :
    ∃ q : X → Equiv.Perm X, avg (fun i ↦ cost f (f i,q i)) ≤ 13*δ := by
  let m (i x : X) := err (f i x) (p x i)
  let c (i j x : X) := err (f i (f j x)) (f j (f i x))
  let M (x : X) := avg (fun i ↦ m i x)
  let C (x : X) := avg (fun i ↦ avg (fun j ↦ c i j x))
  let q (x i : X) := (p x)⁻¹ * f i * p x
  have apply_q (x i j : X) : f i (p x j) = p x (q x i j) := by simp [q,Equiv.Perm.mul_apply]
  have prop (x i j l : X) : err (f i (f j (p x l))) (f (q x i j) (p x l)) ≤
      m l x + c j l x + c i l (f j x) + m j x + m (q x i j) x + c (q x i j) l x + m l x := by
    have hh := err_chain (f i (f j (p x l))) (f i (f j (f l x))) (f i (f l (f j x)))
      (f l (f i (f j x))) (f l (f i (p x j))) (f l (f (q x i j) x)) (f (q x i j) (f l x)) (f (q x i j) (p x l))
    simp only [err_perm] at hh
    rw [err_symm (p x l),apply_q x i j,err_symm (p x (q x i j)),err_symm (f l (f (q x i j) x))] at hh
    exact hh
  have one (x i j : X) : loss f (f i,q x i) j ≤ avg (fun l ↦
      m l x + c j l x + c i l (f j x) + m j x + m (q x i j) x + c (q x i j) l x + m l x) := by
    refine Eq.trans_le ?_ (avg_mono (prop x i j))
    exact (avg_perm (p x) (fun y ↦ err (f i (f j y)) (f (q x i j) y))).symm
  have qm (x i : X) : avg (fun j ↦ m (q x i j) x) = M x := avg_perm (q x i) (fun j ↦ m j x)
  have qc (x i : X) : avg (fun j ↦ avg (fun l ↦ c (q x i j) l x)) = C x := avg_perm (q x i) (fun j ↦ avg (fun l ↦ c j l x))
  have mid (x : X) : avg (fun i ↦ avg (fun j ↦ avg (fun l ↦ c i l (f j x)))) =
      avg (fun j ↦ C (f j x)) := avg_swap _
  have bound (x : X) : avg (fun i ↦ cost f (f i,q x i)) ≤
      4*M x + 2*C x + avg (fun j ↦ C (f j x)) := by
    have hh := avg_mono fun i ↦ avg_mono (one x i)
    simp only [avg_add,avg_const,qm,qc,mid] at hh
    change avg (fun i ↦ cost f (f i,q x i)) ≤ M x + C x + avg (fun j ↦ C (f j x)) + M x + M x + C x + M x at hh
    linarith only [hh]
  have hM : avg M ≤ δ := (avg_swap (fun x i ↦ m i x)).le.trans H.match_col
  have hC : avg C ≤ 3*δ := by
    change avg (fun x ↦ avg (fun i ↦ avg (fun j ↦ c i j x))) ≤ _
    rw [avg_swap (fun x i ↦ avg (fun j ↦ c i j x))]
    simp_rw [avg_swap (fun x j ↦ c _ j x)]
    exact H.commute
  have hmid : avg (fun x ↦ avg (fun j ↦ C (f j x))) = avg C := by
    rw [avg_swap (fun x j ↦ C (f j x))]; simp
  obtain ⟨x,hx⟩ := exists_le_avg fun x ↦ avg (fun i ↦ cost f (f i,q x i))
  have hh := avg_mono bound
  simp only [avg_add,avg_mul,hmid] at hh
  exact ⟨q x,by linarith only [hx,hh,hM,hC]⟩

/-- Markov trimming with one combined error per row. The retained column
agreements certify separation, independently of product prediction. -/
theorem Tests.model {f p : X → Equiv.Perm X} {δ e : ℝ} (H : Tests f p δ)
    (he : 0 < e) (he' : e ≤ 1/8) (hδ : 15*δ ≤ e^2) : Nonempty (RowModel f e) := by
  obtain ⟨q,hq⟩ := H.predict
  let m (i : X) := avg fun x ↦ err (f i x) (p x i)
  let t (i : X) := cost f (f i,q i) + hd (f i)⁻¹ (f i) + m i
  have mnn (i : X) : 0 ≤ m i := avg_nn fun _ ↦ err_nn ..
  have cnn (i : X) : 0 ≤ cost f (f i,q i) := avg_nn fun _ ↦ loss_nn ..
  have tnn (i : X) : 0 ≤ t i := add_nonneg (add_nonneg (cnn _) (hd_nn ..)) (mnn _)
  have tm : avg t ≤ 15*δ := by
    change avg (fun i ↦ _ + _ + _) ≤ _; simp only [avg_add]
    have hm : avg m ≤ δ := H.match_col
    linarith only [hq,H.invol,hm]
  refine ⟨{good := fun i ↦ t i ≤ e, shift := q, outside := ?_, separated := ?_, invol := ?_, accurate := ?_}⟩
  · simp only [not_le]; have hm := (avg_markov t tnn e).trans (tm.trans hδ)
    exact le_of_mul_le_mul_left (by simpa only [sq] using hm) he
  · intro i j hi hj hij
    have pt (x : X) : 1 ≤ err (f i x) (p x i) + err (f i x) (f j x) + err (f j x) (p x j) := by
      have hh := err_tri (p x i) (f j x) (p x j)
      have ht := err_tri (p x i) (f i x) (f j x)
      rw [err_perm,show err i j = 1 from bit_pos hij] at hh
      rw [err_symm (p x i) (f i x)] at ht; linarith
    have hh := avg_mono pt; simp only [avg_const,avg_add] at hh
    change 1 ≤ m i + hd (f i) (f j) + m j at hh
    dsimp only [t] at hi hj
    linarith only [hh,hi,hj,cnn i,cnn j,hd_nn (f i)⁻¹ (f i), hd_nn (f j)⁻¹ (f j),he']
  · intro i hi; dsimp only [t] at hi; linarith only [hi,cnn i,mnn i,he']
  · intro i hi; dsimp only [t] at hi; linarith only [hi,hd_nn (f i)⁻¹ (f i),mnn i]

end
end D713.Latin
