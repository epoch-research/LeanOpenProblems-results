import Submission.Proof.VerticalCutImplicit

/-! Count actual smooth monotone branches. Enclose the finite sample in a
box. Maximize a barrier on each closed branch in the box. One of TWO
horizontal tilts has a nonzero tangential polar modulo the curve, so all
maxima together have a mixed plane Bézout bill. No projection fiber is
removed merely because another point in that fiber is critical. -/
namespace Research104.VerticalCut.Arc
noncomputable section
open MvPolynomial Finset Set Filter
open scoped Classical Topology

theorem arc_count {I : Type*} [Fintype I] (e : Axes) (q b : PP) (ir : Irreducible q) (x : I → Plane)
    (good : ∀ i,x i∈locus e q b) (sep : ∀ i j,Together (S := locus e q b) (x i) (x j) → i=j) :
    Fintype.card I ≤ 12*q.totalDegree*(q.totalDegree+b.totalDegree+6) := by
  cases isEmpty_or_nonempty I with
  | inl empty => simp
  | inr nonempty =>
    let i₀ := Classical.choice nonempty
    let R : ℝ := 1+∑ i, (|(x i).1|+|(x i).2|)
    let inside (z : Plane) := |z.1|<R ∧ |z.2|<R
    have all (i) : inside (x i) := by
      have le := single_le_sum (s := univ) (fun j _ ↦ add_nonneg (abs_nonneg (x j).1) (abs_nonneg (x j).2)) (mem_univ i)
      dsimp [inside,R]; constructor <;> linarith only [le,abs_nonneg (x i).1,abs_nonneg (x i).2]
    let K := (Icc (-R) R) ×ˢ (Icc (-R) R)
    have compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have member {z} (h : inside z) : z∈K := ⟨abs_le.mp h.1.le,abs_le.mp h.2.le⟩
    let Q := pderiv (e 1) q
    let face (i : Fin 2) : PP := C (R^2)-X (e i)^2
    let w : PP := (Q*b*face 0*face 1)^2
    let H (c : ℝ) : PP := w*(X (e 0)+C c)
    have f0 (z : Plane) : val e (face 0) z=R^2-z.1^2 := by simp [val,face,pos]
    have f1 (z : Plane) : val e (face 1) z=R^2-z.2^2 := by simp [val,face,pos]
    have hw (z : Plane) : val e w z=(val e Q z*val e b z*(R^2-z.1^2)*(R^2-z.2^2))^2 := by simp only [w,val,map_pow,map_mul] at *; rw [f0,f1]
    have hH (z : Plane) (c : ℝ) : val e (H c) z=val e w z*(z.1+c) := by simp [H,val,pos]
    have strict {u : ℝ} (h : |u|<R) : 0<R^2-u^2 := by nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp h).2) (show 0<R+u by linarith only [(abs_lt.mp h).1])]
    have wpos (i) : 0<val e w (x i) := by rw [hw]; apply sq_pos_of_ne_zero; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (good i).2.1 (good i).2.2) (strict (all i).1).ne') (strict (all i).2).ne'
    have tilt (z : Plane) (c : ℝ) : val e (tangent e q (H c)) z = val e (tangent e q w) z*(z.1+c)+val e Q z*val e w z := by
      simp [H,tangent,Q,val,pos]; ring
    obtain ⟨c,cp,nz⟩ : ∃ c : ℝ, R<c ∧ val e (tangent e q (H c)) (x i₀)≠0 := by
      by_cases n : val e (tangent e q (H (R+1))) (x i₀)≠0
      · exact ⟨R+1,by linarith,n⟩
      refine ⟨R+2,by linarith,?_⟩; intro h; rw [tilt] at h n
      exact (mul_ne_zero (good i₀).2.1 (wpos i₀).ne' : val e Q (x i₀)*val e w (x i₀)≠0) (by push Not at n; linear_combination (R+2+(x i₀).1)*n-(R+1+(x i₀).1)*h)
    have non : ¬q∣tangent e q (H c) := by rintro ⟨a,eq⟩; apply nz; change eval _ _=0; rw [eq,map_mul]; exact mul_eq_zero_of_left (good i₀).1 _
    let A (i : I) := {z | Together (S := locus e q b) (x i) z}
    have closedQ : IsClosed {z | val e q z=0} := isClosed_eq (smooth e q).continuous continuous_const
    have zer (i) : closure (A i) ⊆ {z | val e q z=0} := closure_minimal (fun z hz ↦ (hz.choose.stays hz.choose_spec.2).1) closedQ
    have initial (i) : x i ∈ closure (A i) ∩ K := ⟨subset_closure (refl (local_locus e q b) (good i)),member (all i)⟩
    choose y hy hm using fun i ↦ (compact.inter_left isClosed_closure).exists_isMaxOn ⟨x i,initial i⟩ (smooth e (H c)).continuous.continuousOn
    have wins (i) : 0<val e (H c) (y i) := by
      apply lt_of_lt_of_le _ (hm i (initial i)); rw [hH]; apply mul_pos (wpos i); linarith only [cp,(abs_lt.mp (all i).1).1]
    have use (i) : y i∈locus e q b ∧ inside (y i) := by
      have h := (wins i).ne'; rw [hH,hw] at h
      obtain ⟨h,_⟩ := mul_ne_zero_iff.mp h; have h := (pow_ne_zero_iff (by decide : 2≠0)).mp h
      obtain ⟨h,h₂⟩ := mul_ne_zero_iff.mp h; obtain ⟨h,h₁⟩ := mul_ne_zero_iff.mp h; obtain ⟨nq,nb⟩ := mul_ne_zero_iff.mp h
      have lt {u : ℝ} (h : u∈Icc (-R) R) (n : R^2-u^2≠0) : |u|<R := (abs_le.mpr h).lt_of_ne (fun eq ↦ n (by rw [←eq,sq_abs,sub_self]))
      exact ⟨⟨zer i (hy i).1,nq,nb⟩,lt (hy i).2.1 h₁,lt (hy i).2.2 h₂⟩
    have same (i) := close_class (local_locus e q b) (hy i).1 (use i).1
    have inj : Function.Injective y := fun i j eq ↦ sep i j ((same i).trans (local_locus e q b) (eq ▸ (same j).symm))
    have on (i) : val e (tangent e q (H c)) (y i)=0 := by
      apply max_tangent e q b _ _ (use i).1
      have op : IsOpen {z | inside z} := (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
      filter_upwards [op.mem_nhds (use i).2] with z hz reach
      exact hm i ⟨subset_closure ((same i).trans (local_locus e q b) reach),member hz⟩
    have bill := Bezout.degree ir non (pos e ∘ y) ((pos_inj e).comp inj) (fun i ↦ ⟨(use i).1.1,on i⟩)
    have faceD (i) : (face i).totalDegree ≤ 2 := (totalDegree_sub ..).trans (by simp only [totalDegree_C,totalDegree_X_pow]; decide)
    have bg : w.totalDegree ≤ 2*(q.totalDegree+b.totalDegree+4) := by
      apply (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ _)
      exact (totalDegree_mul ..).trans (by have a := totalDegree_mul (Q*b) (face 0); have h := totalDegree_mul Q b; have := PacketBlock.partial_degree (e 1) q; change Q.totalDegree≤_ at this; have := faceD 0; have := faceD 1; omega)
    have hd : (H c).totalDegree ≤ w.totalDegree+1 := (totalDegree_mul ..).trans (Nat.add_le_add_left ((totalDegree_add ..).trans (by simp)) _)
    have td : (tangent e q (H c)).totalDegree ≤ q.totalDegree+(H c).totalDegree := (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (PacketBlock.partial_degree ..) (PacketBlock.partial_degree ..))) ((totalDegree_mul ..).trans (Nat.add_le_add (PacketBlock.partial_degree ..) (PacketBlock.partial_degree ..))))
    exact bill.trans ((Nat.mul_le_mul_left (2*q.totalDegree) (show (tangent e q (H c)).totalDegree≤6*(q.totalDegree+b.totalDegree+6) by omega)).trans_eq (by ring))
end
end Research104.VerticalCut.Arc
