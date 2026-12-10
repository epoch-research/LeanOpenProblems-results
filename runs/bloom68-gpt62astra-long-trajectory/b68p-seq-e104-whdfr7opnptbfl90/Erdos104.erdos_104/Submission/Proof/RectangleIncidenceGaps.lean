import Submission.Proof.PacketBlockWarren

/-! # A countable scalar projection of a real hypersurface is uniformly finite

Compactify the witnesses of a *finite sample* by adding a sphere equation.
A gap in a countable output image supplies each side of a disjoint slab.
No noncompact branch at infinity can then spoil the boundary gap. -/
namespace Audit104.RectangleIncidence
noncomputable section
open PacketBlock MvPolynomial Set Finset Metric
open scoped Classical
variable {v I : Type*} [Fintype v] [Fintype I]

theorem zero_projection_count (f : Pol v) (j : v) (C₀ : Set ℝ) (hc : C₀.Countable)
    (hout : ∀ t, eval t f = 0 → t j ∈ C₀) (t : I → Pt v) (hz : ∀ a, eval (t a) f = 0)
    (hi : Function.Injective (fun a ↦ t a j)) :
    Fintype.card I ≤ (2*max f.totalDegree 2+1)^(Fintype.card v+1) := by
  let val a := t a j
  let d (e : I × I) := if e.1 = e.2 then 1 else dist (val e.1) (val e.2)
  obtain ⟨δ,hδ,hsmall⟩ := common_small d (fun e ↦ by dsimp [d]; split <;> simp_all [dist_pos,hi.ne_iff,val])
  have sep {a b : I} (h : a ≠ b) : δ < dist (val a) (val b) := by simpa [d,h] using hsmall (a,b)
  have gap (a : I) : ∃ r ∈ Ioo 0 (δ/2), ∀ w ∈ C₀, dist w (val a) ≠ r := by
    obtain ⟨r,hr,hr'⟩ := ((hc.image (fun w ↦ dist w (val a))).dense_compl ℝ).exists_mem_open
      isOpen_Ioo (Set.nonempty_Ioo.mpr (half_pos hδ))
    exact ⟨r,hr',fun w hw h ↦ hr ⟨w,hw,h⟩⟩
  choose r hr hgap using gap
  let B : ℝ := 1 + ∑ a, ∑ i, (t a i)^2
  have hB (a) : ∑ i, (t a i)^2 ≤ B := by
    have := single_le_sum (f := fun a ↦ ∑ i, (t a i)^2) (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ a)
    dsimp [B]; linarith
  let w (a : I) (i : Option v) := i.elim (Real.sqrt (B - ∑ l, (t a l)^2)) (t a)
  let Q : Pol (Option v) := (∑ i, X i ^ 2) - C B
  let H : Pol (Option v) := -((rename some f)^2 + Q^2)
  have read (u : Pt (Option v)) : eval u H = -((eval (u ∘ some) f)^2 + ((∑ i, (u i)^2)-B)^2) := by
    simp [H,Q,eval_rename]
  have hw (a) : eval (w a) H = 0 := by rw [read,Fintype.sum_option]; simp [w,Real.sq_sqrt (sub_nonneg.mpr (hB a))]; exact hz a
  have root (u : Pt (Option v)) (h : eval u H = 0) : eval (u ∘ some) f = 0 ∧ (∑ i, (u i)^2) = B := by
    rw [read,neg_eq_zero,add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),sq_eq_zero_iff,sq_eq_zero_iff,sub_eq_zero] at h
    exact h
  have boxmem (u : Pt (Option v)) (h : eval u H = 0) (i) : |u i| < B+1 := by
    have he := (single_le_sum (f := fun i ↦ (u i)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans_eq (root u h).2
    rw [abs_lt]; constructor <;> nlinarith only [he,sq_nonneg (u i-1),sq_nonneg (u i+1),sq_nonneg (u i)]
  let box : Set (Pt (Option v)) := Icc (fun _ ↦ -(B+1)) (fun _ ↦ B+1)
  let K a := box ∩ {u | dist (u (some j)) (val a) ≤ r a}
  let U a := {u : Pt (Option v) | (∀ i, |u i| < B+1) ∧ dist (u (some j)) (val a) < r a}
  have hk a : IsCompact (K a) := isCompact_Icc.inter_right (isClosed_le ((continuous_apply _).dist continuous_const) continuous_const)
  have hu a : IsOpen (U a) := by
    rw [show U a = (⋂ i, {u | |u i| < B+1}) ∩ {u | dist (u (some j)) (val a) < r a} by ext; simp [U]]
    exact (isOpen_iInter_of_finite (fun i ↦ isOpen_lt (continuous_apply i).abs continuous_const)).inter
      (isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const)
  have sub a : U a ⊆ K a := fun u h ↦ ⟨⟨fun i ↦ (abs_lt.mp (h.1 i)).1.le, fun i ↦ (abs_lt.mp (h.1 i)).2.le⟩,h.2.le⟩
  have mem a : w a ∈ U a := ⟨boxmem _ (hw a), by simpa [w,val] using (hr a).1⟩
  have bd a u (h : u ∈ K a \ U a) : eval u H < eval (w a) H := by
    rw [hw]; apply lt_of_le_of_ne (by rw [read]; exact neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    intro e; apply h.2; exact ⟨boxmem u e,lt_of_le_of_ne h.1.2 (hgap a _ (hout _ (root u e).1))⟩
  let m := 2*max f.totalDegree 2+1
  have dq : Q.totalDegree ≤ 2 := (totalDegree_sub_C_le ..).trans (totalDegree_finsetSum_le (fun i _ ↦ (totalDegree_X_pow i 2).le))
  have dh : H.totalDegree < m := by
    dsimp only [H]; rw [totalDegree_neg]; apply (totalDegree_add ..).trans_lt
    apply max_lt <;> apply (totalDegree_pow ..).trans_lt
    · have := totalDegree_rename_le some f; dsimp only [m]; omega
    · dsimp only [m]; omega
  let G : Pol (Option v) := ∑ i, X i ^ (m+1)
  choose ε hε fit using fun a ↦ small_perturbation (hk a) (hu a) (sub a) (sub a (mem a)) H.continuous_eval G.continuous_eval (bd a)
  obtain ⟨e,he,hle⟩ := common_small ε hε
  choose y hy hm using fun a ↦ fit a e he (hle a)
  have inj : Function.Injective y := by
    intro a b eq; by_contra hn
    have ha := (hy a).2; have hb := (hy b).2; rw [← eq] at hb
    have ht := dist_triangle_left (val a) (val b) (y a (some j))
    rw [dist_comm (val a),dist_comm (val b)] at ht
    linarith only [sep hn,ha,hb,(hr a).2,(hr b).2,ht]
  let F (i : Option v) : Pol (Option v) := C (-(e*(m+1:ℕ))⁻¹) * pderiv i H
  have hdiag := diagonal_count F (fun i ↦ ((totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add]; exact le_rfl)).trans_lt ((partial_degree i H).trans_lt dh)) y inj
  rw [← Fintype.card_option]; apply hdiag
  intro a i
  have hh := partial_zero_of_max _ _ i (show IsLocalMax (fun u ↦ eval u (H+C e*G)) (y a) by simpa using hm a)
  have hG : pderiv i G = C ((m+1:ℕ):ℝ)*X i^m := by
    simp only [G,map_sum]; rw [sum_eq_single i]
    · simp
    · intro l _ h; simp [h.symm]
    · simp
  simp only [map_add,pderiv_C_mul,hG,map_mul,eval_C,map_pow,eval_X] at hh
  simp only [F,map_mul,eval_C,neg_inv]
  field_simp [mul_ne_zero he.ne' (by positivity : ((m+1:ℕ):ℝ) ≠ 0)]; linarith only [hh]

end
end Audit104.RectangleIncidence
