import Submission.Proof.PacketBlockDiagonal
import Submission.Proof.PacketBlockDeriv

/-! # A sign bound with the total cutting degree, in any fixed real dimension
One local extremum per strict word suffices. A single small diagonal
perturbation, shared by all the chambers, makes the critical equations a
system counted by `diagonal_count`. No regular-value hypothesis.
-/
namespace PacketBlock
noncomputable section
open MvPolynomial Finset Set
open scoped Classical
variable {v J I : Type*} [Fintype v] [Fintype J] [Fintype I]

def cost (q : J → Pol v) : ℕ := ∑ j, (q j).totalDegree

def word (q : J → Pol v) (z : Pt v) : J → Bool := fun j => decide (0 < eval z (q j))

/-- Finite witness formulation, so neither connected components nor a choice of
one global cell decomposition are hidden in the hypotheses. -/
theorem strict_count (q : J → Pol v) (z : I → Pt v) (hn : ∀ a j, eval (z a) (q j) ≠ 0)
    (hs : Function.Injective (fun a => word q (z a))) :
    Fintype.card I ≤ (2*(cost q + 2*Fintype.card v)+1)^Fintype.card v := by
  let R : ℝ := 1 + ∑ a, ∑ i, |z a i|
  have hR (a : I) (i : v) : |z a i| < R := by
    have h1 : |z a i| ≤ ∑ j, |z a j| := single_le_sum (f := fun j => |z a j|) (fun j _ => abs_nonneg _) (mem_univ i)
    have h2 : (∑ j, |z a j|) ≤ ∑ b, ∑ j, |z b j| := single_le_sum (f := fun b => ∑ j, |z b j|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ a)
    dsimp [R]; linarith
  let g (a : I) (j : J) (x : Pt v) := eval (z a) (q j) * eval x (q j)
  have cg (a : I) (j : J) : Continuous (g a j) := continuous_const.mul (q j).continuous_eval
  let U (a : I) := {x : Pt v | (∀ i, |x i| < R) ∧ ∀ j, 0 < g a j x}
  let K (a : I) := {x : Pt v | (∀ i, |x i| ≤ R) ∧ ∀ j, 0 ≤ g a j x}
  have hu (a : I) : IsOpen (U a) := by
    have hU : U a = (⋂ i, {x : Pt v | |x i| < R}) ∩ ⋂ j, {x | 0 < g a j x} := by ext; simp [U]
    rw [hU]; exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (cg a j))
  have hk (a : I) : IsCompact (K a) := by
    have hh : K a = Set.Icc (fun _ => -R) (fun _ => R) ∩ ⋂ j, {x | 0 ≤ g a j x} := by
      ext x; simp only [K,Set.mem_ofPred_eq,mem_inter_iff,Set.mem_Icc,mem_iInter,abs_le,forall_and]; rfl
    rw [hh]; exact isCompact_Icc.inter_right (isClosed_iInter fun j => isClosed_le continuous_const (cg a j))
  have hsub (a : I) : U a ⊆ K a := fun _ h => ⟨fun i => (h.1 i).le,fun j => (h.2 j).le⟩
  have hz (a : I) : z a ∈ U a := ⟨hR a, fun j => mul_self_pos.mpr (hn a j)⟩
  let b (i : v) : Pol v := C (R^2) - X i ^ 2
  let H : Pol v := ((∏ j, q j)*(∏ i, b i))^2
  have hpos (a : I) : 0 < eval (z a) H := by
    dsimp only [H]; rw [map_pow,sq_pos_iff,map_mul,map_prod,map_prod]
    refine mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => hn a j) (prod_ne_zero_iff.mpr fun i _ => ?_)
    have h1 := abs_lt.mp (hR a i); simp only [b,map_sub,eval_C,map_pow,eval_X]; nlinarith only [mul_pos (sub_pos.mpr h1.2) (by linarith only [h1.1] : 0 < R+z a i)]
  have hzero (a : I) (x : Pt v) (hx : x ∈ K a \ U a) : eval x H = 0 := by
    rcases hx with ⟨hc,ho⟩
    change ¬ ((∀ i, |x i| < R) ∧ ∀ j, 0 < g a j x) at ho
    dsimp only [H]; rw [map_pow,map_mul,map_prod,map_prod]; apply sq_eq_zero_iff.mpr
    by_cases hi : ∀ i, |x i| < R
    · obtain ⟨j,hj⟩ := not_forall.mp (fun hh => ho ⟨hi,hh⟩)
      have he := le_antisymm (le_of_not_gt hj) (hc.2 j)
      exact mul_eq_zero_of_left (prod_eq_zero (mem_univ j) ((mul_eq_zero.mp he).resolve_left (hn a j))) _
    · obtain ⟨i,hi⟩ := not_forall.mp hi
      have he := le_antisymm (hc.1 i) (le_of_not_gt hi)
      apply mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
      simp [b,← he]
  let m := 2*(cost q + 2*Fintype.card v)+1
  have hdeg : H.totalDegree < m := by
    have hb (i : v) : (b i).totalDegree ≤ 2 := (totalDegree_sub ..).trans (by simp only [totalDegree_C,totalDegree_X_pow]; decide)
    have hsum := (totalDegree_finsetProd univ b).trans (sum_le_sum (fun i _ => hb i))
    simp only [sum_const,card_univ,smul_eq_mul] at hsum
    change (∏ i, b i).totalDegree ≤ Fintype.card v * 2 at hsum
    have ht := totalDegree_mul (∏ j, q j) (∏ i, b i)
    have hd : (∏ j, q j).totalDegree ≤ cost q := totalDegree_finsetProd ..
    have hpow := totalDegree_pow ((∏ j, q j)*(∏ i, b i)) 2
    dsimp only [m,H]; omega
  let G : Pol v := ∑ i, X i ^ (m+1)
  have per (a : I) := small_perturbation (hk a) (hu a) (hsub a) (hsub a (hz a)) H.continuous_eval
    G.continuous_eval (fun y hy => (hzero a y hy) ▸ hpos a)
  choose δ hd hδ using per
  obtain ⟨ε,he,hε⟩ := common_small δ hd
  choose y hy hm using fun a => hδ a ε he (hε a)
  have same (a : I) : word q (y a) = word q (z a) := by
    funext j; have hp := (hy a).2 j; dsimp only [g] at hp
    rcases mul_pos_iff.mp hp with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · simp [word,h1,h2]
    · simp [word,not_lt.mpr h1.le,not_lt.mpr h2.le]
  have inj : Function.Injective y := fun a b e => hs ((same a).symm.trans ((congrArg (word q) e).trans (same b)))
  let Q (i : v) : Pol v := C (-(ε*(m+1:ℕ))⁻¹) * pderiv i H
  apply diagonal_count Q (fun i => ((totalDegree_mul ..).trans (by simp only [totalDegree_C,zero_add]; exact le_rfl)).trans_lt ((partial_degree i H).trans_lt hdeg)) y inj
  intro a i
  have hx : IsLocalMax (fun x => eval x (H+C ε*G)) (y a) := by simpa using hm a
  have hh := partial_zero_of_max _ _ i hx
  have hG : pderiv i G = C ((m+1 : ℕ):ℝ) * X i ^ m := by
    simp only [G,map_sum]; rw [sum_eq_single i]
    · simp
    · intro j _ h; simp [h.symm]
    · simp
  simp only [map_add,pderiv_C_mul,hG,map_mul,eval_C,map_pow,eval_X] at hh
  simp only [Q,map_mul,eval_C,neg_inv]
  have hne : (ε * ((m+1:ℕ):ℝ)) ≠ 0 := mul_ne_zero he.ne' (by positivity)
  field_simp [hne]; linarith only [hh]

end
end PacketBlock
