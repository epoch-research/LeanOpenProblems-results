import Submission.E713.TableTail
import Submission.E713.MildIncidence

/-! # Sharp first mass leaves few pairs of codegree different from three -/
namespace E713.Table
open Filter Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Diagonals have `cn = 0`, so this seed also accounts for diagonal holes. -/
def defects := univ.filter fun p ↦ num G p ≠ 3

lemma degree_cs : (2*G.edgeFinset.card)^2 ≤ Fintype.card V * (2*G.edgeFinset.card + ∑ p, num G p) := by
  have e : MildProof.edges G.Adj = 2*G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]; unfold MildProof.edges MildProof.deg MildProof.nbr
    apply sum_congr rfl; intro x _; rw [← G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  have mass : (∑ p ∈ (univ : Finset V).offDiag, MildProof.code G.Adj p) = ∑ p, num G p := by
    calc _ = ∑ p ∈ (univ : Finset V).offDiag, num G p := by
           apply sum_congr rfl; intro p hp; have hn := (mem_offDiag.mp hp).2.2
           rw [← pool_card G hn]; apply congrArg card; ext w; simp [MildProof.both,mates]
         _ = _ := by
           apply sum_subset (subset_univ _); intro p _ hn
           have eq : p.1 = p.2 := by simpa using hn
           simp [num,cn,eq]
  simpa only [e,mass] using MildProof.first_mass_cs G.Adj

lemma defect_inequality : (2*G.edgeFinset.card)^2 + Fintype.card V*(defects G).card ≤
    Fintype.card V * (2*G.edgeFinset.card + 3*(Fintype.card V)^2 + 2*tail G 4) := by
  have pt (p : V × V) : num G p + (if num G p ≠ 3 then 1 else 0) ≤ 3 + 2*(if (4:ℝ) ≤ num G p then num G p else 0) := by
    by_cases h : 4 ≤ num G p
    · rw [if_pos (by exact_mod_cast h : (4:ℝ) ≤ num G p)]; split_ifs <;> omega
    · rw [if_neg (by exact_mod_cast h : ¬ (4:ℝ) ≤ num G p)]; split_ifs <;> omega
  have h : (∑ p, num G p) + (defects G).card ≤ 3*(Fintype.card V)^2 + 2*tail G 4 := by
    simpa only [defects,card_filter,tail_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id,← mul_sum,sq,mul_comm 3] using sum_le_sum (s := univ) fun p _ ↦ pt p
  calc _ ≤ Fintype.card V * (2*G.edgeFinset.card + ∑ p, num G p) + Fintype.card V*(defects G).card := Nat.add_le_add_right (degree_cs G) _
       _ = Fintype.card V * (2*G.edgeFinset.card + ((∑ p, num G p) + (defects G).card)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

lemma small_edges {F : Hosts} (hd : FineDeg F) : Small 2 fun n ↦ 2*(F n).edgeFinset.card := by
  apply PowerSave.small; refine ⟨1/4,by norm_num,?_⟩
  filter_upwards [hd (1/4) (by norm_num),eventually_gt_atTop 0] with n hh hn
  rw [← (F n).sum_degrees_eq_twice_card_edges,Nat.cast_sum]
  calc _ ≤ ∑ _ : Fin n, (n:ℝ)^((1:ℝ)/2+1/4) := sum_le_sum fun x _ ↦ hh x
       _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; conv_lhs => lhs; rw [← Real.rpow_one (n:ℝ)]
                   rw [← Real.rpow_add (by positivity)]; norm_num

lemma defects_small {F : Hosts} (hd : FineDeg F) (hsharp : Sharp F) (ht : Small 2 fun n ↦ tail (F n) 4) :
    Small 2 fun n ↦ (defects (F n)).card := by
  have herr := small_add (small_edges hd) (small_mul 2 ht)
  intro ε hε; filter_upwards [hsharp (ε/2) (by positivity),herr (ε/2) (by positivity),eventually_gt_atTop 0] with n h1 h2 hn
  have h3 := defect_inequality (F n); rw [Fintype.card_fin] at h3
  have h : (2*((F n).edgeFinset.card : ℝ))^2 + n*((defects (F n)).card : ℝ) ≤
      n * (2*((F n).edgeFinset.card : ℝ) + 3*(n:ℝ)^2 + 2*tail (F n) 4) := by exact_mod_cast h3
  push_cast at h2
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ (by positivity)
  nlinarith only [h1,h,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]

end
end E713.Table
