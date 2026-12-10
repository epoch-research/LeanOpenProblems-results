import Submission.Proof.ComponentExcess
import Submission.Proof.ModelConversion

/-! Independent R139 packet count. A stronger and simpler proof than assigning
packets to components: 3*base-codegree ≤ physical codegree ≤ 3*k + piece defect.
Consequently even selected-packet B-cliques are not needed for THIS estimate.
The actual R126 repair does supply them, and it does supply a full model. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
open Finset ActualContext TripleCore.GraphRepair
open scoped BigOperators Classical
namespace ModelAudit
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

def pieceDefect (J B : SimpleGraph V) (u v : V) : ℕ :=
  ∑ p ∈ pairParts J B u v, ((piece p).card - 3)

theorem P3_Fubini (J B : SimpleGraph V) :
    P3 J B = ∑ u : V, ∑ v : V, pieceDefect J B u v :=
  TripleCore.GraphRepair.P3_eq_sum_root_pieces

theorem codeg_le_three_k (J B : SimpleGraph V) (h : LocallyClustered J B) (u v : V) :
    codeg J u v ≤ 3*k J B u v + pieceDefect J B u v := by
  rw [codeg_eq_sum_pieces J B h]
  calc
    _ ≤ ∑ p ∈ pairParts J B u v, (3 + ((piece p).card-3)) :=
      sum_le_sum fun p _ => by omega
    _ = _ := by simp [pieceDefect,k,sum_add_distrib,Nat.mul_comm]

theorem codeg_zero_of_k_zero (J B : SimpleGraph V) (h : LocallyClustered J B)
    (u v : V) (hk : k J B u v = 0) : codeg J u v = 0 := by
  have he : pairParts J B u v = ∅ := card_eq_zero.mp hk
  rw [codeg_eq_sum_pieces J B h,he,sum_empty]

theorem three_tsub_one_le (J B : SimpleGraph V) (h : LocallyClustered J B)
    (u v : V) (t : ℕ) (ht : 3*t ≤ codeg J u v) :
    3*(t-1) ≤ 3*(k J B u v-1) + pieceDefect J B u v := by
  by_cases hk : k J B u v = 0
  · have hz := codeg_zero_of_k_zero J B h u v hk
    have ht0 : t = 0 := by omega
    simp [ht0]
  · have hh := codeg_le_three_k J B h u v
    omega

/-- All common base neighbors contribute THREE globally distinct physical
neighbors. This would be false for a merely selected-corner graph homomorphism. -/
theorem full_copy_codeg (Z : SimpleGraph W) (J : SimpleGraph V)
    (f : (Finite713.blowup Z 3).Copy J) (A B : W) (i j : Fin 3) :
    3*codeg Z A B ≤ codeg J (f (A,i)) (f (B,j)) := by
  let g : ({z // z ∈ commonNeighbors Z A B} × Fin 3) →
      {z // z ∈ commonNeighbors J (f (A,i)) (f (B,j))} := fun z =>
    ⟨f (z.1.val,z.2),(mem_commonNeighbors J _ _ _).mpr
      ⟨f.toHom.map_adj ((mem_commonNeighbors Z A B _).mp z.1.property).1,
       f.toHom.map_adj ((mem_commonNeighbors Z A B _).mp z.1.property).2⟩⟩
  have hi : Function.Injective g := by
    intro a b he
    have hp : (a.1.val,a.2) = (b.1.val,b.2) :=
      f.injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun p : W × Fin 3 => p.2) hp)
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,codeg,Nat.mul_comm]
    using Fintype.card_le_of_injective g hi

theorem sum2_three_fibers (g : W → W → ℕ) :
    (∑ u : W × Fin 3, ∑ v : W × Fin 3, g u.1 v.1) =
      9 * ∑ u : W, ∑ v : W, g u v := by
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← mul_sum]
  ring

theorem sum2_injection (e : W ↪ V) (g : V → V → ℕ) :
    (∑ u : W, ∑ v : W, g (e u) (e v)) ≤ ∑ u : V, ∑ v : V, g u v := by
  have h := TripleCore.GraphRepair.sum_embedding_le (e.prodMap e)
    (fun p : V × V => g p.1 p.2)
  simpa only [Fintype.sum_prod_type,Function.Embedding.coe_prodMap,Prod.map_apply] using h

/-- Division-free actual Xi estimate. No rank bound, density, source-freeness,
spanningness or packet-clique premise is required. The blowup copy is FULL. -/
theorem full_three_copy_Xi_bound (J B : SimpleGraph V) (h : LocallyClustered J B)
    (Z : SimpleGraph W) (f : (Finite713.blowup Z 3).Copy J) :
    27*TripleCore.GraphRepair.Xi Z ≤ 3*X J B + P3 J B := by
  let credit : V → V → ℕ := fun u v =>
    3*(if u ≠ v then k J B u v-1 else 0) + pieceDefect J B u v
  have hp (u v : W × Fin 3) :
      3*(if u.1 ≠ v.1 then codeg Z u.1 v.1-1 else 0) ≤ credit (f u) (f v) := by
    by_cases huv : u.1 ≠ v.1
    · have hne : f u ≠ f v := fun he => huv (congrArg Prod.fst (f.injective he))
      simpa only [credit,if_pos huv,if_pos hne] using
        three_tsub_one_le J B h (f u) (f v) (codeg Z u.1 v.1)
          (full_copy_codeg Z J f u.1 v.1 u.2 v.2)
    · simp only [huv,if_false,mul_zero]
      exact Nat.zero_le _
  calc
    27*TripleCore.GraphRepair.Xi Z =
        9*(∑ A : W, ∑ B : W, 3*(if A ≠ B then codeg Z A B-1 else 0)) := by
      simp only [TripleCore.GraphRepair.Xi,← mul_sum]
      ring
    _ = ∑ u : W × Fin 3, ∑ v : W × Fin 3,
        3*(if u.1 ≠ v.1 then codeg Z u.1 v.1-1 else 0) :=
      (sum2_three_fibers (fun A B => 3*(if A ≠ B then codeg Z A B-1 else 0))).symm
    _ ≤ ∑ u : W × Fin 3, ∑ v : W × Fin 3, credit (f u) (f v) :=
      sum_le_sum fun u _ => sum_le_sum fun v _ => hp u v
    _ ≤ ∑ u : V, ∑ v : V, credit u v := sum2_injection ⟨f,f.injective⟩ credit
    _ = _ := by simp only [credit,sum_add_distrib,← mul_sum,← P3_Fubini,X]

/-- The EXACT original R22/R99 Xi, not a renamed or rescaled statistic. -/
theorem spanning_model_Xi_bound (J B : SimpleGraph V) (h : LocallyClustered J B)
    (Z : SimpleGraph W) (M : Finite713.SpanningThreeModel J Z) :
    27*BoundaryCriterionDepFanoWeakPair.Xi Z ≤ 3*X J B + P3 J B := by
  have hc := full_three_copy_Xi_bound J B h Z
    ((SimpleGraph.Copy.ofLE M.graph J M.le_host).comp M.iso.toCopy)
  simpa only [TripleCore.GraphRepair.Xi_eq_original] using hc

theorem spanning_model_Xi_bound_real (J B : SimpleGraph V) (h : LocallyClustered J B)
    (Z : SimpleGraph W) (M : Finite713.SpanningThreeModel J Z) :
    9*(BoundaryCriterionDepFanoWeakPair.Xi Z : ℝ) ≤ (X J B : ℝ)+(P3 J B : ℝ)/3 := by
  have hh : (27:ℝ)*BoundaryCriterionDepFanoWeakPair.Xi Z ≤ 3*(X J B : ℝ)+(P3 J B : ℝ) := by
    exact_mod_cast spanning_model_Xi_bound J B h Z M
  linarith

end
end ModelAudit
