import Submission.Erdos713.Affine
import Submission.Erdos713.BoolNetCommon

/-! # The doubled intercalate obstruction is absent in a characteristic two affine polarity graph. -/
namespace Erdos713.Polar
open SimpleGraph Fintype Finset
open Erdos713.BoolNet

lemma no_failure (K : Type*) [Field K] [CharP K 2] : ¬ HasFailure (graph K) := by
  rintro ⟨p,l,hi⟩
  have h : ∀ i j, Inc i j → Flag (p i) (l j) := fun i j h => (hi i j h).2
  apply (show (FLine.t1:FLine) ≠ .t2 by decide) <| l.injective ?_
  apply rect_D (L:=l .inf) (V:=p .v) (H:=p .h) (D:=p .d)
    (r:=l .r1) (R:=l .r2) (c:=l .c1) (C:=l .c2) (o:=l .t0)
    (w:=p .p11) (x:=p .p12) (y:=p .p21) (z:=p .p22)
  all_goals repeat' apply And.intro
  all_goals first | exact h _ _ (by decide) | exact p.injective.ne (by decide) | exact l.injective.ne (by decide)

/-- In the uniform blow-up of the affine polarity graph, all classes have size `t`. -/
def clones {V : Type*} (B : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) := B.comap Prod.fst

open scoped Classical in
lemma min_degree_clones (K : Type*) [Field K] [Fintype K] (t : ℕ) (x : P K × Fin t) :
    t * (Fintype.card K - 1) ≤ (clones (graph K) t).degree x := by
  classical
  have h : (clones (graph K) t).neighborFinset x = (graph K).neighborFinset x.1 ×ˢ Finset.univ := by
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_product, mem_univ, and_true]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_product, Finset.card_univ,
    Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
  exact Nat.mul_le_mul_right t (degree_lower x.1)

open scoped Classical in
lemma edge_lower_clones (K : Type*) [Field K] [Fintype K] (t : ℕ) :
    (Fintype.card K)^2 * t * (t * (Fintype.card K-1)) ≤ 2 * (clones (graph K) t).edgeFinset.card := by
  calc _ = ∑ _ : P K × Fin t, t * (Fintype.card K-1) := by simp [P, pow_two, mul_assoc]
       _ ≤ ∑ v, (clones (graph K) t).degree v := Finset.sum_le_sum fun i _ => min_degree_clones _ _ i
       _ = _ := SimpleGraph.sum_degrees_eq_twice_card_edges _

open scoped Classical in
lemma lower_pow_two {W : Type*} (H : SimpleGraph W) (t : ℕ)
    (hf : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], H.Free (clones (graph K) t))
    {j : ℕ} (hj : 0 < j) :
    let q := 2^j
    q^2 * t * (t * (q-1)) ≤ 2 * extremalNumber (q^2*t) H := by
  dsimp only
  let K := GaloisField 2 j
  let : Fintype K := Fintype.ofFinite _
  have hcard : Fintype.card K = 2^j := (Fintype.card_eq_nat_card).trans (GaloisField.card 2 j hj.ne')
  have hc' : Fintype.card (P K × Fin t) = (2^j) ^ 2 * t := by simp [P, hcard, ← pow_two]
  have h := card_edgeFinset_le_extremalNumber (hf K)
  rw [hc'] at h
  exact (hcard ▸ edge_lower_clones K t).trans (Nat.mul_le_mul_left 2 h)
end Erdos713.Polar
