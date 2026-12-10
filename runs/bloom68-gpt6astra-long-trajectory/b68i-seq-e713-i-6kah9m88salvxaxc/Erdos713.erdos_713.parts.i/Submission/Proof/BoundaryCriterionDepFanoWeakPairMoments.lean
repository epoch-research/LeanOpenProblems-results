import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionBasic

/-!
# Ordered weak-pair moments of an ordinary graph

All pair types below consist of ordered *distinct* ordinary vertices.  Isolated
vertices remain in the type.  In particular the host order is never doubled.
-/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

abbrev Pair (V : Type*) := {p : V × V // p.1 ≠ p.2}

def codegree (x y : V) : ℕ := Fintype.card {z // G.Adj x z ∧ G.Adj y z}

def U : ℕ := ∑ p : Pair V, if codegree G p.val.1 p.val.2 = 0 then 1 else 0

def M : ℕ := ∑ p : Pair V, if 2 ≤ codegree G p.val.1 p.val.2 then 1 else 0

def Z : ℕ := ∑ p : Pair V, if 2 ≤ codegree G p.val.1 p.val.2 then codegree G p.val.1 p.val.2 else 0

def Xi : ℕ := ∑ p : Pair V, (codegree G p.val.1 p.val.2 - 1)

def S : ℕ := ∑ v : V, G.degree v * (G.degree v - 1)

lemma codegree_symm (x y : V) : codegree G x y = codegree G y x := by
  unfold codegree
  exact Fintype.card_congr
    ⟨fun z => ⟨z.val,z.property.2,z.property.1⟩,
     fun z => ⟨z.val,z.property.2,z.property.1⟩,fun _ => rfl,fun _ => rfl⟩

lemma codegree_eq_one_iff (x y : V) : codegree G x y = 1 ↔ FanoExtraction.CodegreeOne G x y :=
  (FanoExtraction.codegreeOne_iff_card G x y).symm

lemma uniqueCommon_iff (x y : V) : FanoExtraction.UniqueCommon G x y ↔ codegree G x y ≤ 1 := by
  rw [codegree, Fintype.card_le_one_iff]
  constructor
  · intro h p q
    exact Subtype.ext (h p.property.1 p.property.2 q.property.1 q.property.2)
  · intro h p q hp hq hp' hq'
    exact congrArg Subtype.val (h ⟨p,hp,hq⟩ ⟨q,hp',hq'⟩)

lemma codegree_pos_iff (x y : V) : 0 < codegree G x y ↔ ∃ z, G.Adj x z ∧ G.Adj y z := by
  simp only [codegree, Fintype.card_pos_iff, nonempty_subtype]

lemma codegree_zero_iff (x y : V) : codegree G x y = 0 ↔ ¬ ∃ z, G.Adj x z ∧ G.Adj y z := by
  rw [← codegree_pos_iff]; omega

lemma codegree_mono {J : SimpleGraph V} (h : J ≤ G) (x y : V) :
    codegree J x y ≤ codegree G x y := by
  exact Fintype.card_le_of_injective
    (fun z : {z // J.Adj x z ∧ J.Adj y z} =>
      (⟨z.val,h z.property.1,h z.property.2⟩ : {z // G.Adj x z ∧ G.Adj y z}))
    (fun _ _ he => Subtype.ext (congrArg (fun z : {z // G.Adj x z ∧ G.Adj y z} => z.val) he))

lemma Xi_mono {J : SimpleGraph V} (h : J ≤ G) : Xi J ≤ Xi G := by
  apply Finset.sum_le_sum
  intro p _
  exact Nat.sub_le_sub_right (codegree_mono G h p.val.1 p.val.2) 1

lemma U_antitone {J : SimpleGraph V} (h : J ≤ G) : U G ≤ U J := by
  apply Finset.sum_le_sum
  intro p _
  have hc := codegree_mono G h p.val.1 p.val.2
  split_ifs <;> omega

lemma pair_card : Fintype.card (Pair V) = Fintype.card V * (Fintype.card V - 1) := by
  let e : Pair V ≃ {p : V × V // p ∈ (Finset.univ : Finset V).offDiag} :=
    { toFun := fun p => ⟨p.val,by simpa only [Finset.mem_offDiag, Finset.mem_univ,
          true_and] using p.property⟩
      invFun := fun p => ⟨p.val,(Finset.mem_offDiag.mp p.property).2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card, Finset.card_univ,
    Nat.mul_sub_left_distrib, mul_one]

/-- Count ordered length-two walks with different endpoints by either endpoint
pair or center. The two shores of a double cover play no role in this identity. -/
theorem sum_codegree_eq_S : (∑ p : Pair V, codegree G p.val.1 p.val.2) = S G := by
  let A := Σ p : Pair V, {z // G.Adj p.val.1 z ∧ G.Adj p.val.2 z}
  let B := Σ z : V, {p : V × V // p ∈ (G.neighborFinset z).offDiag}
  let e : A ≃ B :=
    { toFun := fun a => ⟨a.2.val,a.1.val,by
        simp only [Finset.mem_offDiag, SimpleGraph.mem_neighborFinset]
        exact ⟨a.2.property.1.symm,a.2.property.2.symm,a.1.property⟩⟩
      invFun := fun b => ⟨⟨b.2.val,(Finset.mem_offDiag.mp b.2.property).2.2⟩,
        b.1,by
          have hb := Finset.mem_offDiag.mp b.2.property
          exact ⟨(G.mem_neighborFinset _ _ |>.mp hb.1).symm,
            (G.mem_neighborFinset _ _ |>.mp hb.2.1).symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  simp only [A,B,Fintype.card_sigma,Fintype.card_coe,Finset.offDiag_card,
    SimpleGraph.card_neighborFinset_eq_degree] at he
  simpa only [codegree,S,Nat.mul_sub_left_distrib,mul_one] using he

/-- Exact saturation identity, in a subtraction-free natural-number form. -/
theorem moment_identity : S G + U G =
    Fintype.card V * (Fintype.card V - 1) + Xi G := by
  rw [← sum_codegree_eq_S, U, Xi, ← Finset.sum_add_distrib, ← pair_card]
  have he (p : Pair V) : codegree G p.val.1 p.val.2 +
      (if codegree G p.val.1 p.val.2 = 0 then 1 else 0) =
      1 + (codegree G p.val.1 p.val.2 - 1) := by split_ifs <;> omega
  simp_rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

theorem M_le_Xi : M G ≤ Xi G := by
  apply Finset.sum_le_sum
  intro p _
  split_ifs <;> omega

theorem Z_le_two_Xi : Z G ≤ 2 * Xi G := by
  rw [Xi, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  split_ifs <;> omega

lemma U_eq_card : U G = Fintype.card {p : Pair V // codegree G p.val.1 p.val.2 = 0} := by
  simp [U,Fintype.card_subtype]

lemma M_eq_card : M G = Fintype.card {p : Pair V // 2 ≤ codegree G p.val.1 p.val.2} := by
  simp [M,Fintype.card_subtype]

lemma Z_eq_card : Z G = Fintype.card
    (Σ p : {p : Pair V // 2 ≤ codegree G p.val.1 p.val.2},
      {z // G.Adj p.val.val.1 z ∧ G.Adj p.val.val.2 z}) := by
  rw [Fintype.card_sigma]
  change (∑ p : Pair V, if 2 ≤ codegree G p.val.1 p.val.2 then codegree G p.val.1 p.val.2 else 0) =
    ∑ p : {p : Pair V // 2 ≤ codegree G p.val.1 p.val.2}, codegree G p.val.val.1 p.val.val.2
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

lemma cast_mul_pred (d : ℕ) : ((d * (d-1) : ℕ) : ℝ) = (d : ℝ)^2 - d := by
  cases d with
  | zero => norm_num
  | succ d => simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_succ]; ring

lemma sum_degrees_real : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- The exact real second moment; all pair counts remain the actual natural counts. -/
theorem second_moment_identity : (∑ v : V, (G.degree v : ℝ)^2) =
    (Fintype.card V : ℝ)^2 - Fintype.card V - U G + Xi G + 2 * G.edgeFinset.card := by
  have hm : (S G : ℝ) + U G =
      (Fintype.card V : ℝ)^2 - Fintype.card V + Xi G := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (moment_identity G)
    push_cast at h
    rw [← Nat.cast_mul, cast_mul_pred] at h
    exact h
  have hs : (S G : ℝ) = (∑ v : V, (G.degree v : ℝ)^2) - 2 * G.edgeFinset.card := by
    simp only [S, Nat.cast_sum, cast_mul_pred, Finset.sum_sub_distrib, sum_degrees_real]
  linarith

lemma cauchy_degree : (2 * (G.edgeFinset.card : ℝ))^2 ≤
    (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
    (fun _ => (1 : ℝ)) (fun v => (G.degree v : ℝ))
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    sum_degrees_real] using h

/-- Degree variance at any real scale, before making asymptotic assumptions. -/
def variance (q : ℝ) : ℝ := ∑ v : V, ((G.degree v : ℝ) - q)^2

lemma variance_nonneg (q : ℝ) : 0 ≤ variance G q := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem variance_identity (q : ℝ) : variance G q =
    (Fintype.card V : ℝ)^2 - Fintype.card V - U G + Xi G +
      (2 - 4*q) * G.edgeFinset.card + Fintype.card V * q^2 := by
  have h (v : V) : ((G.degree v : ℝ) - q)^2 =
      (G.degree v : ℝ)^2 - 2*q*(G.degree v : ℝ) + q^2 := by ring
  simp only [variance,h,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,sum_degrees_real,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [second_moment_identity]
  ring

end BoundaryCriterionDepFanoWeakPair
