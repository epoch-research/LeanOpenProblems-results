import Submission.Lower.RootedPower.Polynomial

/-! Exact edge averaging and removal of the bad coefficient choices. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit MvPolynomial
open scoped BigOperators

variable {a b d : ℕ} {K : Type*} [Field K]

def zeroMonomial (b d : ℕ) : Monomials b d := ⟨0,by simp⟩

theorem monomial_card_pos (b d : ℕ) : 0 < Fintype.card (Monomials b d) :=
  Fintype.card_pos_iff.mpr ⟨zeroMonomial b d⟩

def evaluationTuple (x : Input b → K) : (CoeffIndex a b d → K) →ₗ[K] (Fin a → K) where
  toFun t i := eval x (polynomial t i)
  map_add' t u := by
    funext i
    simp [eval_polynomial,add_mul,Finset.sum_add_distrib]
  map_smul' c t := by
    funext i
    simp [eval_polynomial,Finset.mul_sum,mul_assoc]

theorem evaluationTuple_surjective (x : Input b → K) :
    Function.Surjective (evaluationTuple (a := a) (d := d) x) := by
  intro y
  refine ⟨fun im => if im.2 = zeroMonomial b d then y im.1 else 0,?_⟩
  funext i
  change eval x (polynomial _ i) = _
  rw [eval_polynomial]
  rw [Finset.sum_eq_single (zeroMonomial b d)]
  · simp only [if_pos rfl]
    simp [zeroMonomial]
  · intro m _ hm
    simp only [if_neg hm,zero_mul]
  · intro hm
    exact (hm (Finset.mem_univ _)).elim

/-- Exact number of coefficient choices vanishing at a fixed potential edge. -/
theorem fixed_edge_coefficient_count [Fintype K] (x : Input b → K) :
    (Finset.univ.filter fun t : CoeffIndex a b d → K =>
      ∀ i, eval x (polynomial t i) = 0).card =
      Fintype.card K ^ (a*Fintype.card (Monomials b d)-a) := by
  let f := evaluationTuple (a := a) (d := d) x
  have hsur : Function.Surjective f := evaluationTuple_surjective x
  have h := fiber_card_mul_eq f.toAddMonoidHom hsur (0 : Fin a → K)
  have hcoe : (Finset.univ.filter fun t : CoeffIndex a b d → K => f.toAddMonoidHom t = 0) =
      (Finset.univ.filter fun t : CoeffIndex a b d → K =>
        ∀ i, eval x (polynomial t i) = 0) := by
    ext t
    simp [f,evaluationTuple,funext_iff]
  rw [hcoe] at h
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod] at h
  have hLa : a ≤ a*Fintype.card (Monomials b d) := by
    simpa using Nat.mul_le_mul_left a (monomial_card_pos b d)
  have hq : 0 < Fintype.card K ^ a := pow_pos Fintype.card_pos _
  apply Nat.eq_of_mul_eq_mul_right hq
  calc
    _ = Fintype.card K ^ (a*Fintype.card (Monomials b d)) := h
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel hLa]

/-- Double-counting pairs of coefficients and ordered potential edges. -/
theorem total_edge_count [Fintype K] :
    (∑ t : CoeffIndex a b d → K, (polynomialHost t).edgeSet.ncard) =
      Fintype.card K ^ (a*Fintype.card (Monomials b d)-a+2*b) := by
  simp only [polynomialHost_edgeCount,Fintype.card_subtype]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hsum (xy : (Fin b → K) × (Fin b → K)) :
      (∑ t : CoeffIndex a b d → K, if edgeCondition t xy.1 xy.2 then 1 else 0) =
        Fintype.card K ^ (a*Fintype.card (Monomials b d)-a) := by
    have hf := fixed_edge_coefficient_count (a := a) (d := d) (Sum.elim xy.1 xy.2)
    rw [Finset.card_filter] at hf
    convert hf using 1
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : edgeCondition t xy.1 xy.2
    · simp only [if_pos ht,if_pos (show ∀ i, eval (Sum.elim xy.1 xy.2) (polynomial t i) = 0 from ht)]
    · simp only [if_neg ht,if_neg (show ¬ ∀ i, eval (Sum.elim xy.1 xy.2) (polynomial t i) = 0 from ht)]
  simp only [hsum,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_fin,smul_eq_mul]
  rw [pow_add,pow_mul]
  ring

/-- A purely finite averaging lemma. Bad choices are discarded rather than deleting vertices. -/
theorem exists_dense_good {T : Type*} [Fintype T] [Nonempty T]
    (bad : Finset T) (e : T → ℕ) {q L a b A : ℕ}
    (hq : 0 < q) (hLa : a+1 ≤ L) (hab : a ≤ 2*b) (hlarge : 2*A ≤ q)
    (hcard : Fintype.card T = q^L)
    (htotal : ∑ t, e t = q^(L-a+2*b))
    (hbad : bad.card ≤ A*q^(L-a-1)) (hmax : ∀ t, e t ≤ q^(2*b)) :
    ∃ t, t ∉ bad ∧ q^(2*b-a) ≤ 2*e t := by
  let goodValue (t : T) := if t ∈ bad then 0 else e t
  obtain ⟨t,ht,hbest⟩ := Finset.exists_max_image Finset.univ goodValue Finset.univ_nonempty
  have hsum : ∑ u : T, goodValue u ≤ q^L * goodValue t := by
    calc
      _ ≤ ∑ _u : T, goodValue t := Finset.sum_le_sum fun u hu => hbest u hu
      _ = _ := by simp [hcard]
  have hsplit : (∑ t : T, e t) = (∑ t : T, goodValue t) + ∑ t ∈ bad, e t := by
    simp only [goodValue,Finset.sum_ite,Finset.sum_const_zero,zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun t => t ∈ bad) e]
    simp
    omega
  have hb : ∑ t ∈ bad, e t ≤ A*q^(L-a-1)*q^(2*b) := by
    calc
      _ ≤ ∑ _t ∈ bad, q^(2*b) := Finset.sum_le_sum fun t _ => hmax t
      _ = bad.card*q^(2*b) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hbad
  have hexp : L-a-1+2*b+1 = L-a+2*b := by omega
  have hbadHalf : 2*(∑ t ∈ bad, e t) ≤ q^(L-a+2*b) := by
    calc
      _ ≤ 2*(A*q^(L-a-1)*q^(2*b)) := Nat.mul_le_mul_left _ hb
      _ = (2*A)*q^(L-a-1+2*b) := by rw [pow_add]; ring
      _ ≤ q*q^(L-a-1+2*b) := Nat.mul_le_mul_right _ hlarge
      _ = _ := by rw [← pow_succ',hexp]
  have hgood : q^(L-a+2*b) ≤ 2*(q^L*goodValue t) := by
    rw [htotal] at hsplit
    omega
  have hexp' : L-a+2*b = L+(2*b-a) := by omega
  rw [hexp',pow_add] at hgood
  have hdense : q^(2*b-a) ≤ 2*goodValue t := by
    apply Nat.le_of_mul_le_mul_left (c := q^L) _ (pow_pos hq _)
    simpa only [Nat.mul_left_comm] using hgood
  have hnot : t ∉ bad := by
    intro ht
    simp only [goodValue,if_pos ht,mul_zero] at hdense
    exact (Nat.not_le_of_lt (pow_pos hq _)) hdense
  exact ⟨t,hnot,by simpa only [goodValue,if_neg hnot] using hdense⟩

end Erdos571Proof.RootedPowerLower
