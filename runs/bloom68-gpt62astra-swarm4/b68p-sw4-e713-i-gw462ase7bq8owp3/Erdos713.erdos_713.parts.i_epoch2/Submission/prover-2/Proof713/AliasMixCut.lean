import Submission.Proof713.AliasMixCounts

/-! Uniform-in-`S` mixing by the centered neighborhood second moment. -/
open Finset SimpleGraph Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq
variable {V : Type*} [Fintype V]

def diff (G : SimpleGraph V) (S : Finset V) (M : V) : ℤ :=
  (nv V : ℤ)*((nbr G M ∩ S).card : ℤ) - (S.card : ℤ)*((nbr G M).card : ℤ)

lemma variance (G : SimpleGraph V) (S : Finset V) :
    ∑ M, (diff G S M)^2 ≤ 2*(nv V : ℤ)^2*(defect G : ℤ) := by
  let n : ℤ := nv V
  let u : V → ℤ := fun x => (if x ∈ S then n else 0) - (S.card : ℤ)
  have hu (x : V) : |u x| ≤ n := by
    have hh : (S.card : ℤ) ≤ n := by dsimp [n,nv]; exact_mod_cast card_le_univ S
    have h0 : 0 ≤ (S.card : ℤ) := by positivity
    by_cases hx : x ∈ S <;> simp [u,hx,abs_le] <;> omega
  have sum_u (A : Finset V) : ∑ x ∈ A, u x = n*((A ∩ S).card : ℤ) - (S.card : ℤ)*(A.card : ℤ) := by
    simp [u,sum_sub_distrib,mul_comm]
  have zero : ∑ x, u x = 0 := by rw [sum_u]; simp [n,nv,mul_comm]
  have eq := two_step_sum G (fun x y => u x*u y)
  simp only [←mul_sum, ←sum_mul, sum_u, ←sq, nsmul_eq_mul] at eq
  change (∑ M, (diff G S M)^2) = _ at eq
  have z : (∑ x, ∑ y, 2*(u x*u y)) = 0 := by simp [←mul_sum,zero]
  rw [eq, ←sub_zero (∑ x, ∑ y, (cd G x y : ℤ)*(u x*u y)), ←z, ←sum_sub_distrib]
  simp_rw [←sum_sub_distrib, ←sub_mul]
  have pt (x y : V) : ((cd G x y : ℤ)-2)*(u x*u y) ≤
      if bad G x y then 2*n^2*(1+(cd G x y : ℤ)) else 0 := by
    by_cases h : bad G x y
    · rw [if_pos h]; have zc : 0 ≤ (cd G x y : ℤ) := by positivity
      have hc : |(cd G x y : ℤ)-2| ≤ 2*(1+cd G x y) := by rw [abs_le]; omega
      have hh := mul_le_mul hc (mul_le_mul (hu x) (hu y) (abs_nonneg _) (by dsimp [n]; positivity))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      rw [←abs_mul, ←abs_mul] at hh
      nlinarith only [(le_abs_self _).trans hh]
    · have hc : cd G x y = 2 := by_contra fun hc => h (Or.inr hc)
      simp [h,hc]
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => pt x y
  apply h.trans_eq
  have hb : (defect G : ℤ) = ∑ x, ∑ y, if bad G x y then 1+(cd G x y : ℤ) else 0 := by
    simp only [defect, Nat.cast_sum, Nat.cast_add, Nat.cast_one, badPairs, sum_filter, Fintype.sum_prod_type, apply_ite Nat.cast, Nat.cast_zero]
  rw [hb]; simp [mul_sum, mul_ite, n]

lemma typical_degree (G : SimpleGraph V) {D : ℕ} (hd : ∀ v, (nbr G v).card ≤ D) {M : V}
    (hm : typical G M) : nv V ≤ (nbr G M).card * D := by
  have p (x : V) : 2 ≤ (if bad G M x then 2 else 0) + cd G M x := by
    by_cases h : bad G M x
    · simp [h]
    · have hc : cd G M x = 2 := by_contra fun hc => h (Or.inr hc)
      simp [h,hc]
  have s := sum_le_sum (s := univ) fun x _ => p x
  simp only [sum_add_distrib,←sum_filter,sum_const,card_univ,smul_eq_mul] at s
  change nv V * 2 ≤ (rowBad G M).card * 2 + _ at s
  have eq : (∑ y, cd G M y) = ∑ l ∈ nbr G M, (nbr G l).card := by
    have e : (∑ y, ∑ l ∈ common G M y, 1) = ∑ l ∈ nbr G M, ∑ _y ∈ nbr G l, 1 := by
      apply sum_comm'; intro y l; simp [G.adj_comm l y,and_comm]
    simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,cd] using e
  have bound := sum_le_sum (s := nbr G M) fun v _ => hd v
  simp only [sum_const, smul_eq_mul] at bound
  unfold typical at hm; omega

def scarce (G : SimpleGraph V) (S : Finset V) (t : ℕ) : Finset V :=
  univ.filter fun M => (nbr G M ∩ S).card < t

/-- All but `O(defect/t²)` lines have at least `t` hits in *any* given set of
size at least `2Dt`. No factor for the number of possible subsets is lost. -/
theorem scarce_bound (G : SimpleGraph V) {D : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (S : Finset V) (t : ℕ) (hn : 0 < nv V) (hs : 2*D*t ≤ S.card) (ht : t^2 ≤ nv V) :
    t^2*(scarce G S t).card ≤ 12 * defect G := by
  let E := (scarce G S t).filter (typical G)
  have pt (M : V) (h : M ∈ E) : ((nv V : ℤ)*t)^2 ≤ (diff G S M)^2 := by
    obtain ⟨h,hM⟩ := mem_filter.mp h; have he := (mem_filter.mp h).2.le
    have h₁ := Nat.mul_le_mul_right (2*t) (typical_degree G hd hM)
    have h₂ := Nat.mul_le_mul_right (nbr G M).card hs
    have h₃ : 2*(nv V)*t ≤ S.card * (nbr G M).card := by nlinarith only [h₁,h₂]
    have h₄ := Nat.mul_le_mul_left (nv V) he
    have z : (nv V : ℤ)*t ≤ -(diff G S M) := by
      unfold diff; zify at h₃ h₄; linarith
    have nn : (0 : ℤ) ≤ (nv V : ℤ)*t := by positivity
    nlinarith only [mul_self_le_mul_self nn z]
  have h0 := (sum_le_sum (s := E) pt).trans
    ((sum_le_univ_sum_of_nonneg (fun M => sq_nonneg (diff G S M))).trans (variance G S))
  simp only [sum_const, nsmul_eq_mul,mul_pow] at h0
  have h1 : t^2 * E.card ≤ 2*defect G := by
    apply Nat.le_of_mul_le_mul_left (c := (nv V)^2) _ (by positivity)
    zify; nlinarith only [h0]
  have h2 : (scarce G S t).filter (fun M => ¬typical G M) ⊆ atyp G :=
    fun M h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have h3 := card_filter_add_card_filter_not (s := scarce G S t) (typical G)
  change E.card + _ = _ at h3
  have h4 := (Nat.mul_le_mul ht (card_le_card h2)).trans (atyp_small G)
  nlinarith only [Nat.add_le_add h1 h4, congrArg (t^2*·) h3]

end Erdos713.AliasLow
