import FormalConjecturesUtil

/-! NearestDet. -/


namespace Erdos101.NearestDet
open Finset Matrix
open scoped BigOperators Classical WithZero

variable {F I Γ J : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] [Fintype I] [LinearOrder I]

lemma row_op (M : Matrix I I F) (p : I → I) (a : I → F) (hp : ∀ i, a i ≠ 0 → p i < i) :
    (Matrix.of fun i j ↦ M i j-a i*M (p i) j).det=M.det := by
  classical
  let N : Matrix I I F := Matrix.of fun i j ↦ if j=p i then a i else 0
  have hl : (1-N).IsLowerTriangular := by
    intro i j hij; change i<j at hij
    simp only [Matrix.sub_apply,one_apply,Matrix.of_apply,N]
    rw [if_neg hij.ne]; by_cases h : a i=0
    · simp [h]
    · simp [ne_of_lt ((hp i h).trans hij) |>.symm]
  have hd : (1-N).det=1 := by
    rw [det_of_isLowerTriangular _ hl]
    apply Finset.prod_eq_one; intro i _; simp only [Matrix.sub_apply,one_apply_eq,Matrix.of_apply,N]
    by_cases h : a i=0
    · simp [h]
    · simp [(hp i h).ne.symm]
  have he : Matrix.of (fun i j ↦ M i j-a i*M (p i) j) = (1-N)*M := by
    rw [Matrix.sub_mul,one_mul]; ext i j
    simp [Matrix.mul_apply,N,ite_mul]
  rw [he,det_mul,hd,one_mul]

lemma val_det_le (v : Valuation F Γ) (M : Matrix I I F) (r : I → Γ)
    (h : ∀ i j, v (M i j) ≤ r i) : v M.det ≤ ∏ i,r i := by
  classical
  rw [Matrix.det_apply]; apply v.map_sum_le; intro σ hσ
  have hp : v (∏ i,M (σ i) i) ≤ ∏ i,r i := by
    rw [map_prod,←Equiv.prod_comp σ r]; exact Finset.prod_le_prod' fun i _ ↦ h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simpa [hs,v.map_neg] using hp

lemma prod_close (v : Valuation F Γ) (s : Finset J) (A B : J → F) (a r : Γ)
    (ha : ∀ i ∈ s, v (A i) ≤ a) (hb : ∀ i ∈ s, v (B i) ≤ a)
    (hd : ∀ i ∈ s, v (A i-B i) ≤ a*r) : v ((∏ i ∈ s,A i) - ∏ i ∈ s,B i) ≤ a^s.card * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have submem : s ⊆ insert i s := subset_insert i s
    have h := ih (fun j hj ↦ ha _ (submem hj)) (fun j hj ↦ hb _ (submem hj)) (fun j hj ↦ hd _ (submem hj))
    have hP : v (∏ j ∈ s,A j) ≤ a^s.card := by
      rw [map_prod,← Finset.prod_const]; apply prod_le_prod'; exact fun j hj ↦ ha _ (submem hj)
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,pow_succ]
    rw [show A i * (∏ j ∈ s,A j) - B i * (∏ j ∈ s,B j) = (A i-B i)*(∏ j ∈ s,A j) + B i*((∏ j ∈ s,A j)-(∏ j ∈ s,B j)) by ring]
    apply v.map_add_le
    · rw [map_mul]; exact (mul_le_mul' (hd i (mem_insert_self i s)) hP).trans_eq (by ac_rfl)
    · rw [map_mul]; exact (mul_le_mul' (hb i (mem_insert_self i s)) h).trans_eq (by ac_rfl)

def wordMatrix {D : ℕ} (word : I → Fin D → J) (X : I → J → F) : Matrix I I F :=
  Matrix.of fun i j ↦ ∏ t, X i (word j t)

noncomputable def prior (cost : I → I → ℕ) (i : I) : ℕ := ((univ.filter (· < i))).sup (cost i)

theorem maxprior_bound (v : Valuation F ℤᵐ⁰) (D : ℕ) (word : I → Fin D → J) (X : I → J → F)
    (height : I → ℤ) (cost : I → I → ℕ) (hb : ∀ i j, v (X i j) ≤ WithZero.exp (height i))
    (hc : ∀ i j, j < i → 0 < cost i j → ∃ u : F, ∀ t, v (X i t - u * X j t) ≤
      WithZero.exp (height i - (cost i j : ℤ))) :
    v (wordMatrix word X).det ≤ WithZero.exp (∑ i, ((D : ℤ)*height i - (prior cost i : ℤ))) := by
  classical
  have hp (i : I) : 0 < prior cost i → ∃ j < i, prior cost i=cost i j := by
    intro h
    by_cases he : ((univ.filter (· < i))).Nonempty
    · obtain ⟨j,hj,heq⟩ := exists_mem_eq_sup _ he (cost i); exact ⟨j,(mem_filter.mp hj).2,heq⟩
    · simp [prior,not_nonempty_iff_eq_empty.mp he] at h
  have hdu (i : I) : ∃ (j : I) (a : F), (a ≠ 0 → j < i) ∧ ∀ l, v (wordMatrix word X i l - a*wordMatrix word X j l) ≤ WithZero.exp ((D:ℤ)*height i-(prior cost i : ℤ)) := by
    by_cases h : 0 < prior cost i
    · obtain ⟨j,hj,he⟩ := hp i h
      obtain ⟨u,hu⟩ := hc i j hj (he ▸ h)
      refine ⟨j,u^D, fun _ ↦ hj,?_⟩; intro l
      let a := WithZero.exp (height i)
      let r := WithZero.exp (-(cost i j : ℤ))
      have hr : r ≤ 1 := by
        rw [← WithZero.exp_zero]; exact WithZero.exp_le_exp.mpr (by simp)
      have hu' (p : J) : v (X i p-u*X j p) ≤ a*r := by simpa [a,r,sub_eq_add_neg,WithZero.exp_add] using hu p
      have hu'' (p : J) : v (u*X j p) ≤ a := by
        rw [← sub_sub_cancel (X i p) (u*X j p)]
        exact v.map_sub_le (hb i p) ((hu' p).trans (mul_le_of_le_one_right' hr))
      have hh := prod_close v univ (fun t ↦ X i (word l t)) (fun t ↦ u*X j (word l t)) a r
        (fun t _ ↦ hb i _) (fun t _ ↦ hu'' _) (fun t _ ↦ hu' _)
      rw [Finset.prod_mul_distrib] at hh
      simpa only [wordMatrix,Matrix.of_apply,Finset.prod_const,card_univ,Fintype.card_fin,he,a,r,
        ←WithZero.exp_nsmul,←WithZero.exp_add,nsmul_eq_mul,sub_eq_add_neg] using hh
    · refine ⟨i,0,by simp,?_⟩; intro l
      have hh : ∏ t, v (X i (word l t)) ≤ ∏ t : Fin D, WithZero.exp (height i) := prod_le_prod' fun t _ ↦ hb i _
      simpa only [wordMatrix,Matrix.of_apply,zero_mul,sub_zero,map_prod,prod_const,card_univ,Fintype.card_fin,
        Nat.eq_zero_of_not_pos h, Nat.cast_zero,←WithZero.exp_nsmul,nsmul_eq_mul] using hh
  choose p a hp' ha using hdu
  rw [← row_op (wordMatrix word X) p a hp']
  have hh := val_det_le v _ _ ha
  have hprod (t : I → ℤ) : ∏ i, WithZero.exp (t i) = WithZero.exp (∑ i,t i) := by
    generalize (univ : Finset I)=s; induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [prod_insert hi,sum_insert hi,WithZero.exp_add,ih]
  rw [←hprod]; exact hh

end Erdos101.NearestDet
