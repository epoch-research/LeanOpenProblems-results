import Mathlib

/-! Removing high-energy ordered pairs on many rows, then forgetting the factorization of
`x=2*n*d`. Directed signed rows, with no independence assumption on their excluded costs. -/
namespace E773.PhysicalRows
open Finset

variable {ι : Type*}

def physical (r : ℤ × ℤ) : ℤ := 2*r.1*r.2

/-- The Markov deletion is on *rows*, even though `cost` is a count of ordered pairs in a row. -/
theorem surviving_rows (S : Finset ι) (cost : ι → ℕ) (P Y : ℕ) (hY : 0<Y)
    (hs : 2*P*(∑ r∈S, cost r) ≤ Y^2*S.card) :
    S.card ≤ 2*(S.filter (fun r => P*cost r ≤ Y^2)).card := by
  classical
  let B := S.filter (fun r => Y^2 < P*cost r)
  have h₁ : Y^2*B.card ≤ P*(∑ r∈S, cost r) := by
    calc _ = ∑ _∈B, Y^2 := by simp [mul_comm]
         _ ≤ ∑ r∈B, P*cost r := sum_le_sum fun r hr => (mem_filter.mp hr).2.le
         _ ≤ ∑ r∈S, P*cost r := sum_le_sum_of_subset (filter_subset _ _)
         _ = _ := (mul_sum ..).symm
  have hb : 2*B.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left (c:=Y^2) _ (by positivity)
    nlinarith only [h₁,hs]
  have hc : (S.filter (fun r => P*cost r ≤ Y^2)).card+B.card=S.card := by
    simpa [B] using card_filter_add_card_filter_not (s:=S) (p:=fun r => P*cost r ≤ Y^2)
  omega

/-- The local capacity hypothesis in the reciprocal-row lemma. Width `Y`, at least `Y/K`
original readings, amplitude ≥ `1/K`, and normalized squared mass ≤ `K`. -/
theorem row_room {Y K P c bad : ℕ} {C η : ℝ} (hK : 0<K) (hC : 0<C) (hc : C≤K)
    (hη : 1≤η*K) (hM : Y≤K*c) (hP : 4*K^6≤P) (hb : P*bad ≤ Y^2) :
    (Y:ℝ)^2+(P:ℝ)*(bad:ℝ) ≤ P*(η^2*(c:ℝ)^2/(2*C^2)) := by
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hm : (Y:ℝ)≤K*(c:ℝ) := by exact_mod_cast hM
  have hj : (4:ℝ)*(K:ℝ)^6≤P := by exact_mod_cast hP
  have hs : (P:ℝ)*(bad:ℝ)≤(Y:ℝ)^2 := by exact_mod_cast hb
  have hn : 0≤η := nonneg_of_mul_nonneg_left (hη.trans' zero_le_one) hk
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  calc ((Y:ℝ)^2 + (P:ℝ)*bad)*(2*C^2) ≤ (2*(Y:ℝ)^2)*(2*C^2) := by gcongr; linarith
       _ ≤ (2*((K:ℝ)*c)^2)*(2*(K:ℝ)^2) := by gcongr
       _ ≤ ((4*(K:ℝ)^4)*(c:ℝ)^2)*(η*(K:ℝ))^2 := by
         have h := one_le_pow₀ hη (n:=2)
         nlinarith [mul_nonneg (show (0:ℝ) ≤ 4*(K:ℝ)^4*(c:ℝ)^2 by positivity)
           (sub_nonneg.mpr h)]
       _ = (4*(K:ℝ)^6)*(η^2*(c:ℝ)^2) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)

/-- At most 199 distinct large prime factors divide a nonzero integer of absolute value
bounded by `16*Y^99`. This avoids any loss from the multiplication table. -/
theorem card_large_primeFactors {Y : ℕ} (hY : 17≤Y) {n : ℕ} (hn : 0<n)
    (hsize : n ≤ 16*Y^99) :
    ((n.primeFactors).filter (Y≤ ·^2)).card < 200 := by
  classical
  let A := n.primeFactors.filter (Y ≤ ·^2)
  change A.card < 200
  have hsub : A⊆n.primeFactors := filter_subset _ _
  have hdvd : ∏ p∈A, p ∣ n := (prod_dvd_prod_of_subset _ _ (fun j => j) hsub).trans (Nat.prod_primeFactors_dvd n)
  have hprod := Nat.le_of_dvd hn hdvd
  have hlow : Y^A.card ≤ (∏ p∈A,p)^2 := by
    calc Y^A.card = ∏ _∈A,Y := by simp
         _ ≤ ∏ p∈A, p^2 := prod_le_prod' (fun p hp => (mem_filter.mp hp).2)
         _ = _ := prod_pow ..
  by_contra! h
  have hz : Y^200 ≤ (16*Y^99)^2 := (Nat.pow_le_pow_right (by omega) h).trans <|
    hlow.trans (Nat.pow_le_pow_left (hprod.trans hsize) _)
  have h1 : 16^2 < Y^2 := Nat.pow_lt_pow_left (by omega) (by decide)
  have h2 : (16*Y^99)^2 < Y^200 := by
    rw [mul_pow, show (200:ℕ)=2+99*2 by decide,pow_add,pow_mul]
    exact Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  omega

/-- An upper bound for each fibre of `x=2*n*d` on actual palette rows, with either sign of d. -/
theorem card_row_fiber (Y : ℕ) (S : Finset (ℤ×ℤ)) (x : ℤ) (hY : 17≤Y) (hx : x≠0)
    (hsize : x.natAbs ≤ 16*Y^99)
    (hrow : ∀ r∈S, 0≤r.1 ∧ r.1.natAbs.Prime ∧ (Y:ℤ)≤2*r.1) :
    (S.filter (physical · = x)).card ≤ 200 := by
  classical
  let A := x.natAbs.primeFactors.filter (Y ≤ ·^2)
  have hcard : A.card<200 := card_large_primeFactors hY
    (Int.natAbs_pos.mpr hx) hsize
  apply le_trans _ hcard.le
  apply card_le_card_of_injOn (fun r : ℤ×ℤ => r.1.natAbs)
  · intro r hr
    obtain ⟨hs,he⟩ := mem_filter.mp hr
    obtain ⟨hp,prime,hy⟩ := hrow r hs
    have hfact : r.1.natAbs ∣ x.natAbs := by
      rw [←he,physical, Int.natAbs_mul, Int.natAbs_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    apply mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,hfact,Int.natAbs_ne_zero.mpr hx⟩,?_⟩
    have har : (r.1.natAbs:ℤ)=r.1 := Int.natAbs_of_nonneg hp
    have hy' : Y ≤ 2*r.1.natAbs := by exact_mod_cast (by simpa [har] using hy : (Y:ℤ)≤2*(r.1.natAbs:ℤ))
    exact hy'.trans (by nlinarith [prime.two_le, Nat.mul_le_mul_right r.1.natAbs prime.two_le])
  · rintro ⟨n,d⟩ h₁ ⟨m,e⟩ h₂ he
    obtain ⟨hs₁,hx₁⟩ := mem_filter.mp h₁
    obtain ⟨hs₂,hx₂⟩ := mem_filter.mp h₂
    obtain ⟨hn,hnp,_⟩ := hrow _ hs₁
    obtain ⟨hm,_,_⟩ := hrow _ hs₂
    dsimp at he hn hm hnp
    have he' : n=m := (Int.natAbs_of_nonneg hn).symm.trans <|
      (congrArg (fun t : ℕ => (t:ℤ)) he).trans (Int.natAbs_of_nonneg hm)
    subst m
    have hne : n≠0 := by intro h; subst n; exact Nat.not_prime_zero hnp
    change 2*n*d=x at hx₁
    change 2*n*e=x at hx₂
    have hde := mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ)≠0) hne) (hx₁.trans hx₂.symm)
    rw [hde]

/-- Weighted reciprocal input rows give distinct physical indices meeting the local energy-room
condition. Bounds are in the original signed scale, not just a count with factorization multiplicity. -/
theorem pruned_physical (Y K P : ℕ) (S : Finset (ℤ×ℤ)) (c cost : ℤ×ℤ → ℕ)
    (C η : ℝ) (hY : 17≤Y) (hK : 0<K) (hC : 0<C) (hc : C≤K) (hη : 1≤η*K)
    (hM : ∀r∈S, Y ≤ K*c r) (hP : 4*K^6 ≤ P)
    (hr : ∀r∈S, 0≤r.1 ∧ r.1.natAbs.Prime ∧ (Y:ℤ)≤2*r.1)
    (hx : ∀r∈S, physical r ≠ 0 ∧ (physical r).natAbs ≤ 16*Y^99)
    (hs : 2*P*(∑ r∈S, cost r) ≤ Y^2*S.card) :
    ∃ X : Finset ℤ, S.card ≤ 400*X.card ∧
      (∀ x∈X, x≠0 ∧ x.natAbs ≤ 16*Y^99) ∧
      ∀ x∈X, ∃ r∈S, physical r=x ∧ (Y:ℝ)^2+(P:ℝ)*cost r ≤
        P*(η^2*(c r:ℝ)^2/(2*C^2)) := by
  classical
  let G := S.filter (fun r => P*cost r ≤ Y^2)
  let X := G.image physical
  have hg : S.card ≤ 2*G.card := surviving_rows S cost P Y (by omega) hs
  have he : ∀ x∈X, ∃r∈G, physical r=x := fun _ h => mem_image.mp h
  have hx' : ∀ x∈X, x≠0 ∧ x.natAbs ≤ 16*Y^99 := by
    intro x hm
    obtain ⟨r,hr,rfl⟩ := he x hm
    exact hx r (mem_filter.mp hr).1
  have hmap := card_le_mul_card_image_of_maps_to (f:=physical) (s:=G) (t:=X)
    (fun _ h => mem_image_of_mem _ h) 200 (fun x hm => card_row_fiber Y G x hY (hx' x hm).1
      (hx' x hm).2 (fun r h => hr r (mem_filter.mp h).1))
  refine ⟨X,by omega,hx',?_⟩
  intro x hm
  obtain ⟨r,hr,rfl⟩ := he x hm
  have hs' := mem_filter.mp hr
  exact ⟨r,hs'.1,rfl,row_room hK hC hc hη (hM r hs'.1) hP hs'.2⟩

end E773.PhysicalRows
