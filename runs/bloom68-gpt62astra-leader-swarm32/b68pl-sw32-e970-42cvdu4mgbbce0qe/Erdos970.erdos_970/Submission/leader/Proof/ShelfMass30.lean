import FormalConjecturesUtil
import Submission.Proof.BridgeFullNat2

/-! # Elementary finite Euler product dichotomy outside the modulus divisors -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.ShelfMass30
open Nat Finset
open scoped Classical

/-- Natural sieving density for a prime shelf. -/
noncomputable def V (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

private theorem V_pos {P : Finset ℕ} (h : ∀ p∈P, p.Prime) : 0 < V P := by
  apply prod_pos; intro p hp
  exact sub_pos.mpr <| (div_lt_one (by exact_mod_cast (h p hp).pos)).2 (by exact_mod_cast (h p hp).one_lt)

/-- A one-sided finite Euler bound, with no PNT or Mertens constant. -/
theorem all_primes (b : ℕ) : Real.log ((b+1:ℕ):ℝ) * V (b+1).primesBelow ≤ 1 := by
  let f : ℕ →* ℝ := {toFun := fun n : ℕ => (n:ℝ)⁻¹, map_one' := by simp, map_mul' := by simp [mul_comm]}
  have H := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric (f:=f)
    (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖ < 1; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_lt_one₀ (by exact_mod_cast hp.pos : 0<(p:ℝ))]; exact_mod_cast hp.one_lt) (b+1)).2
  let u := Icc 1 b
  let e : u ↪ (b+1).smoothNumbers := ⟨fun n => ⟨n.1, by
    apply mem_smoothNumbers'.2; intro p hp hd
    have hh := mem_Icc.mp n.2
    have := Nat.le_of_dvd (by omega) hd
    omega⟩, fun _ _ h => Subtype.ext (congrArg (fun t : (b+1).smoothNumbers => t.val) h)⟩
  have H' := H.summable.sum_le_tsum (u.attach.map e) (fun n _ => (by change 0≤((n:ℕ):ℝ)⁻¹; positivity))
  rw [H.tsum_eq, sum_map] at H'
  change (∑ n ∈ u.attach, ((n.1:ℕ):ℝ)⁻¹) ≤ _ at H'
  rw [sum_attach u (fun n : ℕ => (n:ℝ)⁻¹)] at H'
  have hlog := log_add_one_le_harmonic b
  rw [harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  have H'' : Real.log ((b+1:ℕ):ℝ) ≤ (V (b+1).primesBelow)⁻¹ := by
    refine hlog.trans (H'.trans_eq ?_)
    simp [V, f, one_div, prod_inv_distrib]
  exact (le_div_iff₀ (V_pos fun _ hp => prime_of_mem_primesBelow hp)).1 (by simpa [one_div] using H'')

/-- Deleting `k` primes costs a factor at most `k+1`. This is the telescoping
comparison of distinct primes, in increasing order, with `2,3,…,k+1`. -/
theorem removed (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) : 1 ≤ ((P.card:ℝ)+1)*V P := by
  induction P using Finset.induction_on_max with
  | empty => simp [V]
  | insert p P hmax ih =>
    have hpp := hP p (mem_insert_self ..)
    have hp' : ∀ i∈P,i.Prime := fun i hi => hP i (mem_insert_of_mem hi)
    have hp : p ∉ P := fun h => lt_irrefl p (hmax p h)
    have hc := card_le_card (s:=P) (t:=Ico 2 p) (fun j hj => mem_Ico.mpr ⟨(hp' j hj).two_le,hmax j hj⟩)
    rw [Nat.card_Ico] at hc
    have h2 : P.card+2 ≤ p := by have := hpp.two_le; omega
    have hh : ((P.card:ℝ)+2)/p ≤ 1 := (div_le_one (by exact_mod_cast hpp.pos)).mpr (by exact_mod_cast h2)
    have hv : 0 < V P := V_pos hp'
    specialize ih hp'
    rw [card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, show V (insert p P) = (1-1/(p:ℝ))*V P by simp [V,hp]]
    refine ih.trans ?_
    calc
      ((P.card:ℝ)+1)*V P ≤ (((P.card:ℝ)+2)-((P.card:ℝ)+2)/p)*V P := by gcongr; linarith
      _ = _ := by ring

/-- At most `log₂ q` distinct primes are removed. -/
theorem card_primeFactors {q : ℕ} (hq : 0 < q) : (q.primeFactors.card:ℝ) ≤ Real.log q / Real.log 2 := by
  have h : 2^q.primeFactors.card ≤ q := calc
    _ = ∏ _p ∈ q.primeFactors, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod' (fun _ hp => (prime_of_mem_primeFactors hp).two_le)
    _ ≤ q := Nat.le_of_dvd hq (prod_primeFactors_dvd q)
  have h' : (2:ℝ)^q.primeFactors.card ≤ q := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity : 0 < (2:ℝ)^q.primeFactors.card) h'
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by rwa [Real.log_pow] at hh)

/-- At least one side of any partition of the primes contains a sieve shelf,
prime to `q`, with the stated product saving. The shelf depends on `S,b,q`
only, not on the arithmetic progression or its endpoints. -/
theorem split (S : Set ℕ) (b q : ℕ) (hq : 0<q) : ∃ P : Finset ℕ,
    (∀ p∈P, p.Prime ∧ ¬p∣q ∧ p≤b) ∧ ((∀ p∈P,p∈S) ∨ (∀ p∈P,p∉S)) ∧
    V P^2 * Real.log ((b+1:ℕ):ℝ) ≤ 1 + Real.log q / Real.log 2 := by
  classical
  let U := (b+1).primesBelow
  let E := U.filter (fun p => p ∣ q)
  let D := U.filter (fun p => ¬p ∣ q)
  let A := D.filter (fun p => p ∈ S)
  let B := D.filter (fun p => p ∉ S)
  have hu : ∀ p∈U, p.Prime := fun _ hp => prime_of_mem_primesBelow hp
  have he : ∀ p∈E, p.Prime := fun p hp => hu p (mem_filter.mp hp).1
  have hd : ∀ p∈D, p.Prime ∧ ¬p∣q ∧ p≤b := by
    intro p hp; obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact ⟨hu _ hp,hn,Nat.lt_succ_iff.mp (mem_primesBelow.mp hp).1⟩
  have ha : ∀ p∈A,p.Prime := fun p hp => (hd p (mem_filter.mp hp).1).1
  have hb : ∀ p∈B,p.Prime := fun p hp => (hd p (mem_filter.mp hp).1).1
  have ve : V E * V D = V U := prod_filter_mul_prod_filter_not _ _ _
  have vd : V A * V B = V D := prod_filter_mul_prod_filter_not _ _ _
  have ec : (E.card:ℝ) ≤ Real.log q / Real.log 2 := by
    refine le_trans ?_ (card_primeFactors hq); exact_mod_cast card_le_card (s:=E) (t:=q.primeFactors)
      (fun p hp => mem_primeFactors.mpr ⟨he p hp,(mem_filter.mp hp).2,hq.ne'⟩)
  let L := Real.log ((b+1:ℕ):ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 b)
  have huv : V U * L ≤ 1 := by simpa [U,L,mul_comm] using all_primes b
  have hD : V D * L ≤ 1+Real.log q / Real.log 2 := calc
    _ ≤ (E.card+1:ℝ)*V E*(V D*L) := le_mul_of_one_le_left (mul_nonneg (V_pos (fun p hp => (hd p hp).1)).le hL) (removed E he)
    _ = ((E.card:ℝ)+1)*(V U*L) := by rw [← ve]; ring
    _ ≤ ((E.card:ℝ)+1)*1 := by gcongr
    _ ≤ _ := by linarith
  rcases le_total (V A) (V B) with h | h
  · refine ⟨A,fun p hp => hd p (mem_filter.mp hp).1,Or.inl (fun _ hp => (mem_filter.mp hp).2),?_⟩
    exact le_trans (mul_le_mul_of_nonneg_right ((sq (V A) ▸ mul_le_mul_of_nonneg_left h (V_pos ha).le).trans_eq vd) hL) hD
  · refine ⟨B,fun p hp => hd p (mem_filter.mp hp).1,Or.inr (fun _ hp => (mem_filter.mp hp).2),?_⟩
    rw [← vd, mul_comm (V A)] at hD
    exact le_trans (mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_mul_of_nonneg_left h (V_pos hb).le) hL) hD

end Erdos970.ShelfMass30
