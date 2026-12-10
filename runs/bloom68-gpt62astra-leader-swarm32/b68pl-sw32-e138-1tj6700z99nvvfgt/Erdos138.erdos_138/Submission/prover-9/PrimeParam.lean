import Submission.PrimePool
import Submission.PrimeAssign
/-! # Prime-exception budget in the stretched-exponential quantized-cell construction -/
open Filter
open scoped Classical
namespace Erdos138.Q

private theorem eventually_slow (A : ℕ) : ∀ᶠ j : ℕ in atTop, A*(j+1) ≤ 2^j := by
  have hsquare (j : ℕ) (hj : 4 ≤ j) : j*j ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; nlinarith
  filter_upwards [eventually_ge_atTop (A+4)] with j hj
  exact le_trans (by nlinarith [Nat.mul_le_mul_right j (show A+1 ≤ j by omega)]) (hsquare j (by omega))

private theorem curvatureCap {u C : ℕ} (_hu : 2 ≤ u) (hc : C ≤ u) :
    C*u^4 * (2^(u^4))^2 ≤ 2^(4*u^4) := by
  have hu4 : u ≤ u^4 := Nat.le_self_pow (by decide) u
  have hv : u^4 ≤ 2^(u^4) := Nat.le_of_lt (Nat.lt_two_pow_self (n:=u^4))
  have hC : C ≤ 2^(u^4) := hc.trans (hu4.trans hv)
  calc C*u^4 * (2^(u^4))^2 ≤ (2^(u^4)*2^(u^4))*(2^(u^4))^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hv)
       _ = _ := by rw [Nat.mul_comm 4, pow_mul]; ring

private theorem primeBudget {j u C : ℕ} (hu : u=2^j)
    (hlarge : 100000*(C+1)*(j+1) ≤ u) :
    let k := u^8
    let m := C*u^4
    let t := u^3/100+1
    k^(20*m) * (m*(2^(u^4))^2) * k^t * k^t < (2^(u^2))^t := by
  dsimp only
  have hupos : 0 < u := by rw [hu]; positivity
  have hC : C ≤ u := by nlinarith [Nat.mul_le_mul_left (100000*(C+1)) (show 1≤j+1 by omega)]
  have hu2 : 2 ≤ u := by nlinarith
  have hcap := curvatureCap hu2 hC
  let t := u^3/100+1
  change (u^8)^(20*(C*u^4)) * _ * (u^8)^t * (u^8)^t < (2^(u^2))^t
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcap))) ?_
  have hpow : u^8 = (2:ℕ)^(8*j) := by rw [hu, ← pow_mul, Nat.mul_comm 8]
  rw [hpow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have hp : u^3 < 100*t := by dsimp [t]; omega
  have hx : 200*(160*C*j+4) ≤ u := by nlinarith
  have hx' : 2*(160*C*j+4)*u^4 < u^2*t := by
    have hfirst := Nat.mul_le_mul_right (u^4) hx
    have hsecond := Nat.mul_lt_mul_of_pos_left hp (pow_pos hupos 2)
    nlinarith only [hfirst,hsecond]
  have hu_sq : u ≤ u^2 := Nat.le_self_pow (by decide) u
  have hy : 32*j ≤ u^2 := le_trans (by nlinarith) hu_sq
  have hy' := Nat.mul_le_mul_right t hy
  nlinarith only [hx',hy']

/-- Complete prime assignment at the dyadic parameters. All sufficiently large `j` work,
and the threshold is independent of the actual template family `W`. -/
theorem prime_assignment (C : ℕ) : ∀ᶠ j : ℕ in atTop,
    let u := 2^j
    let k := u^8
    let B := 2^(u^4)
    let m := C*u^4
    ∀ (W : Finset (Fin k → Fin m → Fin (4*k))), W.card ≤ k^(20*m) →
    ∃ q : (Fin m → Fin (4*k)) → ℕ,
      (∀ a, (q a).Prime ∧ k < q a ∧ q a ≤ (2^(u^2))^3) ∧
      ∀ w ∈ W, ∀ c, 0<c → c ≤ m*B^2 →
        (∀ a, (Finset.univ.filter (fun i : Fin k ↦ w i=a)).card ≤ u^5) →
        (Finset.univ.filter (fun i : Fin k ↦ q (w i) ∣ c)).card ≤ k/100 := by
  classical
  filter_upwards [eventually_slow (100000*(C+1))] with j hj
  let u := 2^j
  let k := u^8
  let B := 2^(u^4)
  let m := C*u^4
  let M := 2^(u^2)
  let P := PrimePool.pool 0 M
  let t := u^3/100+1
  dsimp only
  intro W hW
  have hlarge : 100000*(C+1)*(j+1) ≤ u := hj
  have hu : 4 ≤ u := by nlinarith
  have hC : C ≤ u := by nlinarith
  have hM : 100 ≤ M := by
    apply le_trans (show 100 ≤ (2:ℕ)^7 by decide)
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  have hkM : k ≤ M := by
    change (2^j)^8 ≤ 2^(u^2)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have : 8*j ≤ u := by nlinarith
    exact (by simpa [Nat.mul_comm j] using this : j*8≤u).trans (Nat.le_self_pow (by decide) _)
  have hp : M ≤ P.card := by simpa [P] using PrimePool.card_pool 0 M hM
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  have hsmall : m*B^2 ≤ 2^k := by
    refine (curvatureCap (by omega : 2≤u) hC).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    change 4*u^4 ≤ u^8
    rw [show u^8 = u^4*u^4 by ring]
    exact Nat.mul_le_mul_right _ (le_trans hu (Nat.le_self_pow (by decide) _))
  have hBad (c : ℕ) (hc : 0<c) (hcm : c ≤ m*B^2) : (P.filter (fun p ↦ p ∣ c)).card ≤ k := by
    have h := PrimePool.pool_bad_le_log2 0 M c hc.ne'
    refine h.trans ?_
    rw [Nat.log2_eq_log_two]
    simpa [Nat.log_pow Nat.one_lt_two] using Nat.log_monotone (b:=2) (hcm.trans hsmall)
  have hsize : W.card*(m*B^2)*k^t*k^t < P.card^t := by
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hW))).trans_lt ?_
    exact (primeBudget (C:=C) (u:=u) (j:=j) rfl hj).trans_le (Nat.pow_le_pow_left hp t)
  obtain ⟨q, hq, hbad⟩ := assign_sparse_divisors W P hne k hBad hsize
  refine ⟨q, ?_, ?_⟩
  · intro a
    obtain ⟨h1,h2,h3⟩ := PrimePool.mem_pool.mp (hq a)
    exact ⟨h1, hkM.trans_lt h2, by simpa [M] using h3⟩
  · intro w hw c hc hcm hf
    have H := hbad w hw c hc hcm (u^5) (fun a ↦ by
      convert hf a using 2
      ext; simp)
    calc _ ≤ (t-1)*u^5 := by convert H using 2
         _ ≤ _ := ?_
    change (t-1)*u^5 ≤ k/100
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    have hdiv := Nat.div_mul_le_self (u^3) 100
    calc (t-1)*u^5*100 = ((u^3/100)*100)*u^5 := by dsimp [t]; ring
         _ ≤ u^3*u^5 := Nat.mul_le_mul_right _ hdiv
         _ = _ := by dsimp [k]; ring

end Erdos138.Q
