import Submission.Decode
import Submission.Sweep

/-!
# Integer weights from the high-exit program

Set `U = 2^k` and `H(i) = U p(i)`. Backward induction shows that the
potential at node `i` is `2^i` times an odd integer: the left edge advances
one slot and the right edge skips it. The same holds for the signed step
`w(i) = H(i+1) - H(i)`.

Use modulus `q = U-H(0)`. To the scalar step `w(i)` add `q` times the
position step. Modulo `q` the decoder still applies, but in the integers
a nonzero relation modulo `q` must now have height divisible by `g+1`.
-/

namespace SplitFlow

private theorem dyadic {g : ℕ} (D : Program g) (i : ℕ) (hi : i ≤ D.k) :
    ∃ z : ℤ, (2:ℚ)^D.k * D.p i = 2^i * (2*(z:ℚ)+1) := by
  by_cases hend : i = D.k
  · subst i
    exact ⟨0, by simp [D.p_end]⟩
  · have hlt : i < D.k := by omega
    obtain ⟨a, ha⟩ := dyadic D (i+1) hlt
    have right : ∃ v : ℤ, (2:ℚ)^D.k * D.p (D.R i) = 2^(i+2) * (v:ℚ) := by
      by_cases hr : D.R i ≤ D.k
      · obtain ⟨z, hz⟩ := dyadic D (D.R i) hr
        obtain ⟨j, hj⟩ := Nat.le.dest (D.skip i hlt)
        refine ⟨(2:ℤ)^j*(2*z+1), ?_⟩
        rw [hz, ← hj, pow_add]
        push_cast
        ring
      · have hf : D.R i = D.k+1 := by have := D.right_le i hlt; omega
        exact ⟨0, by simp [hf, D.p_fail]⟩
    obtain ⟨v, hv⟩ := right
    refine ⟨a+v, ?_⟩
    have heq : (2:ℚ)^D.k * D.p i = ((2:ℚ)^D.k * D.p (i+1) + (2:ℚ)^D.k * D.p (D.R i))/2 := by
      linear_combination ((2:ℚ)^D.k / 2) * D.p_step i hlt
    rw [heq, ha, hv, pow_succ, pow_succ, pow_succ]
    push_cast
    ring
termination_by D.k - i
decreasing_by all_goals first | omega | (have := D.skip i hlt; omega)

private def H {g : ℕ} (D : Program g) (i : ℕ) : ℤ := ⌊(2:ℚ)^D.k * D.p i⌋

private theorem H_props {g : ℕ} (D : Program g) {i : ℕ} (hi : i ≤ D.k) :
    (H D i : ℚ) = 2^D.k * D.p i ∧ ∃ z : ℤ, H D i = (2:ℤ)^i*(2*z+1) := by
  obtain ⟨z, hz⟩ := dyadic D i hi
  have heq : (2:ℚ)^D.k * D.p i = (((2:ℤ)^i*(2*z+1) : ℤ) : ℚ) := by simpa using hz
  simp only [H, heq, Int.floor_intCast]
  exact ⟨trivial, z, rfl⟩

private theorem H_at_fail {g : ℕ} (D : Program g) : H D (D.k+1) = 0 := by simp [H, D.p_fail]

private theorem H_spec {g : ℕ} (D : Program g) {i : ℕ} (hi : i ≤ D.k+1) :
    (H D i : ℚ) = 2^D.k * D.p i := by
  by_cases h : i ≤ D.k
  · exact (H_props D h).1
  · have h' : i = D.k+1 := by omega
    simp [h', H_at_fail, D.p_fail]

private def makeData {g : ℕ} (D : Program g) : IntData D where
  H := H D
  w i := H D (i+1) - H D i
  H_end := by
    have h := (H_props D (le_refl D.k)).1
    rw [D.p_end, mul_one] at h
    exact_mod_cast h
  H_fail := H_at_fail D
  left_eq := by intros; omega
  right_eq := by
    intro i hi
    have step := congrArg (fun p : ℚ => (2:ℚ)^D.k*p) (D.p_step i hi)
    have hrat : (H D (D.R i) : ℚ) = H D i - ((H D (i+1) : ℚ) - H D i) := by
      rw [H_spec D (D.right_le i hi), H_spec D (by omega : i ≤ D.k+1), H_spec D (by omega : i+1 ≤ D.k+1)]
      linear_combination -step
    exact_mod_cast hrat
  H_odd := fun _ hi => (H_props D hi).2
  w_odd := by
    intro i hi
    obtain ⟨a,ha⟩ := (H_props D (i:=i+1) hi).2
    obtain ⟨b,hb⟩ := (H_props D hi.le).2
    exact ⟨2*a-b, by rw [ha,hb,pow_succ]; ring⟩

private theorem potential_bounds {g : ℕ} (D : Program g) {i : ℕ} (hi : i ≤ D.k+1) :
    0 ≤ H D i ∧ H D i ≤ (2:ℤ)^D.k := by
  obtain ⟨hl,hu⟩ := D.p_bounds i hi
  have hull : (H D i : ℚ) ≤ 2^D.k := by
    rw [H_spec D hi]
    simpa using (mul_le_mul_of_nonneg_left hu (by positivity : (0:ℚ) ≤ 2^D.k))
  have hl' : (0:ℚ) ≤ H D i := by rw [H_spec D hi]; positivity
  exact ⟨by exact_mod_cast hl', by exact_mod_cast hull⟩

private theorem modulus_bounds {g : ℕ} (D : Program g) :
    (2:ℤ)^D.k ≤ 2*(2^D.k - H D 0) ∧ 8*(2^D.k - H D 0) ≤ 7*2^D.k := by
  have hn : (0:ℚ) ≤ 2^D.k := by positivity
  have hlo := mul_le_mul_of_nonneg_left D.p_lo hn
  have hhi := mul_le_mul_of_nonneg_left D.p_hi hn
  rw [← H_spec D (by omega : 0 ≤ D.k+1)] at hlo hhi
  constructor
  · exact_mod_cast (show (2:ℚ)^D.k ≤ 2*(2^D.k - H D 0) by linarith)
  · exact_mod_cast (show (8:ℚ)*(2^D.k - H D 0) ≤ 7*2^D.k by linarith)

/-- Lift the modular digit `I.w i` by an integer multiple of the modulus.
On a ternary vector whose lifted sum is `q*t`, the original height is
`t-s`, where `s` is the word's displacement. The decoder gives `s=(t-s)*g`;
thus `t=(t-s)*(g+1)`. -/
private theorem lifted_gap {g b : ℕ} (hb : b < g+1) (D : Program g) (I : IntData D)
    (Q : ℤ) (hQ : Q = (2:ℤ)^D.k - I.H 0) (e : Fin D.k → ℤ) (t : ℤ)
    (he : ∀ i, |e i| ≤ 1)
    (ht : (∑ i, e i * (I.w i + Q * (D.x (i.val+1) - D.x i))) = Q*t)
    (hsmall : |t| ≤ (b:ℤ)) : ∀ i, e i = 0 := by
  let E (i : ℕ) : ℤ := if h : i < D.k then e ⟨i,h⟩ else 0
  let c (i : ℕ) := D.x (i+1) - D.x i
  let s : ℤ := ∑ i ∈ Finset.range D.k, E i*c i
  have hfin (f : ℕ → ℤ) : (∑ i : Fin D.k, e i * f i) = ∑ i ∈ Finset.range D.k, E i * f i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => E i*f i)]
    simp only [E, Fin.isLt, ↓reduceDIte, Fin.eta]
  have ht' : (∑ i ∈ Finset.range D.k, E i * (I.w i + Q*c i)) = Q*t := by
    simpa only [← hfin (fun i => I.w i + Q*c i), c] using ht
  have hsplit : (∑ i ∈ Finset.range D.k, E i * (I.w i + Q*c i)) =
      (∑ i ∈ Finset.range D.k, E i * I.w i) + Q*s := by
    simp only [mul_add, Finset.sum_add_distrib, s, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intros
    ring
  rw [hsplit] at ht'
  have hrel : (∑ i ∈ Finset.range D.k, E i * I.w i) = ((2:ℤ)^D.k - I.H 0)*(t-s) := by
    rw [← hQ, mul_sub]; linarith
  obtain ⟨zeroAt, hx⟩ := decode D I E (t-s) (by intro i hi; simpa [E,hi] using he ⟨i,hi⟩) hrel
  change s = (t-s)*(g:ℤ) at hx
  have ht_eq : t = (t-s)*((g:ℤ)+1) := by linear_combination hx
  have hzero : t-s = 0 := by
    by_contra hn
    have hmin : 1 ≤ |t-s| := by have := abs_pos.mpr hn; omega
    have hab := congrArg abs ht_eq
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (g:ℤ)+1)] at hab
    have hh : (b:ℤ) < (g:ℤ)+1 := by exact_mod_cast hb
    nlinarith only [hh, hsmall, hab, mul_le_mul_of_nonneg_right hmin (by positivity : 0 ≤ (g:ℤ)+1)]
  intro i
  simpa only [E, i.isLt, ↓reduceDIte, Fin.eta] using zeroAt hzero i i.isLt

/-- For every prescribed height cutoff there is a block saving at least one
 eighth of its binary word count. -/
theorem existsBlock (b : ℕ) : Nonempty (Block b) := by
  let g := b+2
  obtain ⟨D⟩ := existsProgram g (by dsimp [g]; omega)
  let I := makeData D
  let Q : ℤ := 2^D.k - H D 0
  obtain ⟨hlo, hs⟩ := modulus_bounds D
  change (2:ℤ)^D.k ≤ 2*Q at hlo
  change 8*Q ≤ 7*(2:ℤ)^D.k at hs
  have hpos : 0 < Q := by
    have h : (0:ℤ) < 2^D.k := by positivity
    omega
  have hq : (Q.toNat : ℤ) = Q := Int.toNat_of_nonneg hpos.le
  refine ⟨{ k := D.k, q := Q.toNat, q_pos := by omega, saving := ?_,
            w := fun i => I.w i + Q * (D.x (i.val+1) - D.x i), bound := ?_, gap := ?_ }⟩
  · rw [← hq] at hs
    exact_mod_cast hs
  · intro i
    rw [hq]
    have hi := i.isLt
    have hL := potential_bounds D (show (i:ℕ)+1 ≤ D.k+1 by omega)
    have hR := potential_bounds D (D.right_le i hi)
    change 0 ≤ I.H (i.val+1) ∧ I.H (i.val+1) ≤ 2^D.k at hL
    change 0 ≤ I.H (D.R i) ∧ I.H (D.R i) ≤ 2^D.k at hR
    rw [I.left_eq i hi] at hL
    rw [I.right_eq i hi] at hR
    have hw : |I.w i| ≤ Q := abs_le.mpr ⟨by omega, by omega⟩
    have hc := D.step_bound i hi
    calc
      _ ≤ |I.w i| + |Q*(D.x (i.val+1) - D.x i)| := abs_add_le ..
      _ ≤ 2*Q := by
        rw [abs_mul, abs_of_nonneg hpos.le]
        linarith only [hw, mul_le_mul_of_nonneg_left hc hpos.le]
  · intro e t he ht hsmall
    rw [hq] at ht
    exact lifted_gap (by dsimp [g]; omega : b < g+1) D I Q rfl e t he ht hsmall

end SplitFlow
