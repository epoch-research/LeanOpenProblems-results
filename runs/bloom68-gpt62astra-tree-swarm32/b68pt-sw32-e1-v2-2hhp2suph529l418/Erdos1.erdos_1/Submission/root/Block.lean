import Submission.Model
import Submission.Binary

/-! # A block with two possible nonzero carries

The signed low-digit coefficients satisfy `a[j+1] = 2*a[j] - 2*k*(-1)^j`.
An ambiguous binary word modulo `q = 2^t + 1` differs at the top bit and
across one initial run of low bits. The recurrence makes its signed weight
difference exactly `k` or `-k`, while keeping all coefficients bounded by
about `2*k/3`.
-/

namespace CrtDSS

/-- The low digit coefficients. At every step the doubling relation is corrected
by an alternating multiple of the modulus. -/
def cv (r k : ℤ) : ℕ → ℤ
  | 0 => r
  | i + 1 => 2 * cv r k i - 2 * k * (-1)^i

def iv (d q : ℕ) : ℤ := ((2 * d * q / 3 + 1 : ℕ) : ℤ)

theorem cv_gap (r k : ℤ) (i : ℕ) :
    (k - r) + cv r k i - (∑ j ∈ Finset.range i, cv r k j) = (-1)^i * k := by
  induction i with
  | zero => simp [cv]
  | succ i ih =>
    rw [Finset.sum_range_succ, cv, pow_succ]
    linear_combination ih

private theorem cv_formula (r k : ℤ) (i : ℕ) :
    3 * cv r k i = 2 * k * (-1)^i + 2^i * (3*r - 2*k) := by
  induction i with
  | zero => simp [cv]
  | succ i ih =>
    simp only [cv, pow_succ]
    linear_combination 2 * ih

private theorem iv_error (d q : ℕ) :
    0 ≤ 3 * iv d q - 2 * (d : ℤ) * q ∧ 3 * iv d q - 2 * (d : ℤ) * q ≤ 3 := by
  have h₁ : 2*d*q ≤ 3*(2*d*q/3+1) := by omega
  have h₂ : 3*(2*d*q/3+1) ≤ 2*d*q+3 := by omega
  unfold iv
  constructor
  · apply sub_nonneg.mpr
    exact_mod_cast h₁
  · rw [sub_le_iff_le_add']
    exact_mod_cast h₂

theorem cv_bound (d q i : ℕ) (hqi : 2^i ≤ q) :
    3 * (cv (iv d q) ((d : ℤ) * (q : ℤ)) i).natAbs ≤ (2*d+3)*q := by
  set r := iv d q
  set k : ℤ := (d : ℤ) * q
  have herr : 0 ≤ 3*r - 2*k ∧ 3*r - 2*k ≤ 3 := by
    simpa only [r,k,← mul_assoc] using iv_error d q
  have hi : (2 : ℤ)^i ≤ q := by exact_mod_cast hqi
  have hp : 0 ≤ (2:ℤ)^i := by positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have h3 : |3*r - 2*k| ≤ 3 := by simpa only [abs_of_nonneg herr.1] using herr.2
  have hbound := calc
    |3 * cv r k i| = |2*k*(-1)^i + 2^i*(3*r - 2*k)| := by rw [cv_formula]
    _ ≤ |2*k*(-1)^i| + |2^i*(3*r - 2*k)| := abs_add_le _ _
    _ = 2*k + (2:ℤ)^i * |3*r - 2*k| := by
      rw [abs_mul, abs_neg_one_pow, mul_one, abs_of_nonneg (by positivity : 0 ≤ 2*k),
        abs_mul, abs_of_nonneg hp]
    _ ≤ 2*k + (q:ℤ)*3 := by gcongr
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (3:ℤ))] at hbound
  dsimp [k] at hbound
  linarith only [hbound]

theorem ctop_bound (d q : ℕ) (hq : 0 < q) :
    3 * (((d : ℤ) * (q : ℤ)) - iv d q).natAbs ≤ (2*d+3)*q := by
  have herr := iv_error d q
  rw [← Nat.cast_le (α := ℤ)]
  push_cast
  rw [← abs_of_nonneg (by norm_num : (0:ℤ) ≤ 3), ← abs_mul, abs_le]
  norm_num1
  have hk : 0 ≤ (d : ℤ) * q := by positivity
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  constructor <;> nlinarith [herr.1, herr.2]

theorem iv_coprime (d q : ℕ) (hq : q.Coprime 6) :
    Nat.Coprime (2*d*q/3+1) q := by
  apply Nat.coprime_of_dvd
  intro p hp hpr hpq
  let η := 3 * (2*d*q/3+1) - (2*d*q)
  have hηp : 0 < η := by dsimp [η]; omega
  have hη3 : η ≤ 3 := by dsimp [η]; omega
  have h1 : p ∣ 3 * (2*d*q/3+1) := dvd_mul_of_dvd_right hpr _
  have h2 : p ∣ 2*d*q := dvd_mul_of_dvd_right hpq _
  have h3 : p ∣ η := Nat.dvd_sub h1 h2
  have h4 : η ∣ 6 := by interval_cases η <;> decide
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpq (h3.trans h4) hq

theorem iv_cancel (d q : ℕ) (hq : q.Coprime 6) (b : ℤ)
    (hy : (q:ℤ) ∣ (((2*d*q/3+1:ℕ):ℤ)*b)) : (q:ℤ) ∣ b :=
  (iv_coprime d q hq).symm.isCoprime.dvd_of_dvd_mul_left hy

theorem shape_sum {t : ℕ} (l : Fin t) (s : ℤ) (w : ℕ → ℤ) :
    (∑ j : Fin t, (if j < l then -s else if j = l then s else 0) * w j.val) =
      s * (w l.val - ∑ j ∈ Finset.range l.val, w j) := by
  change (∑ j : Fin t, (if j.val < l.val then -s else if j = l then s else 0) * w j.val) = _
  simp_rw [← Fin.val_eq_val]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j < l.val then -s else if j = l.val then s else 0) * w j)]
  calc
    _ = (∑ j ∈ Finset.range t, if j = l.val then s * w j else 0) -
        ∑ j ∈ Finset.range t, if j < l.val then s * w j else 0 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : j < l.val
      · simp [h, ne_of_lt h]
      · simp [h, ite_mul]
    _ = s * w l.val - ∑ j ∈ Finset.range l.val, s * w j := by
      have hf : (Finset.range t).filter (· < l.val) = Finset.range l.val := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      simp [← Finset.sum_filter, hf, l.isLt]
    _ = _ := by rw [← Finset.mul_sum, mul_sub]

end CrtDSS

namespace DistinctSum

open CrtDSS

private theorem cv_congr (r d q : ℤ) (i : ℕ) : q ∣ cv r (d*q) i - r*(2:ℤ)^i := by
  induction i with
  | zero => simp [cv]
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨2*u - 2*d*(-1)^i, ?_⟩
    rw [cv, pow_succ (2:ℤ)]
    linear_combination 2*hu

private noncomputable def mkBlockNat (t d : ℕ) (hc : Nat.Coprime (modulus t) 6) :
    Block t (d:ℤ) := by
  let q : ℕ := modulus t
  let r : ℤ := iv d q
  let k : ℤ := (d:ℤ)*(q:ℤ)
  let w : ℕ → ℤ := cv r k
  let b : Fin (t+1) → ℤ := fun j => if j.val < t then w j.val else k-r
  have btop : b (Fin.last t) = k-r := by simp [b]
  have blow (i : Fin t) : b i.castSucc = w i.val := by simp [b, i.isLt]
  have hq : 0 < q := by simp [q, modulus]
  have qeq : (q:ℤ) = (2:ℤ)^t+1 := by simp [q, modulus]
  refine { b := b, small := ?_, decode := ?_ }
  · change ∀ j, 3 * |b j| ≤ (q:ℤ)*(2 * |(d:ℤ)|+3)
    intro j
    rw [abs_of_nonneg (Int.natCast_nonneg d)]
    refine Fin.lastCases (motive := fun j => 3 * |b j| ≤ (q:ℤ)*(2*(d:ℤ)+3)) ?_ ?_ j
    · rw [btop]
      dsimp only [k, r]
      rw [Int.abs_eq_natAbs, mul_comm (q:ℤ)]
      exact_mod_cast ctop_bound d q hq
    · intro i
      rw [blow]
      dsimp only [w,k,r]
      rw [Int.abs_eq_natAbs, mul_comm (q:ℤ)]
      exact_mod_cast cv_bound d q i (le_trans (Nat.pow_le_pow_right (by decide : 0<2)
        i.isLt.le) (by dsimp [q, modulus]; omega))
  · intro x hx hdiv
    change (q:ℤ) ∣ ∑ j, x j * b j at hdiv
    have bcongr (j : Fin (t+1)) : (q:ℤ) ∣ b j - r*(2:ℤ)^j.val := by
      refine Fin.lastCases (motive := fun j => (q:ℤ) ∣ b j - r*(2:ℤ)^j.val) ?_ ?_ j
      · rw [btop, Fin.val_last]
        refine ⟨(d:ℤ)-r, ?_⟩
        dsimp only [k]
        rw [qeq]
        ring
      · intro i
        rw [blow]; exact cv_congr r (d:ℤ) (q:ℤ) i.val
    have hdelta : (q:ℤ) ∣ (∑ j, x j * b j) - r*(∑ j, x j * (2:ℤ)^j.val) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j hj
      have := dvd_mul_of_dvd_right (bcongr j) (x j)
      convert this using 1; ring
    have hd' := dvd_sub hdiv hdelta
    have hd : (q:ℤ) ∣ ∑ j, x j * (2:ℤ)^j.val :=
      iv_cancel d q hc _ (by change (q:ℤ) ∣ r*_; simpa only [sub_sub_cancel] using hd')
    rcases binary_classify x hx hd with hz | ⟨s, l, hs, ht, hl⟩
    · exact ⟨0, Or.inr (Or.inl rfl), by simp [hz], fun _ => hz⟩
    · let e : ℤ := s*(-1:ℤ)^l.val
      have hes : e=1 ∨ e=(-1) := by
        rcases hs with hs | hs <;> rcases neg_one_pow_eq_or ℤ l.val with h | h <;>
          simp [e,hs,h]
      refine ⟨e, hes.elim (fun h => Or.inr (Or.inr h)) Or.inl, ?_, by omega⟩
      change ∑ j, x j * b j = (q:ℤ)*(e*(d:ℤ))
      rw [Fin.sum_univ_castSucc]
      simp only [blow, btop, ht, hl]
      rw [shape_sum l s w]
      calc
        s*(w (l:ℕ) - ∑ j ∈ Finset.range l.val, w j)+s*(k-r)
            = s*((k-r)+w (l:ℕ)-∑ j ∈ Finset.range l.val, w j) := by ring
        _ = s*((-1)^l.val*k) := by rw [show (k-r)+w (l:ℕ)-∑ j ∈ Finset.range l.val, w j
          = (-1)^l.val*k from cv_gap r k l.val]
        _ = (q:ℤ)*(e*(d:ℤ)) := by dsimp [k,e]; ring

private def flipBlock {t : ℕ} {d : ℤ} (B : Block t d) : Block t (-d) where
  b := B.b
  small := by simpa only [abs_neg] using B.small
  decode := by
    intro x hx hd
    rcases B.decode x hx hd with ⟨e, he, hs, he0⟩
    refine ⟨-e, ?_, ?_, fun h => he0 (by omega)⟩
    · rcases he with h | h | h <;> simp [h, Ternary]
    · simpa only [neg_mul_neg] using hs

/-- One power-of-two-plus-one block with a ternary-valued carry. -/
noncomputable def mkBlock (t:ℕ) (d:ℤ) (hc : Nat.Coprime (modulus t) 6) : Block t d :=
  match d with
  | Int.ofNat n => mkBlockNat t n hc
  | Int.negSucc n => flipBlock (mkBlockNat t (n+1) hc)

end DistinctSum
