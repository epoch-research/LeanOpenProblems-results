import FormalConjecturesUtil

/-! Bounded signed radix words, and proportionality of carry increments along equal-label pairs. -/

namespace E138

open scoped BigOperators

theorem balanced_zero (m R H : ℕ) (hR : 2*H < R) (v : Fin m → ℤ)
    (hv : ∀ i, |v i| ≤ (H : ℤ)) (hs : ∑ i, (R:ℤ)^i.val * v i = 0) : ∀ i, v i = 0 := by
  have hHR : (H:ℤ) < (R:ℤ) := by exact_mod_cast (show H < R by omega)
  have hRn : (R:ℤ) ≠ 0 := by omega
  induction m with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    let z := ∑ j : Fin m, (R:ℤ)^j.val * v j.succ
    have h : v 0 + (R:ℤ)*z = 0 := by
      rw [Fin.sum_univ_succ] at hs
      simpa [z, Finset.mul_sum, Fin.val_succ, pow_succ, mul_left_comm, mul_assoc, mul_comm] using hs
    have hz : v 0 = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := (R:ℤ))
      · refine ⟨-z, ?_⟩
        linear_combination h
      · exact lt_of_le_of_lt (hv _) hHR
    have hz' : z = 0 := (mul_eq_zero.mp (show (R:ℤ)*z=0 by simpa [hz] using h)).resolve_left hRn
    exact Fin.cases hz (ih (fun j => v j.succ) (fun j => hv _) hz')

theorem carry_proportional {k m R B : ℕ} (w : Fin k → ℕ) (C : Fin m → Fin k → ℕ) (D a : ℤ)
    (hR : 8*k^2+1=R) (hB : R < B) (hc : ∀ i t, C i t ≤ k)
    (hw : ∀ t, (w t : ℤ) = a + (t.val:ℤ)*D + ((R:ℤ)-B)*∑ i,(R:ℤ)^i.val*C i t)
    {t u r s : Fin k} (h1 : w t = w u) (h2 : w r = w s) : ∀ i,
    ((s.val:ℤ)-r.val)*((C i u:ℤ)-C i t) = ((u.val:ℤ)-t.val)*((C i s:ℤ)-C i r) := by
  let U (x : Fin k) := ∑ i, (R:ℤ)^i.val*(C i x:ℤ)
  let v (i : Fin m) := ((s.val:ℤ)-r.val)*((C i u:ℤ)-C i t) - ((u.val:ℤ)-t.val)*((C i s:ℤ)-C i r)
  have aux {x y : Fin k} (e : w x=w y) :
      ((R:ℤ)-B)*(U y-U x) = -((y.val:ℤ)-x.val)*D := by
    have h : (w y : ℤ) = w x := by rw [e]
    rw [hw y, hw x] at h
    dsimp [U]
    linear_combination h
  have he : ∑ i, (R:ℤ)^i.val*v i = ((s.val:ℤ)-r.val)*(U u-U t) - ((u.val:ℤ)-t.val)*(U s-U r) := by
    simp [v, U, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm]
  have hsum : ∑ i, (R:ℤ)^i.val*v i = 0 := by
    have h : ((R:ℤ)-B)*(∑ i,(R:ℤ)^i.val*v i) = 0 := by
      rw [he]
      linear_combination ((s.val:ℤ)-r.val)*aux h1 - ((u.val:ℤ)-t.val)*aux h2
    exact (mul_eq_zero.mp h).resolve_left (by exact sub_ne_zero.mpr (by exact_mod_cast ne_of_lt hB))
  have hval (x y : Fin k) : |(x.val:ℤ)-y.val| ≤ k := by
    rw [abs_le]; have := x.isLt; have := y.isLt; omega
  have hC (i : Fin m) (x y : Fin k) : |(C i x:ℤ)-C i y| ≤ k := by
    rw [abs_le]; have := hc i x; have := hc i y; omega
  have hbound (i : Fin m) : |v i| ≤ (↑(2*k^2 : ℕ):ℤ) := by
    dsimp [v]
    rw [sub_eq_add_neg _ (_ * _)]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ (k:ℤ)*k + (k:ℤ)*k := by
        rw [abs_neg, abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hval s r) (hC i u t) (abs_nonneg _) (by positivity))
          (mul_le_mul (hval u t) (hC i s r) (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hv := balanced_zero m R (2*k^2) (by omega) v hbound hsum
  intro i
  exact sub_eq_zero.mp (hv i)

end E138
