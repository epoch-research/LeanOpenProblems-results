import Submission.CoreAPI

/-! # Integral row elimination using dyadic levels -/

namespace E1
open Finset

/-- At the first surviving nonroot coordinate, the vanishing weighted sum
forces the coefficient to be even. -/
private theorem eliminate_two_dvd {H : ℕ} {G : Graph H} (S : System G)
    (w : Fin G.n → ℤ) (hdot : (∑ j, w j * S.c j.val) = 0)
    (i : Fin G.n) (hi : 0 < i.val)
    (hsmall : ∀ j : Fin G.n, 0 < j.val → j.val < i.val → w j = 0) :
    (2 : ℤ) ∣ w i := by
  have hrest : (2 : ℤ) ^ i.val ∣ ∑ j ∈ univ.erase i, w j * S.c j.val := by
    apply dvd_sum
    intro j hj
    by_cases hj0 : j.val = 0
    · rw [hj0]
      exact dvd_mul_of_dvd_right (S.root_dvd i i.isLt) _
    by_cases hlt : j.val < i.val
    · simp [hsmall j (Nat.pos_of_ne_zero hj0) hlt]
    have hne : j.val ≠ i.val := fun h => (mem_erase.mp hj).1 (Fin.ext h)
    obtain ⟨q, _, hq⟩ := S.level j j.isLt (Nat.pos_of_ne_zero hj0)
    rw [hq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  rw [← add_sum_erase univ (fun j : Fin G.n => w j * S.c j.val) (mem_univ i)] at hdot
  have hterm : (2 : ℤ) ^ i.val ∣ w i * S.c i.val := by
    rw [eq_neg_of_add_eq_zero_left hdot]
    exact dvd_neg.mpr hrest
  obtain ⟨q, hodd, hq⟩ := S.level i i.isLt hi
  have hp : (2 : ℤ) ^ i.val = 2 ^ (i.val - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hi]
  rw [hp, hq, mul_left_comm (w i) _ q, mul_dvd_mul_iff_left (by positivity)] at hterm
  rw [← even_iff_two_dvd] at hterm ⊢
  exact (Int.even_mul.mp hterm).resolve_right (Int.not_even_iff_odd.mpr hodd)

private theorem eliminate_sub_dot {n : ℕ} (w a : Fin n → ℤ) (t : ℤ) (c : ℕ → ℤ) :
    (∑ j, (w j - t * a j) * c j.val) =
      (∑ j, w j * c j.val) - t * ∑ j, a j * c j.val := by
  simp only [sub_mul, mul_assoc, sum_sub_distrib, mul_sum]

/-- Add the removed row back into a representation of the residual. -/
private theorem eliminate_restore {n : ℕ} (r : Fin n → Fin n → ℤ) (w : Fin n → ℤ)
    (i : Fin n) (t : ℤ)
    (h : ∃ z : Fin n → ℤ, ∀ j, w j - t * r i j = ∑ a, z a * r a j) :
    ∃ z : Fin n → ℤ, ∀ j, w j = ∑ a, z a * r a j := by
  obtain ⟨z, hz⟩ := h
  refine ⟨fun a => z a + if a = i then t else 0, fun j => ?_⟩
  simpa only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    using (sub_eq_iff_eq_add.mp (hz j))

/-- Eliminate the nonroot coordinates starting at `k`, keeping the weighted
sum exactly zero. When only the root remains, its nonzero weight finishes. -/
private theorem eliminate_zero {H : ℕ} (G : Graph H) (S : System G)
    (r : Fin G.n → Fin G.n → ℤ)
    (row : ∀ i, (∑ j, r i j * S.c j.val) = if i.val = 0 then (S.D : ℤ) else 0)
    (diag : ∀ i, i.val ≠ 0 → r i i = 2)
    (tri : ∀ i j, 0 < j.val → j.val < i.val → r i j = 0) (k : ℕ) :
    0 < k → ∀ w : Fin G.n → ℤ, (∑ j, w j * S.c j.val) = 0 →
      (∀ j : Fin G.n, 0 < j.val → j.val < k → w j = 0) →
      ∃ z : Fin G.n → ℤ, ∀ j, w j = ∑ i, z i * r i j := by
  induction k using (measure (fun k : ℕ => G.n - k)).wf.induction with
  | h k ih =>
    intro hk w hdot hsmall
    by_cases hkn : k < G.n
    · let i : Fin G.n := ⟨k, hkn⟩
      obtain ⟨t, ht⟩ := eliminate_two_dvd S w hdot i hk hsmall
      apply eliminate_restore r w i t
      apply ih (k + 1) (show G.n - (k + 1) < G.n - k by omega) (by omega)
        (fun j => w j - t * r i j)
      · rw [eliminate_sub_dot, hdot, row i, if_neg (show i.val ≠ 0 from hk.ne')]
        simp
      · intro j hj0 hjk
        by_cases hji : j = i
        · subst j
          rw [ht, diag i hk.ne']
          ring
        · have hne : j.val ≠ k := fun e => hji (Fin.ext e)
          have hlt : j.val < k := by omega
          simp [hsmall j hj0 hlt, tri i j hj0 hlt]
    · let o : Fin G.n := ⟨0, G.hn⟩
      have hoff (j : Fin G.n) (hj : j ≠ o) : w j = 0 := by
        have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
        exact hsmall j (Nat.pos_of_ne_zero hj0) (lt_of_lt_of_le j.isLt (le_of_not_gt hkn))
      rw [sum_eq_single o (fun j _ hj => by simp [hoff j hj]) (by simp)] at hdot
      have ho : w o = 0 := (mul_eq_zero.mp hdot).resolve_right S.root_ne
      refine ⟨fun _ => 0, fun j => ?_⟩
      by_cases hj : j = o
      · simp [hj, ho]
      · simp [hoff j hj]

/-- A vector whose weighted sum is a multiple of `D` is an integral
linear combination of the given rows. -/
theorem eliminate {H : ℕ} (G : Graph H) (S : System G)
    (r : Fin G.n → Fin G.n → ℤ)
    (row : ∀ i, (∑ j, r i j * S.c j.val) = if i.val = 0 then (S.D : ℤ) else 0)
    (diag : ∀ i, i.val ≠ 0 → r i i = 2)
    (tri : ∀ i j, 0 < j.val → j.val < i.val → r i j = 0)
    (v : Fin G.n → ℤ) (dvd : (S.D : ℤ) ∣ ∑ j, v j * S.c j.val) :
    ∃ z : Fin G.n → ℤ, ∀ j, v j = ∑ i, z i * r i j := by
  obtain ⟨t, ht⟩ := dvd
  let o : Fin G.n := ⟨0, G.hn⟩
  apply eliminate_restore r v o t
  apply eliminate_zero G S r row diag tri 1 Nat.zero_lt_one (fun j => v j - t * r o j)
  · rw [eliminate_sub_dot, ht, row o, if_pos (show o.val = 0 from rfl)]
    ring
  · intro j hj0 hj1
    omega

end E1
