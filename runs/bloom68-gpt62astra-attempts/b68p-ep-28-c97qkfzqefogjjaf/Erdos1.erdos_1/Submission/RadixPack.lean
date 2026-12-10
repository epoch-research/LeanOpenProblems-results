import Submission.Core

/-! # Packing bounded digits and choosing a buffer -/

namespace DSS.Radix

/-- Pack the digits in order, least significant first, with `c` above all of them.
This is defined even on digit vectors which are not reduced. -/
def pack : {r : ℕ} → (Fin r → ℕ) → (Fin r → ℕ) → ℕ → ℕ
  | 0, _, _, c => c
  | r + 1, B, d, c => d 0 + B 0 * pack (r := r) (fun j => B j.succ) (fun j => d j.succ) c

theorem pack_add {r : ℕ} (B d e : Fin r → ℕ) (c k : ℕ) :
    pack B (fun j => d j + e j) (c + k) = pack B d c + pack B e k := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [pack, ih, Nat.mul_add]
    omega

@[simp] theorem pack_zero {r : ℕ} (B : Fin r → ℕ) : pack B (fun _ => 0) 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [pack, ih]

theorem pack_lt {r : ℕ} (B d : Fin r → ℕ) (c : ℕ) (hd : ∀ j, d j < B j) :
    pack B d c < (c + 1) * ∏ j, B j := by
  induction r with
  | zero => simp [pack]
  | succ r ih =>
    let T := pack (fun j : Fin r => B j.succ) (fun j => d j.succ) c
    have ht : T + 1 ≤ (c + 1) * ∏ j : Fin r, B j.succ :=
      ih _ _ (fun j => hd j.succ)
    rw [pack, Fin.prod_univ_succ]
    calc
      d 0 + B 0 * T < B 0 + B 0 * T := Nat.add_lt_add_right (hd 0) _
      _ = B 0 * (T + 1) := by ring
      _ ≤ B 0 * ((c + 1) * ∏ j : Fin r, B j.succ) := Nat.mul_le_mul_left _ ht
      _ = _ := by ring

theorem pack_inj {r : ℕ} (B d e : Fin r → ℕ) {c k : ℕ}
    (hd : ∀ j, d j < B j) (he : ∀ j, e j < B j)
    (h : pack B d c = pack B e k) : d = e ∧ c = k := by
  induction r with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ r ih =>
    rw [pack, pack] at h
    have h₀ : d 0 = e 0 := by
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0), Nat.mod_eq_of_lt (he 0)]
        using congrArg (fun z => z % B 0) h
    rw [h₀] at h
    have ht := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (hd 0)) (Nat.add_left_cancel h)
    obtain ⟨htd, hc⟩ := ih _ _ _ (fun j => hd j.succ) (fun j => he j.succ) ht
    exact ⟨funext (Fin.forall_fin_succ.mpr ⟨h₀, congrFun htd⟩), hc⟩

/-- The lower-degree terms in the expansion are bounded by a constant times `x ^ r`. -/
private theorem shift_bound (q r : ℕ) :
    ∃ C : ℕ, ∀ x : ℕ, 1 ≤ x → (x + q) ^ (r + 1) ≤ x ^ (r + 1) + C * x ^ r := by
  induction r with
  | zero => exact ⟨q, by simp⟩
  | succ r ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨q + C + C * q, fun x hx => ?_⟩
    have hpow : x ^ r ≤ x ^ (r + 1) := by
      simpa only [pow_succ, mul_one] using Nat.mul_le_mul_left (x ^ r) hx
    calc
      (x + q) ^ (r + 1 + 1) = (x + q) ^ (r + 1) * (x + q) := pow_succ _ _
      _ ≤ (x ^ (r + 1) + C * x ^ r) * (x + q) := Nat.mul_le_mul_right _ (hC x hx)
      _ = x ^ (r + 1 + 1) + (q + C) * x ^ (r + 1) + C * q * x ^ r := by ring
      _ ≤ x ^ (r + 1 + 1) + (q + C) * x ^ (r + 1) + C * q * x ^ (r + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hpow) _
      _ = _ := by ring

theorem exists_buffer (q r : ℕ) : ∃ b : ℕ, (2 ^ b + q) ^ r ≤ 2 * (2 ^ b) ^ r := by
  cases r with
  | zero => exact ⟨0, by simp⟩
  | succ r =>
    obtain ⟨C, hC⟩ := shift_bound q r
    refine ⟨C, (hC (2 ^ C) (Nat.succ_le_of_lt (by positivity))).trans ?_⟩
    calc
      (2 ^ C) ^ (r + 1) + C * (2 ^ C) ^ r ≤
          (2 ^ C) ^ (r + 1) + 2 ^ C * (2 ^ C) ^ r := by
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := C)).le) _
      _ = _ := by ring

end DSS.Radix
