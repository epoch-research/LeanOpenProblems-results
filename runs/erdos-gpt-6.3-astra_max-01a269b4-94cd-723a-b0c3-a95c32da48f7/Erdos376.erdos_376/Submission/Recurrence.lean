import Submission.Digits

/-! # Simultaneously comparable powers by discretizing mantissas -/

namespace Erdos376

/-- Ratios agree within a factor of `(M+1)/M` (when `M` is positive). -/
def Near (M x y : ℕ) : Prop := M*x < (M+1)*y ∧ M*y < (M+1)*x

namespace Near

variable {M L x y z : ℕ}

theorem symm (h : Near M x y) : Near M y x := ⟨h.2, h.1⟩

theorem refl (M : ℕ) (hx : 0 < x) : Near M x x := by
  unfold Near
  constructor <;> nlinarith

theorem pos (h : Near M x y) : 0 < x := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt h.2)

theorem weaken (h : Near M x y) (hle : L ≤ M) : Near L x y := by
  have aux (u v : ℕ) (hv : 0 < v) (g : M*u < (M+1)*v) : L*u < (L+1)*v := by
    rcases le_total u v with e|e
    · exact (Nat.mul_le_mul_left _ e).trans_lt (refl L hv).1
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le e
    nlinarith [Nat.mul_le_mul_right w hle]
  exact ⟨aux _ _ h.symm.pos h.1, aux _ _ h.pos h.2⟩

theorem trans (h : Near (3*M) x y) (h' : Near (3*M) y z) : Near M x z := by
  have aux (a b c : ℕ) (hc : 0 < c)
      (g : 3*M*a < (3*M+1)*b) (g' : 3*M*b < (3*M+1)*c) : M*a < (M+1)*c := by
    by_cases h0 : M = 0
    · simp [h0,hc]
    by_cases hbc : b ≤ 2*c
    · nlinarith
    nlinarith [Nat.mul_le_mul_left M (show 2*c ≤ b by omega), Nat.mul_le_mul_right c (show 1 ≤ M by omega)]
  exact ⟨aux _ _ _ h'.symm.pos h.1 h'.1, aux _ _ _ h.pos h'.2 h.2⟩

end Near

private def mantissa (M x p : ℕ) (hp : 1 < p) (_hx : 0 < x) (hM : 0 < M) : Fin (M*p) :=
  ⟨M*x / p ^ Nat.log p x, by
    apply (Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < p) _)).mpr
    rw [mul_assoc, ← pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self hp x) hM⟩

private theorem mantissa_aux {M x y p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hy : q ≤ y) (he : M*x / p = M*y / q) :
    M*(x*q) < (M+1)*(y*p) := by
  have e := Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ (M*x) hp) hq
  rw [he] at e
  have f := Nat.mul_le_mul_left p (Nat.mul_div_le (M*y) q)
  nlinarith [Nat.mul_le_mul_left p hy]

private theorem power_near {M p x y : ℕ} (hp : 1 < p)
    (hx : 0 < x) (hy : 0 < y) (hM : 0 < M) (hle : x ≤ y)
    (he : mantissa M x p hp hx hM = mantissa M y p hp hy hM)
    {d : ℕ} (hd : d*x = y) :
    Near M d (p^(Nat.log p y - Nat.log p x)) := by
  have hpx := pow_pos (by omega : 0 < p) (Nat.log p x)
  have hpy := pow_pos (by omega : 0 < p) (Nat.log p y)
  have hi := Nat.pow_log_le_self p hx.ne'
  have hj := Nat.pow_log_le_self p hy.ne'
  have lhs := mantissa_aux hpy hpx hi (congrArg Fin.val he.symm)
  have rhs := mantissa_aux hpx hpy hj (congrArg Fin.val he)
  have hw := Nat.pow_sub_mul_pow p (Nat.log_mono_right (b := p) hle)
  have ht := Nat.mul_pos hx hpx
  constructor <;> apply (Nat.mul_lt_mul_right ht).mp
  · calc
      _ = M*(y*p^Nat.log p x) := by rw [← hd]; ring
      _ < (M+1)*(x*p^Nat.log p y) := lhs
      _ = _ := by rw [← hw]; ring
  · calc
      _ = M*(x*p^Nat.log p y) := by rw [← hw]; ring
      _ < (M+1)*(y*p^Nat.log p x) := rhs
      _ = _ := by rw [← hd]; ring

/-- Powers of three, five, and seven can be simultaneously close to one another
at arbitrarily large scales. This uses only the finite pigeonhole principle. -/
theorem close_powers (N M : ℕ) (hM : 0 < M) :
    ∃ a b c : ℕ, N < 3^a ∧ Near M (3^a) (5^b) ∧ Near M (3^a) (7^c) ∧
      Near M (5^b) (7^c) := by
  let k (i : ℕ) := (N+1)*i
  let X (i : ℕ) := 3^k i
  have hx (i : ℕ) : 0 < X i := pow_pos (by decide) _
  let f (i : ℕ) := (mantissa (3*M) (X i) 5 (by decide) (hx i) (by omega),
    mantissa (3*M) (X i) 7 (by decide) (hx i) (by omega))
  obtain ⟨i,j,hij,he⟩ : ∃ i j, i < j ∧ f i = f j := by
    obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases hij.lt_or_gt with h|h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  have hk : k i + (N+1) ≤ k j := by
    simpa only [k, mul_add, mul_one] using Nat.mul_le_mul_left (N+1) (show i+1 ≤ j from hij)
  have hle : X i ≤ X j := Nat.pow_le_pow_right (by decide) (show k i ≤ k j by omega)
  have hd : 3^(k j - k i) * X i = X j := Nat.pow_sub_mul_pow _ (by omega)
  have h5 := power_near (p := 5) (M := 3*M) (by decide) (hx i) (hx j) (by omega) hle
    (congrArg Prod.fst he) hd
  have h7 := power_near (p := 7) (M := 3*M) (by decide) (hx i) (hx j) (by omega) hle
    (congrArg Prod.snd he) hd
  exact ⟨_, _, _, lt_trans (show N < k j - k i by omega) (Nat.lt_pow_self (by decide)),
    h5.weaken (by omega), h7.weaken (by omega), Near.trans h5.symm h7⟩

end Erdos376
