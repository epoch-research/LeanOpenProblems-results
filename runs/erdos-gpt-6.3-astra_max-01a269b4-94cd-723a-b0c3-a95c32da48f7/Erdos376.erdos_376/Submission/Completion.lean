import Submission.Digits

/-! # Two-base completion of low-digit words -/

namespace Erdos376

theorem low_append {p a x y : ℕ} (hp : 0 < p) (hx : Low p x)
    (hy : Low p y) (hya : y < p ^ a) : Low p (y + p ^ a * x) := by
  intro i
  rcases lt_or_ge i a with h|h
  · obtain ⟨k, hk⟩ := Nat.pow_dvd_pow p (show i+1 ≤ a from h)
    rw [hk, pow_succ, mul_assoc, mul_assoc, Nat.add_mul_div_left _ _ (pow_pos hp i),
      Nat.add_mul_mod_self_left]
    exact hy i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos hp a),
      Nat.div_eq_of_lt hya, zero_add]
    exact hx j

theorem low_single {p d : ℕ} (h : 2*d < p) : Low p d := by
  intro i
  have := Nat.mod_le (d / p ^ i) p
  have := Nat.div_le_self d (p ^ i)
  omega

theorem Low.lt_half {p a n : ℕ} (hn : Low p n) (ha : n < p ^ a) :
    2*n < p ^ a := by
  simpa only [Nat.mod_eq_of_lt ha] using (low_iff_mod n).mp hn a

/-- Completion property for tails of lengths `a,b`. Intersect two integer hulls,
and get an equality by using admissible tails, not merely arbitrary points. -/
def Fills (p q a b : ℕ) : Prop :=
  ∀ t s : ℕ, 2*s < 2*t + p^a → 2*t < 2*s + q^b →
    ∃ x y : ℕ, x < p^a ∧ y < q^b ∧ Low p x ∧ Low q y ∧ x + t = y + s

theorem Fills.swap {p q a b : ℕ} (h : Fills p q a b) : Fills q p b a := by
  intro s t hs ht
  obtain ⟨x,y,hx,hy,hp,hq,e⟩ := h t s ht hs
  exact ⟨y,x,hy,hx,hq,hp,e.symm⟩

private theorem select_digit {p w z t s : ℕ} (hp : Odd p) (ho : Odd w) (hw : 0 < w) (hwz : w ≤ z)
    (h : 2*s < 2*t + w*p) (h' : 2*t < 2*s + z) :
    ∃ d : ℕ, 2*d < p ∧ 2*s < 2*(t + w*d) + w ∧ 2*(t + w*d) < 2*s + z := by
  obtain ⟨k,hk⟩ := hp
  let m := 2*s + z - (2*t + 1)
  let d := min k (m / (2*w))
  have hd : d ≤ k := min_le_left _ _
  have hdm : d * (2*w) ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < 2*w)).mp
    (min_le_right _ _)
  have em : m + (2*t + 1) = 2*s + z := by omega
  refine ⟨d, by omega, ?_, ?_⟩
  · rcases hd.eq_or_lt with hdk|hdk
    · rw [hdk]
      nlinarith
    · have hd' : d = m / (2*w) := by omega
      have he : m < 2*w * (d + 1) := by
        rw [hd']
        exact Nat.lt_mul_div_succ _ (by omega)
      obtain ⟨l,hl⟩ := ho
      have : 2*s ≤ 2*(t + w*d) + w := by nlinarith
      omega
  · nlinarith

theorem Fills.step {p q a b : ℕ} (f : Fills p q a b) (hp : Odd p)
    (hwz : p^a ≤ q^b) : Fills p q (a+1) b := by
  have ppos : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  intro t s h h'
  rw [pow_succ] at h
  obtain ⟨d,hd,e,e'⟩ := select_digit hp hp.pow (pow_pos ppos a) hwz h h'
  obtain ⟨x,y,hx,hy,hxp,hyq,hxy⟩ := f _ _ e e'
  refine ⟨x + p^a*d, y, ?_, hy, low_append ppos (low_single hd) hxp hx, hyq, by linarith⟩
  rw [pow_succ]
  nlinarith [Nat.mul_le_mul_left (p^a) (by omega : d + 1 ≤ p)]

/-- Two bases fill their difference interval at any common cutting scale.
No assumption of primality or multiplicative independence is necessary. -/
theorem fills_of_comparable {p q a b : ℕ} (hp : Odd p) (hq : Odd q)
    (h : p^a ≤ p*q^b) (h' : q^b ≤ q*p^a) : Fills p q a b := by
  have ppos : 0 < p := by obtain ⟨k,hk⟩ := hp; omega
  have qpos : 0 < q := by obtain ⟨k,hk⟩ := hq; omega
  have left : ∀ i, i + 1 = a → q^b ≤ q*p^i → Fills p q a b := by
    intro i hi hu
    subst a
    rw [pow_succ'] at h
    have he := Nat.le_of_mul_le_mul_left h ppos
    have e := fills_of_comparable hp hq
      (he.trans (Nat.le_mul_of_pos_left _ ppos)) hu
    exact e.step hp he
  have right : ∀ j, j + 1 = b → p^a ≤ p*q^j → Fills p q a b := by
    intro j hj hu
    subst b
    rw [pow_succ'] at h'
    have he := Nat.le_of_mul_le_mul_left h' qpos
    have e := fills_of_comparable hp hq hu
      (he.trans (Nat.le_mul_of_pos_left _ qpos))
    exact (e.swap.step hq he).swap
  cases a with
  | zero =>
    cases b with
    | zero =>
      intro t s ht hs
      simp only [pow_zero] at ht hs ⊢
      exact ⟨0,0,by decide,by decide,low_single (by omega),low_single (by omega),by omega⟩
    | succ j =>
      apply right j rfl
      rw [pow_zero]
      exact Nat.mul_pos ppos (pow_pos qpos j)
  | succ i =>
    cases b with
    | zero =>
      apply left i rfl
      rw [pow_zero]
      exact Nat.mul_pos qpos (pow_pos ppos i)
    | succ j =>
      rcases le_total (p^i) (q^j) with hle|hle
      · apply right j rfl
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ hle
      · apply left i rfl
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ hle
termination_by a + b

end Erdos376
