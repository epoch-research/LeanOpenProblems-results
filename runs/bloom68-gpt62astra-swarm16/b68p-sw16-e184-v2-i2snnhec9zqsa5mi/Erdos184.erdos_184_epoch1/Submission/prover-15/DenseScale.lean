import FormalConjecturesUtil

/-! # Power scales for dense-patch estimates

Every sufficiently large cardinal lies between two consecutive integer powers of a
common large parameter. The `scale_bound r` tactic compares elementary nonnegative
polynomials by certified monomial bounds. -/
namespace Erdos184.DenseScale

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

theorem exists_scale (p cutoff : ℕ) (hp : p ≠ 0) (n : ℕ)
    (hn : (max cutoff (2 ^ p)) ^ p ≤ n) :
    ∃ r : ℕ, cutoff ≤ r ∧ r ^ p ≤ n ∧ n ≤ r ^ (p + 1) := by
  let r := Nat.nthRoot p n
  have hm : max cutoff (2 ^ p) ≤ r := (Nat.le_nthRoot_iff hp).2 hn
  have h2 := (le_max_right cutoff (2 ^ p)).trans hm
  have hr : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) h2
  refine ⟨r, (le_max_left _ _).trans hm, Nat.pow_nthRoot_le (.inl hp), ?_⟩
  calc
    n ≤ (r + 1) ^ p := (Nat.lt_pow_nthRoot_add_one hp n).le
    _ ≤ (2 * r) ^ p := Nat.pow_le_pow_left (by omega) p
    _ = 2 ^ p * r ^ p := mul_pow _ _ _
    _ ≤ r * r ^ p := Nat.mul_le_mul_right _ h2
    _ = r ^ (p + 1) := (pow_succ' _ _).symm

theorem eventually_scale (cutoff : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ r : ℕ, cutoff ≤ r ∧ r ^ 1000 ≤ n ∧ n ≤ r ^ 1001 :=
  ⟨_, exists_scale 1000 cutoff (by decide)⟩

theorem degree_lower {r n d : ℕ} (lo : r ^ 1000 ≤ n) (hd : n ^ 999 ≤ d ^ 1000) :
    r ^ 999 ≤ d := by
  apply (Nat.pow_le_pow_iff_left (n := 1000) (by decide)).mp
  calc
    (r ^ 999) ^ 1000 = (r ^ 1000) ^ 999 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ n ^ 999 := Nat.pow_le_pow_left lo _
    _ ≤ d ^ 1000 := hd

class Upper (r x : ℕ) (c k : outParam ℕ) : Prop where
  le_pow : 0 < r → x ≤ c * r ^ k

class Lower (r x : ℕ) (c k : outParam ℕ) : Prop where
  pow_le : 0 < r → c * r ^ k ≤ x

instance (priority := 2000) upperBase (r : ℕ) : Upper r r 1 1 := ⟨by simp⟩
instance (priority := 2000) lowerBase (r : ℕ) : Lower r r 1 1 := ⟨by simp⟩
instance (priority := 50) upperConst (r x : ℕ) : Upper r x x 0 := ⟨by simp⟩
instance (priority := 50) lowerConst (r x : ℕ) : Lower r x x 0 := ⟨by simp⟩

instance upperAdd {r x y a b c d : ℕ} [hx : Upper r x c a] [hy : Upper r y d b] :
    Upper r (x + y) (c + d) (max a b) := ⟨fun hr => calc
  x + y ≤ c * r ^ a + d * r ^ b := Nat.add_le_add (hx.le_pow hr) (hy.le_pow hr)
  _ ≤ c * r ^ max a b + d * r ^ max a b := Nat.add_le_add
    (Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right hr (le_max_left _ _))
    (Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right hr (le_max_right _ _))
  _ = _ := (Nat.add_mul _ _ _).symm⟩

instance lowerAdd {r x y a b c d : ℕ} [hx : Lower r x c a] [hy : Lower r y d b] :
    Lower r (x + y) (if a < b then d else if b < a then c else c + d) (max a b) where
  pow_le hr := by
    by_cases hl : a < b
    · simpa [hl, max_eq_right hl.le] using (hy.pow_le hr).trans (Nat.le_add_left _ _)
    by_cases hl' : b < a
    · simpa [hl, hl', max_eq_left hl'.le] using (hx.pow_le hr).trans (Nat.le_add_right _ _)
    obtain rfl : a = b := by omega
    simpa [Nat.add_mul] using Nat.add_le_add (hx.pow_le hr) (hy.pow_le hr)

instance upperMul {r x y a b c d : ℕ} [hx : Upper r x c a] [hy : Upper r y d b] :
    Upper r (x * y) (c * d) (a + b) := ⟨fun hr => by
  simpa [pow_add, mul_mul_mul_comm] using Nat.mul_le_mul (hx.le_pow hr) (hy.le_pow hr)⟩

instance lowerMul {r x y a b c d : ℕ} [hx : Lower r x c a] [hy : Lower r y d b] :
    Lower r (x * y) (c * d) (a + b) := ⟨fun hr => by
  simpa [pow_add, mul_mul_mul_comm] using Nat.mul_le_mul (hx.pow_le hr) (hy.pow_le hr)⟩

instance upperPow {r x a c : ℕ} [hx : Upper r x c a] (p : ℕ) :
    Upper r (x ^ p) (c ^ p) (a * p) := ⟨fun hr => by
  simpa only [mul_pow, ←pow_mul] using Nat.pow_le_pow_left (hx.le_pow hr) p⟩

instance lowerPow {r x a c : ℕ} [hx : Lower r x c a] (p : ℕ) :
    Lower r (x ^ p) (c ^ p) (a * p) := ⟨fun hr => by
  simpa only [mul_pow, ←pow_mul] using Nat.pow_le_pow_left (hx.pow_le hr) p⟩

instance upperChoose {r x a c : ℕ} [hx : Upper r x c a] (p : ℕ) :
    Upper r (Nat.choose x p) (c ^ p) (a * p) := ⟨fun hr => by
  refine (Nat.choose_le_pow _ _).trans ?_
  simpa only [mul_pow, ←pow_mul] using Nat.pow_le_pow_left (hx.le_pow hr) p⟩

instance upperSub {r x y c k : ℕ} [hx : Upper r x c k] :
    Upper r (x - y) c k := ⟨fun hr => (Nat.sub_le _ _).trans (hx.le_pow hr)⟩

instance upperDiv {r x y a b c d : ℕ} [hx : Upper r x c a] [hy : Lower r y d b] :
    Upper r (x / y) c (if d = 0 then a else a - b) where
  le_pow hr := by
    by_cases hd : d = 0
    · simpa [hd] using (Nat.div_le_self x y).trans (hx.le_pow hr)
    simp only [hd, ↓reduceIte]
    have hy' : r ^ b ≤ y := (Nat.le_mul_of_pos_left (r ^ b) (Nat.pos_of_ne_zero hd)).trans (hy.pow_le hr)
    apply Nat.div_le_of_le_mul
    calc x ≤ c * r ^ a := hx.le_pow hr
         _ ≤ c * r ^ (b + (a - b)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr (by omega))
         _ = r ^ b * (c * r ^ (a - b)) := by rw [pow_add]; ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ hy'

theorem upperOfLe {r x k : ℕ} (h : x ≤ r ^ k) : Upper r x 1 k := ⟨fun _ => by simpa using h⟩
theorem lowerOfLe {r x k : ℕ} (h : r ^ k ≤ x) : Lower r x 1 k := ⟨fun _ => by simpa using h⟩

private theorem compare_core {r x y a b c d : ℕ} [hx : Upper r x c a] [hy : Lower r y d b]
    (hr : 0 < r) (h : c * r ^ a ≤ d * r ^ b) : x ≤ y :=
  (hx.le_pow hr).trans (h.trans (hy.pow_le hr))

private theorem strict_core {r x y a b c d : ℕ} [hx : Upper r x c a] [hy : Lower r y d b]
    (hr : 0 < r) (h : c * r ^ a < d * r ^ b) : x < y :=
  lt_of_le_of_lt (hx.le_pow hr) (lt_of_lt_of_le h (hy.pow_le hr))

private theorem lt_by_degree {r a b c d : ℕ} (hr : 0 < r) (hab : a < b) (hc : c < r) (hd : 1 ≤ d) :
    c * r ^ a < d * r ^ b := calc
  c * r ^ a < r * r ^ a := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hr)
  _ = r ^ (a + 1) := (pow_succ' _ _).symm
  _ ≤ r ^ b := Nat.pow_le_pow_right hr hab
  _ ≤ d * r ^ b := by simpa using Nat.mul_le_mul_right (r ^ b) hd

private theorem lt_by_coeff {r a b c d : ℕ} (hr : 0 < r) (hab : a ≤ b) (hc : c < d) :
    c * r ^ a < d * r ^ b :=
  lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos hr))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr hab))

private theorem le_by_coeff {r a b c d : ℕ} (hr : 0 < r) (hab : a ≤ b) (hc : c ≤ d) :
    c * r ^ a ≤ d * r ^ b := Nat.mul_le_mul hc (Nat.pow_le_pow_right hr hab)

private theorem exp_core {r x y a c : ℕ} [hx : Upper r x c a]
    (hr : 0 < r) (h : c + r * a < y) : x < 2 ^ y := by
  refine lt_of_le_of_lt (hx.le_pow hr) ?_
  calc
    c * r ^ a ≤ 2 ^ c * (2 ^ r) ^ a := Nat.mul_le_mul
      (Nat.lt_pow_self (by decide : 1 < 2)).le
      (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _)
    _ = 2 ^ (c + r * a) := by rw [← pow_mul, ← pow_add]
    _ < 2 ^ y := Nat.pow_lt_pow_right (by decide) h

/-- Compare polynomials using specified local bounds on their atoms.
E.g. with `hr : 1000000 ≤ r`, `lo : r^1000 ≤ n`, `hi : n ≤ r^1001`, use
`let _ := lowerOfLe lo; let _ := upperOfLe hi; scale_bound r`. -/
macro "scale_bound " r:term:arg : tactic => `(tactic|
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 8192 in
  first
  | refine strict_core (r := $r) (by first | assumption | omega | positivity) ?_
    first | exact lt_by_degree (by omega) (by decide) (by omega) (by decide)
          | exact lt_by_coeff (by omega) (by decide) (by first | decide | omega)
  | refine compare_core (r := $r) (by first | assumption | omega | positivity) ?_
    first | exact le_of_lt (lt_by_degree (by omega) (by decide) (by omega) (by decide))
          | exact le_by_coeff (by omega) (by decide) (by first | decide | omega))

macro "scale_exp " r:term:arg : tactic => `(tactic|
  set_option maxRecDepth 8192 in
  set_option exponentiation.threshold 8192 in
  (apply exp_core (r := $r) (by omega); scale_bound $r))

end Erdos184.DenseScale
