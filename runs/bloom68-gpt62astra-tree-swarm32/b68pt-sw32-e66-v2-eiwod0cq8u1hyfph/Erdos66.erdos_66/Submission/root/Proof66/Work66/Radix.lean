import Submission.Proof66.Work66.Model

/-! Base expansion for `E66.Layout`, including ordinary integer sum carries. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66
namespace Radix

/-- The carry from the `mod m` suffix in adding `a+b`. -/
def carry (m a b : ℕ) := if m ≤ a % m + b % m then 1 else 0

theorem carry_le_one (m a b : ℕ) : carry m a b ≤ 1 := by simp [carry]; split <;> omega

theorem add_div {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    (a+b)/m = a/m + b/m + carry m a b := Nat.add_div hm

/-- Exact column addition formula for THE ordinary (not group) digits of `a+b`. -/
theorem digit_sum {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (a b : ℕ) :
    a/m%q + b/m%q + carry m a b = (a+b)/m%q + q*carry (m*q) a b := by
  have e (z : ℕ) : z/m%q + q * (z/(m*q)) = z/m := by
    rw [← Nat.div_div_eq_div_mul z m q, Nat.mod_add_div]
  nlinarith only [e a, e b, e (a+b), add_div hm a b,
    congrArg (q * ·) (add_div (Nat.mul_pos hm hq) a b)]

/-- At a common target, a pinned suffix on one side pins both suffixes. -/
theorem same_low {a b a' b' m : ℕ} (hn : a+b = a'+b') (h : b%m = b'%m) : a%m = a'%m :=
  Nat.ModEq.add_right_cancel (n := m) h (show a+b ≡ a'+b' [MOD m] from hn ▸ Nat.ModEq.rfl)

/-- The same pin and target also fix the outgoing bit at this boundary. -/
theorem same_carry {a b a' b' m : ℕ} (hn : a+b = a'+b') (h : b%m = b'%m) :
    carry m a b = carry m a' b' := by simp only [carry, h, same_low hn h]

/-- Guard observations on both sides determine both carries at a guard
column, without any exceptional boundary values. -/
theorem bits_of_column {u v w s c₁ c₂ d₁ d₂ : ℕ} (hs : 1 < s)
    (hc : c₁ ≤ 1) (hc' : c₂ ≤ 1) (hd : d₁ ≤ 1) (hd' : d₂ ≤ 1)
    (h1 : u+v+c₁ = w+s*d₁) (h2 : u+v+c₂ = w+s*d₂) : c₁ = c₂ ∧ d₁ = d₂ := by
  interval_cases c₁ <;> interval_cases c₂ <;> interval_cases d₁ <;> interval_cases d₂ <;> simp_all <;> omega

end Radix

namespace Layout

def span (L : Layout) (i j : ℕ) := ∏ k ∈ Ico i j, (L.slot k).size

def blk (L : Layout) (i j a : ℕ) := a / L.M i % L.span i j

@[simp] theorem span_self (L : Layout) (i : ℕ) : L.span i i = 1 := by simp [span]
@[simp] theorem radix_M_zero (L : Layout) : L.M 0 = 1 := by simp [M]
theorem span_pos (L : Layout) (i j : ℕ) : 0 < L.span i j :=
  prod_pos fun k _ => Nat.zero_lt_one.trans ((L.slot k).size_gt_one)

@[simp] theorem span_succ_top (L : Layout) {i j : ℕ} (h : i ≤ j) :
    L.span i (j+1) = L.span i j * (L.slot j).size := prod_Ico_succ_top h _

theorem span_mul_span (L : Layout) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    L.span i j * L.span j k = L.span i k := prod_Ico_consecutive _ h h'

theorem M_mul_span (L : Layout) {i j : ℕ} (h : i ≤ j) : L.M i * L.span i j = L.M j :=
  prod_range_mul_prod_Ico _ h

theorem radix_M_dvd (L : Layout) {i j : ℕ} (h : i ≤ j) : L.M i ∣ L.M j :=
  ⟨_, (L.M_mul_span h).symm⟩

@[simp] theorem radix_M_succ (L : Layout) (i : ℕ) : L.M (i+1) = L.M i * (L.slot i).size :=
  prod_range_succ _ _

@[simp] theorem blk_self (L : Layout) (i a : ℕ) : L.blk i i a = 0 := by simp [blk, Nat.mod_one]
theorem blk_lt (L : Layout) (i j a : ℕ) : L.blk i j a < L.span i j := Nat.mod_lt _ (L.span_pos _ _)

theorem blk_succ_top (L : Layout) {i j : ℕ} (h : i ≤ j) (a : ℕ) :
    L.blk i (j+1) a = L.blk i j a + L.span i j * L.dig j a := by
  simp only [blk, dig, span_succ_top L h, Nat.mod_mul (a := L.span i j) (b := (L.slot j).size),
    Nat.div_div_eq_div_mul, M_mul_span L h]

theorem blk_coord (L : Layout) {i s j : ℕ} (his : i ≤ s) (hsj : s < j) (a : ℕ) :
    L.blk i j a / L.span i s % (L.slot s).size = L.dig s a := by
  have e : L.span i j = L.span i s * ((L.slot s).size * L.span (s+1) j) := by
    rw [← L.span_mul_span (j := s+1) (by omega : i ≤ s+1) (by omega : s+1 ≤ j),
      L.span_succ_top his, Nat.mul_assoc]
  simp only [blk, dig, e, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
    Nat.div_div_eq_div_mul, L.M_mul_span his]

/-- A segment is determined by its consecutive full-slot digits. -/
theorem blk_eq_of_dig_eq (L : Layout) {i j a b : ℕ} (hij : i ≤ j)
    (h : ∀ s ∈ Ico i j, L.dig s a = L.dig s b) : L.blk i j a = L.blk i j b := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [L.blk_succ_top hj, L.blk_succ_top hj,
      ih (fun s hs => h s (mem_Ico.mpr ⟨(mem_Ico.mp hs).1, Nat.lt_succ_of_lt (mem_Ico.mp hs).2⟩)),
      h j (mem_Ico.mpr ⟨hj, Nat.lt_succ_self j⟩)]

/-- Reconstruct from a low suffix, slot segment, and the high cell index. -/
theorem recompose (L : Layout) {i j : ℕ} (h : i ≤ j) (a : ℕ) :
    a % L.M i + L.M i * (L.blk i j a + L.span i j * (a / L.M j)) = a := by
  rw [blk, ← L.M_mul_span h, ← Nat.div_div_eq_div_mul a (L.M i) (L.span i j),
    Nat.mod_add_div, Nat.mod_add_div]

theorem eq_of_radices (L : Layout) {i j a b : ℕ} (h : i ≤ j) (hlo : a % L.M i = b % L.M i)
    (hmid : ∀ s ∈ Ico i j, L.dig s a = L.dig s b) (hhi : a / L.M j = b / L.M j) :
    a = b := by
  calc
    a = _ := (L.recompose h a).symm
    _ = _ := by rw [hlo, L.blk_eq_of_dig_eq h hmid, hhi, L.recompose h b]

def packed (L : Layout) (i j : ℕ) (T : ℕ → Finset ℕ) : Finset ℕ :=
  (range (L.span i j)).filter fun a => ∀ s ∈ Ico i j, a / L.span i s % (L.slot s).size ∈ T s

theorem mem_packed (L : Layout) {i j z : ℕ} {T : ℕ → Finset ℕ} :
    z ∈ L.packed i j T ↔ z < L.span i j ∧ ∀ s ∈ Ico i j, z / L.span i s % (L.slot s).size ∈ T s := by
  simp [packed]

theorem blk_mem_packed (L : Layout) {i j a : ℕ} {T : ℕ → Finset ℕ} :
    L.blk i j a ∈ L.packed i j T ↔ ∀ s ∈ Ico i j, L.dig s a ∈ T s := by
  rw [mem_packed, and_iff_right (L.blk_lt i j a)]
  exact forall₂_congr fun s hs => by rw [L.blk_coord (mem_Ico.mp hs).1 (mem_Ico.mp hs).2 a]

end Layout
end E66
