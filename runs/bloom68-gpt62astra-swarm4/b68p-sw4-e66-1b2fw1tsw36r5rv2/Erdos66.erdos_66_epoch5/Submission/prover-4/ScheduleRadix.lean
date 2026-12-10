import Submission.ScheduleClock
import Submission.AP

/-! # Prime radices and tier budgets

`Ladder` contains actual natural radices, not a sequence of independent real
scales. Its budget input is an unrestricted function (no effectiveness or
monotonicity). The seed is itself a factor of the same allowed kind.
-/

namespace Erdos66.Schedule
open Filter

/-- Dependent choice with a state invariant and an exact initial state. -/
theorem invariant_path {α : Type*} {I : ℕ → α → Prop} {E : ℕ → α → α → Prop}
    {x₀ : α} (h₀ : I 0 x₀) (h : ∀ j x, I j x → ∃ y, I (j+1) y ∧ E j x y) :
    ∃ x : ℕ → α, x 0 = x₀ ∧ (∀ j, I j (x j)) ∧ ∀ j, E j (x j) (x (j+1)) := by
  choose next hi he using h
  let X : (j : ℕ) → {x // I j x} := Nat.rec ⟨x₀,h₀⟩ fun j v ↦
    ⟨next j v.1 v.2, hi j v.1 v.2⟩
  exact ⟨fun j ↦ (X j).1, rfl, fun j ↦ (X j).2, fun j ↦ he j (X j).1 (X j).2⟩

/-- The tier labels the *new* factor. -/
def Gain (k B N : ℕ) : Prop :=
  (1 + 2/(k:ℝ))*Real.log B ≤ Real.log N ∧ Real.log N ≤ (1 + 16/(k:ℝ))*Real.log B

private lemma log_next {p R B : ℕ} (hp : 0 < p) (hR : 0 < R) (hB : 0 < B) :
    Real.log ((B*(p*R)^2 : ℕ):ℝ) = Real.log B + 2*(Real.log p + Real.log R) := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have hR' : (R:ℝ) ≠ 0 := by positivity
  have hB' : (B:ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul, Nat.cast_pow, Real.log_mul hB' (pow_ne_zero _ (mul_ne_zero hp' hR')),
    Real.log_pow, Real.log_mul hp' hR', Nat.cast_ofNat]

/-- A single sizing step. Use `x = exp(L/k - log R)`, not `exp(L/k)`: the
upper bound is then unaffected by the positive guard, with no asymptotic loss. -/
theorem prime_step {P : ℕ → Prop} {H k B R : ℕ} (hR : 0 < R) (hB : 0 < B)
    (room : Real.log R + H ≤ Real.log B / k)
    (pick : ∀ x : ℝ, Real.exp H ≤ x → ∃ p : ℕ, P p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) :
    ∃ p : ℕ, P p ∧ 0 < p ∧ Gain k B (B*(p*R)^2) := by
  let z := Real.log B / k - Real.log R
  obtain ⟨p,hp,h₁,h₂⟩ := pick (Real.exp z) (Real.exp_le_exp.2 (by dsimp [z]; linarith))
  have hp' := (Real.exp_pos z).trans_le h₁
  have hp0 : 0 < p := by exact_mod_cast hp'
  have hl := Real.log_le_log (Real.exp_pos z) h₁
  have hu := Real.log_le_log hp' h₂
  rw [Real.log_exp] at hl
  rw [Real.log_pow,Real.log_exp] at hu
  dsimp only [z] at hl hu
  refine ⟨p,hp,hp0,?_⟩
  unfold Gain
  rw [log_next hp0 hR hB]
  constructor <;> ring_nf at * <;> linarith [Real.log_natCast_nonneg R]

/-- A dyadic reserve inside a requested guard multiple. It is large in *bit
length* but its log is only quadratic in the stage, below the quartic barrier. -/
def guard (r k : ℕ → ℕ) (A j : ℕ) (padded : Bool := true) : ℕ :=
  if padded then r (k j) * 2^((2*(j+A))^2) else r (k j)

lemma guard_log (r k : ℕ → ℕ) (hr : ∀ t, 0 < r t) (A j : ℕ) (padded : Bool := true) :
    Real.log (guard r k A j padded) ≤ r (k j) + (2*((j:ℝ)+A))^2 := by
  cases padded
  · exact (Real.log_le_self (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))
  have h : (r (k j):ℝ) ≠ 0 := by have := hr (k j); positivity
  change Real.log ((r (k j)*2^((2*(j+A))^2):ℕ):ℝ) ≤ _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul h (pow_ne_zero _ (by norm_num)),Real.log_pow]
  push_cast
  have hl := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
  have hu := Real.log_le_self (by positivity : (0:ℝ) ≤ r (k j))
  nlinarith [mul_nonneg (sq_nonneg (2*((j:ℝ)+A))) (show 0 ≤ 1 - Real.log 2 by linarith)]

/-- Elementary polynomial invariant behind the diagonalization. -/
private theorem barrier {q k L s : ℝ} (hq : 1 ≤ q) (hk : 0 < k) (hcap : 32*k ≤ q)
    (hL : q^4 ≤ L) (hs : s ≤ q+1 + (2*(q+1))^2) :
    s ≤ L/k ∧ (q+1)^4 ≤ (1+2/k)*L := by
  have hq2 : q ≤ q^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ q-1)]
  constructor
  · apply (le_div_iff₀ hk).2
    calc
      _ ≤ (32*q^2)*k := mul_le_mul_of_nonneg_right (by nlinarith) hk.le
      _ ≤ q^3 := by nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hcap)]
      _ ≤ q^4 := by nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ q) 3) (sub_nonneg.2 hq)]
      _ ≤ _ := hL
  · have hq3 : q^2 ≤ q^3 := by nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq)]
    calc
      _ ≤ q^4 + 15*q^3 := by nlinarith
      _ ≤ (1+2/k)*q^4 := by
        rw [add_mul,one_mul,add_le_add_iff_left,div_mul_eq_mul_div,le_div_iff₀ hk]
        nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ q) 3) (show 0 ≤ 2*q-15*k by linarith)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)

/-- Budget padding affects only the seed and a polynomial envelope. -/
def offset (T : ℕ → ℕ) : ℕ := T 1 + 64

/-- A concrete infinite scheduler. `r k` must be positive, `2^(a k)` is the
requested tag radix, `F k` is an arbitrary finite external cost, and `P k p`
can include any local structure/existence conditions on the chosen prime. -/
structure Ladder (P : ℕ → ℕ → Prop) (a r F : ℕ → ℕ) (c : ℕ) (padded : Bool := true) where
  T : ℕ → ℕ
  r_pos : ∀ k, 0 < r k
  covers : ∀ k, 64*k + a k + r k + F k ≤ T k
  W : Windows T c
  p : ℕ → ℕ
  B : ℕ → ℕ
  allowed : ∀ j, P (W.k j) (p j)
  p_pos : ∀ j, 0 < p j
  initial : B 0 = (p 0 * guard r W.k (offset T) 0 padded)^2
  next : ∀ j, B (j+1) = B j * (p (j+1) * guard r W.k (offset T) (j+1) padded)^2
  large : ∀ j : ℕ, ((j:ℝ)+offset T)^4 ≤ Real.log (B j)
  gain : ∀ j, Gain (W.k (j+1)) (B j) (B (j+1))

/-- End-to-end construction using just one finite threshold per tier. -/
theorem ladder_of_threshold (P : ℕ → ℕ → Prop) (a r F H : ℕ → ℕ) (c : ℕ)
    (hr : ∀ k, 0 < r k)
    (pick : ∀ k (x : ℝ), Real.exp (H k) ≤ x → ∃ p : ℕ, P k p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) (padded : Bool := true) :
    Nonempty (Ladder P a r F c padded) := by
  let T := fun k ↦ 64*k + a k + r k + F k + H k
  obtain ⟨W⟩ := windows_nonempty T c
  let A := offset T
  let R := fun j ↦ guard r W.k A j padded
  have hA : 64 ≤ A := by dsimp [A,offset]; omega
  have hR (j) : 0 < R j := by
    cases padded
    · exact hr _
    · exact Nat.mul_pos (hr _) (pow_pos (by decide) _)
  have hbudget (j) : T (W.k j) ≤ j+A := (W.budget j).trans (by dsimp [A,offset]; omega)
  let I := fun (j : ℕ) (u : ℕ × ℕ) ↦ P (W.k j) u.1 ∧ 0 < u.1 ∧ ((j:ℝ)+A)^4 ≤ Real.log u.2
  let E := fun (j : ℕ) (u v : ℕ × ℕ) ↦ v.2 = u.2*(v.1*R (j+1))^2 ∧ Gain (W.k (j+1)) u.2 v.2
  let z : ℝ := (A:ℝ)^4 + H (W.k 0)
  obtain ⟨p₀,hp₀,hp₁,-⟩ := pick (W.k 0) (Real.exp z) (Real.exp_le_exp.2 (by dsimp [z]; linarith [pow_nonneg (Nat.cast_nonneg A : (0:ℝ) ≤ A) 4]))
  have hpp := (Real.exp_pos z).trans_le hp₁
  have hp0 : 0 < p₀ := by exact_mod_cast hpp
  have hpL := Real.log_le_log (Real.exp_pos z) hp₁
  rw [Real.log_exp] at hpL
  let x₀ : ℕ × ℕ := (p₀,(p₀*R 0)^2)
  have hI₀ : I 0 x₀ := by
    refine ⟨hp₀,hp0,?_⟩
    change ((0:ℕ)+ (A:ℝ))^4 ≤ Real.log (((p₀*R 0)^2:ℕ):ℝ)
    have hRR : (R 0:ℝ) ≠ 0 := by exact_mod_cast (hR 0).ne'
    simp only [Nat.cast_zero,zero_add,Nat.cast_pow,Nat.cast_mul,Real.log_pow,Nat.cast_ofNat, Real.log_mul hpp.ne' hRR]
    dsimp [z] at hpL
    linarith [Real.log_natCast_nonneg (R 0),Real.log_natCast_nonneg p₀, Nat.cast_nonneg (H (W.k 0)) (α := ℝ)]
  have hpath (j : ℕ) (u : ℕ × ℕ) (hi : I j u) : ∃ v, I (j+1) v ∧ E j u v := by
    let k := W.k (j+1)
    have hb := hbudget (j+1)
    change 64*k + a k + r k + F k + H k ≤ j+1+A at hb
    have hk : 0 < (k:ℝ) := by exact_mod_cast W.positive (j+1)
    have hq : (1:ℝ) ≤ (j:ℝ)+A := by exact_mod_cast (show 1 ≤ j+A by omega)
    have hc : 32*(k:ℝ) ≤ (j:ℝ)+A := by exact_mod_cast (show 32*k ≤ j+A by omega)
    have hsum : (r k:ℝ) + H k ≤ (j:ℝ)+1+A := by exact_mod_cast (show r k + H k ≤ j+1+A by omega)
    have hs : Real.log (R (j+1)) + H k ≤ ((j:ℝ)+A)+1+(2*(((j:ℝ)+A)+1))^2 := by
      have hg := guard_log r W.k hr A (j+1) padded
      change Real.log (R (j+1)) ≤ r k + (2*((↑(j+1:ℕ):ℝ)+A))^2 at hg
      push_cast at hg; linarith
    have ⟨hroom,hnext⟩ := barrier hq hk hc hi.2.2 hs
    have hB : 0 < u.2 := by
      by_contra! hu
      have hh := hi.2.2
      rw [show u.2 = 0 by omega, Nat.cast_zero,Real.log_zero] at hh
      exact (pow_pos (by linarith : (0:ℝ) < (j:ℝ)+A) 4).not_ge hh
    obtain ⟨p,hp,hpos,hg⟩ := prime_step (hR (j+1)) hB hroom (pick k)
    exact ⟨(p,u.2*(p*R (j+1))^2), ⟨hp,hpos,by simpa only [Nat.cast_add_one,add_right_comm] using hnext.trans hg.1⟩, rfl,hg⟩
  obtain ⟨x,hx0,hI,hE⟩ := invariant_path hI₀ hpath
  exact ⟨⟨T,hr,fun _ ↦ Nat.le_add_right ..,W,fun j ↦ (x j).1,fun j ↦ (x j).2,
    fun j ↦ (hI j).1,fun j ↦ (hI j).2.1,by rw [hx0],fun j ↦ (hE j).1,
    fun j ↦ (hI j).2.2, fun j ↦ (hE j).2⟩⟩

/-- User-facing version: no uniformity across tiers is assumed. -/
theorem ladder_nonempty (P : ℕ → ℕ → Prop) (a r F : ℕ → ℕ) (c : ℕ)
    (hr : ∀ k, 0 < r k)
    (hp : ∀ k, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, P k p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8) (padded : Bool := true) :
    Nonempty (Ladder P a r F c padded) := by
  have ht (k) : ∃ t : ℕ, ∀ x : ℝ, Real.exp t ≤ x → ∃ p : ℕ, P k p ∧ x ≤ p ∧ (p:ℝ) ≤ x^8 := by
    obtain ⟨s,hs⟩ := eventually_atTop.1 (hp k)
    refine ⟨⌈s⌉₊,fun x hx ↦ hs x ((Nat.le_ceil s).trans ?_)⟩
    linarith [Real.add_one_le_exp (⌈s⌉₊:ℝ)]
  choose H hH using ht
  exact ladder_of_threshold P a r F H c hr hH padded

/-- In particular there is a ladder of primes in any tierwise reduced
progressions (with an independently chosen modulus and unit in each tier). -/
theorem ladder_ap (q : ℕ → ℕ) [∀ k, NeZero (q k)] (u : ∀ k, ZMod (q k))
    (hu : ∀ k, IsUnit (u k)) (a r F : ℕ → ℕ) (c : ℕ) (hr : ∀ k, 0 < r k) (padded : Bool := true) :
    Nonempty (Ladder (fun k (p:ℕ) ↦ p.Prime ∧ (p : ZMod (q k)) = u k) a r F c padded) := by
  apply ladder_nonempty _ _ _ _ _ hr (padded := padded)
  intro k
  filter_upwards [PrimeInterval.eventually_exists_prime_between (u k) (hu k)] with x hx
  obtain ⟨p,hp,hu,h₁,h₂⟩ := hx
  exact ⟨p,⟨hp,hu⟩,h₁.le,h₂.le⟩

end Erdos66.Schedule
