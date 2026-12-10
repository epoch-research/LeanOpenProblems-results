import Submission.WeylMajor
import Submission.PairMajor773
import Submission.SingleMajor773

/-! # Canonical rational side extensions on the flat split rectangle

Rational witnesses are chosen once per retained side, not once per index pair in the
Hermitian square. Joint (unreduced) comparison denominators can still vary by term.
-/

namespace Erdos773.SplitSelect

open SplitPhase MajorScale SplitMajor Weyl
open scoped ComplexConjugate

/-- Only the low side frequencies are screened. In particular there is no test on `c.D`. -/
abbrev Ret (N a : ℝ) (c : Coeff) : Prop :=
  Major N 2 a c.C ∧ Major N 1 a c.A ∧ Major N 1 a c.E

/-- Simultaneous (not necessarily reduced or nearest) rational approximants. -/
structure Valid (N a : ℝ) (c : Coeff) (l : Lift) : Prop where
  pos : 0 < l.q
  small : (l.q : ℝ) ≤ N^(3*a)
  C : |l.betaC c| ≤ N^(-(2:ℝ)+a)
  A : |l.betaA c| ≤ N^(-(1:ℝ)+a)
  E : |l.betaE c| ≤ N^(-(1:ℝ)+a)

theorem exists_lift {N a : ℝ} {c : Coeff} (hN : 0 < N) (hr : Ret N a c) :
    ∃ l : Lift, Valid N a c l := by
  rcases hr with ⟨⟨i,u,hu,hsu,hC⟩, ⟨j,v,hv,hsv,hA⟩, k,w,hw,hsw,hE⟩
  refine ⟨Lift.common i j k u v w, ?_⟩
  obtain ⟨hc,ha,he⟩ := Lift.common_ratios i j k hu hv hw
  refine ⟨mul_pos (mul_pos hu hv) hw, ?_, ?_, ?_, ?_⟩
  · change ((u*v*w : ℕ) : ℝ) ≤ _
    push_cast
    calc
      _ ≤ (N^a * N^a) * N^a := mul_le_mul
        (mul_le_mul hsu hsv (Nat.cast_nonneg _) (Real.rpow_nonneg hN.le _)) hsw
        (Nat.cast_nonneg _) (by positivity)
      _ = N^(3*a) := by rw [← Real.rpow_add hN, ← Real.rpow_add hN]; ring_nf
  · simpa only [Lift.betaC, hc, Nat.cast_ofNat] using hC
  · simpa only [Lift.betaA, ha, Nat.cast_one] using hA
  · simpa only [Lift.betaE, he, Nat.cast_one] using hE

/-- One total choice, independent of the sampled prime, the other model side and D-majority. -/
noncomputable def lift (N a : ℝ) (c : Coeff) : Lift := by
  classical
  exact if h : ∃ l : Lift, Valid N a c l then h.choose else ⟨1,0,0,0⟩

theorem valid_lift {N a : ℝ} {c : Coeff} (hN : 0 < N) (hr : Ret N a c) :
    Valid N a c (lift N a c) := by
  simpa only [lift, dif_pos (exists_lift hN hr)] using (exists_lift hN hr).choose_spec

private theorem room {M N k : ℕ} {a b : ℝ} (hM : 2 ≤ M) (hN : N = M^k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hroom : (k:ℝ)*(b+6*a) ≤ 1) :
    0 < (N : ℝ) ∧ 1 ≤ (N : ℝ) ∧ (N:ℝ)^a ≤ M ∧ (N:ℝ)^b ≤ M ∧ (N:ℝ)^(b+6*a) ≤ M := by
  have hM1 : 1 ≤ (M:ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hN' : (N:ℝ) = (M:ℝ)^k := by exact_mod_cast hN
  have hN1 : 1 ≤ (N:ℝ) := hN' ▸ one_le_pow₀ hM1
  have room' : (N:ℝ)^(b+6*a) ≤ M := hN' ▸ threshold_le hM1 hroom
  exact ⟨zero_lt_one.trans_le hN1, hN1,
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [ha,hb])).trans room',
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [ha])).trans room', room'⟩

private theorem residual_one {β N M a : ℝ} (hN : 0 < N) (hM : N^a ≤ M)
    (h : |β| ≤ N^(-(1:ℝ)+a)) : |β| ≤ M/N := by
  simpa only [pow_one] using residual_of_major (β := β) 1 hN hM (by simpa only [Nat.cast_one] using h)

private theorem scale₃ {N a b : ℝ} {d q r : ℕ} (hN : 0 < N)
    (hd : (d:ℝ) ≤ N^b) (hq : (q:ℝ) ≤ N^(3*a)) (hr : (r:ℝ) ≤ N^(3*a)) :
    ((d*q*r:ℕ):ℝ) ≤ N^(b+6*a) := by
  push_cast
  apply (mul_le_mul (mul_le_mul hd hq (Nat.cast_nonneg _) (Real.rpow_nonneg hN.le b))
    hr (Nat.cast_nonneg _) (by positivity)).trans_eq
  rw [← Real.rpow_add hN, ← Real.rpow_add hN]
  ring_nf

private theorem scale₂ {N a b : ℝ} {d q : ℕ} (hN : 0 < N)
    (hd : (d:ℝ) ≤ N^b) (hq : (q:ℝ) ≤ N^(3*a)) : ((d*q : ℕ):ℝ) ≤ N^(b+3*a) := by
  push_cast
  rw [Real.rpow_add hN]
  exact mul_le_mul hd hq (Nat.cast_nonneg _) (Real.rpow_nonneg hN.le b)

/-- All major-term comparisons in the paired test, for *any* valid side choices. One
common denominator for each side, with no cross-row or exact-carrier side assumptions. -/
theorem Valid.pair {M N k S V m n : ℕ} {a b : ℝ} {c₁ c₂ : Coeff} {l₁ l₂ : Lift}
    (hl₁ : Valid N a c₁ l₁) (hl₂ : Valid N a c₂ l₂) (hD : Major N 2 b (c₁.D-c₂.D))
    (hM : 2 ≤ M) (hN : N = M^k) (hk : 26 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hroom : (k:ℝ)*(b+6*a) ≤ 1) (hS : S = 2*M*N) (hV : M*V ≤ 2*N)
    (hm : m.Prime) (hn : n.Prime) (hmM : M < m) (hnM : M < n) (hm2 : m ≤ 2*M) (hn2 : n ≤ 2*M) :
    ‖boxMean S (fun x => boxMean V (fun y => l₁.evalAtom c₁ n x y * conj (l₂.evalAtom c₂ m x y))) -
      boxMean (S/(m*n)) (fun t => boxMean V (fun y =>
        c₁.atom ((m : ℤ)*t) ((n : ℤ)*y) * conj (c₂.atom ((n : ℤ)*t) ((m : ℤ)*y))))‖ ≤
      (N:ℝ)^(-(1:ℝ)/2) := by
  obtain ⟨hn0,_, hla, hlb, hr⟩ := room hM hN ha hb hroom
  obtain ⟨z,d,hd,hd',hβ⟩ := hD
  apply pairMajor_half_power (q := d*l₁.q*l₂.q) l₁ l₂
    (β := (c₁.D-c₂.D) - z/d) c₁ c₂ (by ring) (residual_of_major 2 hn0 hlb hβ)
    (residual_of_major 2 hn0 hla hl₁.C) (residual_of_major 2 hn0 hla hl₂.C)
    (residual_one hn0 hla hl₁.A)
    (residual_one hn0 hla hl₂.A) hl₁.pos hl₂.pos
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _) _ (mul_pos (mul_pos hd hl₁.pos) hl₂.pos)
    _ hm hn hmM hnM hm2 hn2 hM hS hV hN hk
  · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · exact_mod_cast (scale₃ hn0 hd' hl₁.small hl₂.small).trans hr

/-- Single-side comparison for *any* valid lift; applied only when the carrier itself
is major, unlike the paired test which needs only its difference to be major. -/
theorem Valid.single {M N k S V p : ℕ} {a b : ℝ} {c : Coeff} {l : Lift}
    (hl : Valid N a c l) (hD : Major N 2 b c.D) (hM : 2 ≤ M) (hN : N = M^k)
    (hk : 26 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hroom : (k:ℝ)*(b+6*a) ≤ 1)
    (hS : S = 2*M*N) (hV : N ≤ M*V) (hV' : M*V ≤ 2*N)
    (hp : p.Prime) (hpM : M < p) (hp2 : p ≤ 2*M) :
    ‖boxMean S (fun x => boxMean V (l.evalAtom c p x)) -
      boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ ≤ (N:ℝ)^(-(1:ℝ)/2) := by
  obtain ⟨hn0,hn1, hla, hlb, hr⟩ := room hM hN ha hb hroom
  obtain ⟨z,d,hd,hd',hβ⟩ := hD
  apply singleMajor_half_power (q := d*l.q) l c (β := c.D-z/d) (by ring)
    (residual_of_major 2 hn0 hlb hβ) (residual_of_major 2 hn0 hla hl.C)
    (residual_one hn0 hla hl.A)
    (residual_one hn0 hla hl.E) hl.pos
    (dvd_mul_left _ _) (dvd_mul_right _ _) (mul_pos hd hl.pos) _ hp hpM hp2 hM hS hV hV' hN hk
  exact_mod_cast (scale₂ hn0 hd' hl.small).trans
    ((Real.rpow_le_rpow_of_exponent_le hn1 (show b+3*a ≤ b+6*a by linarith only [ha])).trans hr)

/-- The per-tuple rational conductor before testing the carrier difference. Rational parts
of both sides are constant on any common residue cell modulo `l₁.q*l₂.q`. -/
theorem Valid.pair_period {N a : ℝ} {c₁ c₂ : Coeff} {l₁ l₂ : Lift} (hl₁ : Valid N a c₁ l₁)
    (hl₂ : Valid N a c₂ l₂) (hN : 0 < N) : ((l₁.q*l₂.q : ℕ):ℝ) ≤ N^(6*a) := by
  push_cast
  calc
    _ ≤ N^(3*a)*N^(3*a) := mul_le_mul hl₁.small hl₂.small (Nat.cast_nonneg _) (Real.rpow_nonneg hN.le _)
    _ = _ := by rw [← Real.rpow_add hN]; ring_nf

/-- Plug-and-play version of `Valid.pair` on the single shared choice. -/
theorem selected_pair {M N k S V m n : ℕ} {a b : ℝ} {c₁ c₂ : Coeff}
    (hr₁ : Ret N a c₁) (hr₂ : Ret N a c₂) (hD : Major N 2 b (c₁.D-c₂.D))
    (hM : 2 ≤ M) (hN : N = M^k) (hk : 26 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hroom : (k:ℝ)*(b+6*a) ≤ 1) (hS : S = 2*M*N) (hV : M*V ≤ 2*N)
    (hm : m.Prime) (hn : n.Prime) (hmM : M < m) (hnM : M < n) (hm2 : m ≤ 2*M) (hn2 : n ≤ 2*M) :
    ‖boxMean S (fun x => boxMean V (fun y =>
        (lift N a c₁).evalAtom c₁ n x y * conj ((lift N a c₂).evalAtom c₂ m x y))) -
      boxMean (S/(m*n)) (fun t => boxMean V (fun y =>
        c₁.atom ((m : ℤ)*t) ((n : ℤ)*y) * conj (c₂.atom ((n : ℤ)*t) ((m : ℤ)*y))))‖ ≤
      (N:ℝ)^(-(1:ℝ)/2) := by
  have hn₀ := (room hM hN ha hb hroom).1
  exact (valid_lift hn₀ hr₁).pair (valid_lift hn₀ hr₂) hD hM hN hk ha hb hroom hS hV
    hm hn hmM hnM hm2 hn2

/-- Plug-and-play version of `Valid.single` on the *same* `lift N a c` as `selected_pair`. -/
theorem selected_single {M N k S V p : ℕ} {a b : ℝ} {c : Coeff}
    (hr : Ret N a c) (hD : Major N 2 b c.D) (hM : 2 ≤ M) (hN : N = M^k)
    (hk : 26 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hroom : (k:ℝ)*(b+6*a) ≤ 1)
    (hS : S = 2*M*N) (hV : N ≤ M*V) (hV' : M*V ≤ 2*N)
    (hp : p.Prime) (hpM : M < p) (hp2 : p ≤ 2*M) :
    ‖boxMean S (fun x => boxMean V ((lift N a c).evalAtom c p x)) -
      boxMean (S/p) (fun u => boxMean (p*V) (c.atom u))‖ ≤ (N:ℝ)^(-(1:ℝ)/2) :=
  (valid_lift (room hM hN ha hb hroom).1 hr).single hD hM hN hk ha hb hroom hS hV hV' hp hpM hp2

end Erdos773.SplitSelect
