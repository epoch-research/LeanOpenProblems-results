import Mathlib

/-! Finite complete-residue block comparison for the flat split-torus model. -/
namespace Erdos773.SplitBox
open Finset
open scoped BigOperators

theorem sum_blocks {T : Type*} [AddCommMonoid T] (a b : ℕ) (f : ℕ → T) :
    ∑ x ∈ range (a*b), f x = ∑ i ∈ range a, ∑ j ∈ range b, f (i*b+j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

private def residueEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun x := x.val
  invFun y := ⟨y.val,y.val_lt⟩
  left_inv x := by ext; simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]
  right_inv y := ZMod.natCast_zmod_val y

theorem sum_residues {T : Type*} [AddCommMonoid T] (q : ℕ) [NeZero q] (f : ℕ → T) :
    ∑ i ∈ range q, f i = ∑ b : ZMod q, f b.val := by
  rw [sum_range]
  apply Fintype.sum_equiv (residueEquiv q)
  intro x
  change f x.val = f ((x.val : ZMod q).val)
  simp [ZMod.val_natCast,Nat.mod_eq_of_lt x.isLt]

/-- In one complete block, compare the full sum to `s` times the sum in one progression.
Only oscillation within a *common residue* is assumed. The shift `h<s` is arbitrary. -/
theorem residue_block {T : Type*} [SeminormedAddCommGroup T] (s q h : ℕ) [NeZero q]
    (hs : s.Coprime q) (hh : h<s) (f : ℕ → T) (E : ℝ)
    (osc : ∀ x < s*q, ∀ y < s*q, x ≡ y [MOD q] → ‖f x-f y‖ ≤ E) :
    ‖(∑ x ∈ range (s*q), f x) - s • (∑ b ∈ range q, f (h+s*b))‖ ≤ (s:ℝ)*q*E := by
  let p := ((ZMod.unitOfCoprime s hs).mulLeft).trans (Equiv.addLeft (h:ZMod q))
  have hp : ∀ b : ZMod q, p b = (h:ZMod q)+s*b := by intro b; rfl
  have hr (i : ℕ) : (∑ r ∈ range q, f (i*q+r)) = ∑ b : ZMod q, f (i*q+(p b).val) := by
    rw [sum_residues q (fun r => f (i*q+r))]
    exact (p.sum_comp (fun b : ZMod q => f (i*q+b.val))).symm
  have hm (i : ℕ) (hi : i < s) (b : ZMod q) :
      ‖f (i*q+(p b).val) - f (h+s*b.val)‖ ≤ E := by
    apply osc
    · calc
        _ < i*q+q := Nat.add_lt_add_left (p b).val_lt _
        _ = (i+1)*q := by ring
        _ ≤ _ := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hi)
    · calc
        _ < s*b.val+s := by omega
        _ = s*(b.val+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left s (Nat.succ_le_of_lt b.val_lt)
    · apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
      simp [hp]
  have ht : s • (∑ b ∈ range q, f (h+s*b)) =
      ∑ _i ∈ range s, ∑ b : ZMod q, f (h+s*b.val) := by
    rw [sum_residues q (fun b => f (h+s*b))]; simp
  rw [sum_blocks,ht]
  simp_rw [hr]
  rw [←sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range s, ∑ _b : ZMod q, E := by
      refine sum_le_sum (fun i hi => ?_)
      rw [←sum_sub_distrib]
      exact (norm_sum_le _ _).trans (sum_le_sum (fun b _ => hm i (mem_range.mp hi) b))
    _ = _ := by simp [ZMod.card]; ring


private theorem block_sum_norm {T : Type*} [SeminormedAddCommGroup T] (s q h k : ℕ) [NeZero q]
    (hs : s.Coprime q) (hh : h<s) (f : ℕ → T) (E : ℝ)
    (osc : ∀ b x, x < s*q → ∀ y < s*q, x ≡ y [MOD q] → ‖f (b+x)-f (b+y)‖ ≤ E) :
    ‖(∑ x ∈ range (k*(s*q)), f x) - s • (∑ j ∈ range (k*q), f (h+s*j))‖ ≤
      (k:ℝ)*s*q*E := by
  rw [sum_blocks k (s*q) f,sum_blocks k q (fun j => f (h+s*j)),Finset.smul_sum,←sum_sub_distrib]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ range k, (s:ℝ)*q*E := by
      refine sum_le_sum (fun b _ => ?_)
      have a := residue_block s q h hs hh (fun x => f (b*(s*q)+x)) E (osc _)
      have eqn : ∀ j, h+s*(b*q+j) = b*(s*q)+(h+s*j) := by intro j; ring
      simpa only [eqn] using a
    _ = _ := by simp; ring

/-- The complete-period estimate survives arbitrary end blocks up to one full period on each
sample, with explicit linear boundary error. In the application `f x = F(base+x)` includes
an arbitrary possibly negative integer starting point. -/
theorem block_window {T : Type*} [SeminormedAddCommGroup T] (s q h k r t : ℕ) [NeZero q]
    (hs : s.Coprime q) (hh : h<s) (hr : r ≤ s*q) (ht : t ≤ q) (f : ℕ → T) (E : ℝ)
    (hf : ∀ x, ‖f x‖≤1)
    (osc : ∀ b x, x < s*q → ∀ y < s*q, x ≡ y [MOD q] → ‖f (b+x)-f (b+y)‖ ≤ E) :
    ‖(∑ x ∈ range (k*(s*q)+r), f x) - s • (∑ j ∈ range (k*q+t), f (h+s*j))‖ ≤
      (k:ℝ)*s*q*E + 2*s*q := by
  have bound (n : ℕ) (z : ℕ → ℕ) : ‖∑ x ∈ range n, f (z x)‖ ≤ (n:ℝ) := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ range n, (1:ℝ) := sum_le_sum (fun x _ => hf _)
      _ = _ := by simp
  rw [sum_range_add f (k*(s*q)) r,sum_range_add (fun j => f (h+s*j)) (k*q) t,smul_add]
  let A := ∑ x ∈ range (k*(s*q)), f x
  let B := ∑ x ∈ range r, f (k*(s*q)+x)
  let C := s • (∑ j ∈ range (k*q), f (h+s*j))
  let D := s • (∑ j ∈ range t, f (h+s*(k*q+j)))
  change ‖A+B-(C+D)‖≤_
  have hB : ‖B‖≤(s:ℝ)*q := (bound r _).trans (by exact_mod_cast hr)
  have hD : ‖D‖≤(s:ℝ)*q := (norm_nsmul_le ..).trans
    (mul_le_mul_of_nonneg_left ((bound t _).trans (by exact_mod_cast ht)) (by positivity))
  calc
    _ = ‖(A-C)+(B-D)‖ := by congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ (k:ℝ)*s*q*E + ((s:ℝ)*q + (s:ℝ)*q) := add_le_add
      (block_sum_norm s q h k hs hh f E osc) ((norm_sub_le _ _).trans (add_le_add hB hD))
    _ = _ := by ring


/-- Conversion to the two *separately* normalized averages. Use `Z=2 s q+N·E`
and `C=s q` after `block_window`: no hidden amplification by `s` or `q` of `E`. -/
theorem normalize_block_sums (F G : ℂ) (n d s : ℕ) (hn : 0<n) (hd : 0<d)
    (Z C : ℝ) (hZ : ‖F-s•G‖ ≤ Z) (hG : ‖G‖ ≤ d) (hC : |(s:ℝ)*d-n|≤C) :
    ‖F/(n:ℂ)-G/(d:ℂ)‖ ≤ (Z+C)/(n:ℝ) := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  have hnC : (n:ℂ)≠0 := by exact_mod_cast hn.ne'
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hid : F/(n:ℂ)-G/(d:ℂ) = (F-s•G)/(n:ℂ) +
      ((((s:ℂ)*d-n)/(n:ℂ))*(G/(d:ℂ))) := by
    rw [nsmul_eq_mul]; field_simp; ring
  have hden : ‖G/(d:ℂ)‖≤1 := by rw [norm_div,Complex.norm_natCast,div_le_one hdR]; exact hG
  have hfac : ‖(s:ℂ)*d-n‖≤C := by
    have hz : (s:ℂ)*d-n = (((s:ℝ)*d-n:ℝ):ℂ) := by simp
    simpa only [hz,Complex.norm_real,Real.norm_eq_abs] using hC
  rw [hid]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ Z/(n:ℝ)+C/(n:ℝ) := by
      gcongr
      · rw [norm_div,Complex.norm_natCast]
        exact div_le_div_of_nonneg_right hZ hnR.le
      · rw [norm_mul,norm_div,Complex.norm_natCast]
        calc
          _ ≤ (‖(s:ℂ)*d-n‖/(n:ℝ))*1 := mul_le_mul_of_nonneg_left hden (by positivity)
          _ ≤ _ := by rw [mul_one]; exact div_le_div_of_nonneg_right hfac hnR.le
    _ = _ := by ring


/-- Full discrete relatticing estimate including endpoints, unequal normalizers, an arbitrary
starting residue `h`, and an arbitrary complex multiplier depending on the residue mod `q`.
The two remainder lengths need not even correspond exactly to the same endpoint. -/
theorem normalized_window (s q h k r t : ℕ) [NeZero q] (hk : 0<k)
    (hs : s.Coprime q) (hh : h<s) (hr : r ≤ s*q) (ht : t ≤ q)
    (f : ℕ → ℂ) (E : ℝ) (hE : 0≤E) (hf : ∀ x, ‖f x‖≤1)
    (osc : ∀ b x, x < s*q → ∀ y < s*q, x ≡ y [MOD q] → ‖f (b+x)-f (b+y)‖ ≤ E) :
    ‖(∑ x ∈ range (k*(s*q)+r), f x)/((k*(s*q)+r:ℕ):ℂ) -
      (∑ j ∈ range (k*q+t), f (h+s*j))/((k*q+t:ℕ):ℂ)‖ ≤
      E + 3*(s:ℝ)*q/((k*(s*q)+r:ℕ):ℝ) := by
  let n := k*(s*q)+r
  let d := k*q+t
  have hq : 0<q := NeZero.pos q
  have hspos : 0<s := by omega
  have hn : 0<n := by dsimp [n]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hG : ‖∑ j ∈ range d, f (h+s*j)‖ ≤ (d:ℝ) := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range d, (1:ℝ) := sum_le_sum (fun j _ => hf _)
      _ = _ := by simp
  have heqn : (n:ℝ) = (k:ℝ)*s*q+r := by simp [n]; ring
  have hC : |(s:ℝ)*d-n|≤(s:ℝ)*q := by
    have htR : (t:ℝ) ≤ q := by exact_mod_cast ht
    have hrR : (r:ℝ) ≤ (s:ℝ)*q := by exact_mod_cast hr
    have heqd : (d:ℝ)=(k:ℝ)*q+t := by simp [d]
    rw [heqn,heqd,abs_le]
    constructor <;> nlinarith [mul_nonneg (show (0:ℝ) ≤ s by positivity) (sub_nonneg.mpr htR),
      mul_nonneg (show (0:ℝ) ≤ s by positivity) (show (0:ℝ)≤t by positivity)]
  have hb := block_window s q h k r t hs hh hr ht f E hf osc
  apply (normalize_block_sums _ _ n d s hn hd _ _ hb hG hC).trans
  apply (div_le_iff₀ hnR).mpr
  rw [add_mul,div_mul_cancel₀ _ hnR.ne',heqn]
  nlinarith [mul_nonneg (show (0:ℝ)≤r by positivity) hE]

end Erdos773.SplitBox
