import Mathlib

/-! Averaging a residue tag attached to a digit of an unrelated radix. For a fixed carry,
`x + y = h` on the digit pair in question. Thus the tags from `x % t` and `y % t`
are complementary modulo `t`. The admissible x form a contiguous interval, which
contains complete tag periods plus a single tail. -/

namespace Erdos66.TagAverage

open Finset

variable {t : ℕ} [NeZero t]

lemma sum_period (f : ZMod t → ℝ) (l : ℕ) :
    ∑ i ∈ range t, f ((l+i : ℕ) : ZMod t) = ∑ z : ZMod t, f z := by
  classical
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [Nat.cast_add]
  cases t with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ t =>
    change ∑ i : Fin (t+1), f (((l:ℕ):ZMod (t+1)) + ((i.val:ℕ):ZMod (t+1))) = ∑ z : Fin (t+1), f z
    have hi (i : Fin (t+1)) : ((i.val:ℕ):ZMod (t+1)) = i := ZMod.natCast_zmod_val (n:=t+1) (show ZMod (t+1) from i)
    simp_rw [hi]
    exact Equiv.sum_comp (Equiv.addLeft ((l:ℕ):ZMod (t+1))) _

lemma sum_blocks (f : ZMod t → ℝ) (l k : ℕ) :
    ∑ i ∈ range (k*t), f ((l+i : ℕ) : ZMod t) = k * ∑ z : ZMod t, f z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp_rw [← Nat.add_assoc]
    rw [sum_period, Nat.cast_succ]
    ring

lemma abs_sum_tail_le (f : ZMod t → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z, |f z| ≤ M)
    (l N : ℕ) :
    |∑ i ∈ range N, f ((l+i:ℕ):ZMod t) - (N:ℝ)/t * ∑ z : ZMod t, f z| ≤ 2*t*M := by
  classical
  have ht : 0 < t := Nat.pos_of_ne_zero (NeZero.ne t)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  let k := N/t
  let R := N%t
  have hNR : N = k*t + R := (Nat.div_add_mod' N t).symm
  have hR : (R:ℝ) ≤ t := by exact_mod_cast (Nat.mod_lt N ht).le
  have hT : |∑ z : ZMod t, f z| ≤ t*M := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc ∑ z : ZMod t, |f z| ≤ ∑ z : ZMod t, M := Finset.sum_le_sum fun z _ ↦ hf z
      _ = _ := by simp
  have htail : |∑ i ∈ range R, f ((l+(k*t+i):ℕ):ZMod t)| ≤ R*M := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc ∑ i ∈ range R, |f ((l+(k*t+i):ℕ):ZMod t)| ≤ ∑ _i ∈ range R,M :=
          Finset.sum_le_sum fun _ _ ↦ hf _
      _ = _ := by simp
  have hweight : |(R:ℝ)/t * ∑ z : ZMod t, f z| ≤ R*M := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R:ℝ)/t)]
    calc (R:ℝ)/t * |∑ z : ZMod t, f z| ≤ (R:ℝ)/t * ((t:ℝ)*M) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by field_simp [ht'.ne']
  nth_rw 1 [hNR]
  rw [sum_range_add, sum_blocks]
  have hNR' : (N:ℝ)/t = k + (R:ℝ)/t := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hNR
    push_cast at h
    field_simp [ht'.ne']
    linarith
  rw [hNR', add_mul, add_sub_add_left_eq_sub]
  calc |∑ i ∈ range R, f ((l+(k*t+i):ℕ):ZMod t) - R/t * ∑ z : ZMod t, f z| ≤
        |∑ i ∈ range R, f ((l+(k*t+i):ℕ):ZMod t)| + |(R:ℝ)/t * ∑ z : ZMod t, f z| := abs_sub _ _
    _ ≤ R*M + R*M := add_le_add htail hweight
    _ ≤ _ := by nlinarith

lemma complementary_tags (f : ZMod t → ZMod t → ℝ) (l N h : ℕ) (hl : l+N ≤ h+1)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ z z', |f z z'| ≤ M) :
    |∑ i ∈ range N, f ((l+i:ℕ):ZMod t) ((h-(l+i):ℕ):ZMod t) -
      (N:ℝ)/t * ∑ z : ZMod t, f z ((h:ZMod t)-z)| ≤ 2*t*M := by
  have e : ∑ i ∈ range N, f ((l+i:ℕ):ZMod t) ((h-(l+i):ℕ):ZMod t) =
      ∑ i ∈ range N, (fun z : ZMod t ↦ f z ((h:ZMod t)-z)) ((l+i:ℕ):ZMod t) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hhi := mem_range.mp hi
    dsimp only
    rw [Nat.cast_sub (by omega)]
  rw [e]
  exact abs_sum_tail_le (t:=t) (fun z : ZMod t ↦ f z ((h:ZMod t)-z)) hM (fun z ↦ hf _ _) l N

/-- For an incoming carry c, no outgoing carry is possible for precisely the first `cut`
values of the first digit (0 through target r minus carry c). -/
def cut (r c : ℕ) := r + 1 - c

def start (r c : ℕ) : Bool → ℕ
  | false => 0
  | true => cut r c

def len (p r c : ℕ) : Bool → ℕ
  | false => cut r c
  | true => p - cut r c

def target (p r c : ℕ) : Bool → ℕ
  | false => r - c
  | true => r + p - c

/-- Given x and an input carry c, the unique second digit that realizes the target digit r. -/
def partner (p r c x : ℕ) := (if x+c ≤ r then r else r+p) - (x+c)

lemma digit_bounds {p r c x : ℕ} (hr : r<p) (hc : c≤1) (hx : x<p) :
    partner p r c x < p ∧ x+partner p r c x + c = r + (if x+c ≤ r then 0 else p) := by
  simp only [partner]; split_ifs <;> omega

lemma partner_unique {p r c x y : ℕ} (hr : r<p) (hc : c≤1) (hx : x<p) (hy : y<p)
    (h : x+y+c ≡ r [MOD p]) : y = partner p r c x := by
  let z := partner p r c x
  have hz := digit_bounds hr hc hx
  have hz' : x+z+c ≡ r [MOD p] := by
    rw [show x+z+c=r+(if x+c ≤ r then 0 else p) from hz.2]
    split_ifs <;> simp [Nat.ModEq]
  have hm : y ≡ z [MOD p] := by
    apply Nat.ModEq.add_left_cancel' (x+c)
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h.trans hz'.symm
  exact hm.eq_of_lt_of_lt hy hz.1

/-- Compress a complete raw-digit sum to its two carry branches. -/
lemma digit_split {p r c : ℕ} (hr : r<p) (hc : c≤1) (f : Bool → ℕ → ℕ → ℝ) :
    ∑ x ∈ range p, f (decide (r<x+c)) x (partner p r c x) =
    ∑ e : Bool, ∑ i ∈ range (len p r c e), f e (start r c e + i)
      (target p r c e - (start r c e+i)) := by
  have hs : cut r c ≤ p := by unfold cut; omega
  nth_rw 1 [show p = cut r c + (p-cut r c) by omega]
  rw [sum_range_add, Fintype.sum_bool]
  simp only [len, start, target, zero_add]
  rw [add_comm (∑ _i ∈ range (p-cut r c), _)]
  congr 1
  · refine sum_congr rfl fun i hi ↦ ?_
    have h1 := mem_range.mp hi
    have h2 : i+c ≤ r := by unfold cut at h1; omega
    simp only [partner,h2,if_pos,not_lt_of_ge h2,decide_false]; congr 1 <;> omega
  · refine sum_congr rfl fun i hi ↦ ?_
    have h2 : r < cut r c+i+c := by unfold cut; omega
    simp only [partner,h2,not_le.mpr h2, if_false,decide_true]; congr 1 <;> omega

/-- Entrywise approximation of the raw tag carry kernel, conditional on either outgoing carry.
The estimate is absolute (not relative) so it applies even to short or empty branches. -/
lemma branch_tag_average {p r c : ℕ} (hr : r<p) (hc : c≤1) (e : Bool)
    (f : ZMod t → ZMod t → ℝ) {M : ℝ} (hM : 0≤M) (hf : ∀ i j, |f i j| ≤ M) :
    |(∑ i ∈ range (len p r c e), f ((start r c e+i:ℕ):ZMod t)
       ((target p r c e-(start r c e+i):ℕ):ZMod t)) / p -
       ((len p r c e:ℝ)/p) * ((∑ z : ZMod t, f z ((target p r c e:ZMod t)-z)) / t)| ≤
       2 * (t:ℝ)*M / p := by
  have hsum : start r c e + len p r c e ≤ target p r c e + 1 := by
    cases e <;> simp only [start, len, target, cut] <;> omega
  have h := complementary_tags f (start r c e) (len p r c e) (target p r c e) hsum hM hf
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have h' := div_le_div_of_nonneg_right h hp.le
  rw [← abs_of_pos hp] at h'
  rw [← abs_div] at h'
  rw [abs_of_pos hp] at h'
  convert h' using 1
  congr 2
  ring

end Erdos66.TagAverage
