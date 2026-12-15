import Submission.Graph
import Submission.MainCharge
import Submission.ModelCharge

/-! Bounding the allocation at either endpoint of an edge. -/
noncomputable section
namespace E821.Band
open Finset
open scoped BigOperators Classical

variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The empty subset is charged once for each `T`; the other subsets each pay
at most the uniform model bound. -/
private lemma bill_le (back : Bool) (l m B h n d : ℕ) (J K : ℝ)
    (s : b.Labels ι) (E : Finset b.Pr) (x : b.Res) (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (hl : 0 < l) (hc : l + m ≤ Fintype.card ι) (hd : l + m ≤ d) (hh : 0 < h)
    (hhB : h ≤ B) (hok : b.RangeOK B n d) :
    b.bill back l m B h (1+1/J) K s E x ≤ billBound l m B d (Fintype.card ι) J K := by
  have hl' : l ≤ Fintype.card ι := by omega
  have hhp (p : ℕ) (hp : p ∈ b.P) : h < p := by
    have hb : 1 < B := lt_of_lt_of_le (by decide) hok.big
    calc
      h ≤ B := hhB
      _ = B^1 := (pow_one _).symm
      _ < B^201 := Nat.pow_lt_pow_right hb (by decide)
      _ ≤ p := hok.hmin p hp
  let C := (4:ℝ)^d * ((10*J*d)^(d+2) / (B:ℝ)^25)
  have hj := zero_lt_one.trans_le hJ
  have hC : 0 ≤ C := by unfold C; positivity
  unfold bill
  calc
    _ ≤ 𝔼 T ∈ slots ι l, ((4:ℝ)^l * b.charge back l B h (1+1/J) K T ∅ s E x + 2^m * C) := by
      refine expect_le_expect fun T hT => ?_
      refine expect_le (avoid_ne T (m := m) (by rwa [mem_slots.mp hT]))
        fun U hU => ?_
      calc
        _ ≤ ∑ I ∈ U.powerset, ((if I = ∅ then
              (4:ℝ)^l * b.charge back l B h (1+1/J) K T ∅ s E x else 0) + C) := by
          refine sum_le_sum fun I hI => ?_
          by_cases hi : I = ∅
          · subst I
            simp only [union_empty, mem_slots.mp hT, fee, if_true]
            exact le_add_of_nonneg_right hC
          rw [fee, if_neg hi, if_neg hi, zero_add]
          have hi' : I.card ≤ m := (card_le_card (mem_powerset.mp hI)).trans_eq (mem_avoid.mp hU).2
          have ha : (T ∪ I).card ≤ d := (card_union_le T I).trans
            ((Nat.add_le_add (mem_slots.mp hT).le hi').trans hd)
          refine (mul_le_mul_of_nonneg_left (b.modelCharge back l B h n d J s E x T I hJ hok
            (nonempty_iff_ne_empty.mpr hi) ha) (by positivity)).trans ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) (by positivity)
        _ = _ := by
          rw [sum_add_distrib, sum_ite_eq', if_pos (mem_powerset.mpr (empty_subset _)),
            sum_const, nsmul_eq_mul, card_powerset, (mem_avoid.mp hU).2, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const (slots_ne ι hl'), ← mul_expect]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (b.mainCharge back l B h J K s E x hJ hK hl hl' hh hhp) (by positivity)) le_rfl

/-- Collect all taxes at fixed `s`, support `E` and residue `x` before applying
the bound on the bill. -/
private lemma alloc_eq (back : Bool) (l m B h : ℕ) (v K t : ℝ)
    (f : b.Labels ι → b.Res → ℂ) :
    b.alloc back l m B h v K t f = (b.labels ι).r fun s =>
      ∑ E : Finset b.Pr, b.q.r fun x => b.bill back l m B h v K s E x *
        (b.dent t E x * ‖b.profile l f s E x‖^2) := by
  unfold alloc
  refine congrArg (b.labels ι).r (funext fun s => ?_)
  simp only [bill, expect_mul, sum_mul, Law.r_ex, Law.r_sum, ← expect_sum_comm]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  simp only [share, charge, payment, profile, ← Law.r_mul, ← Law.r_mul',
    mul_sum, sum_mul, ← Law.r_sum]
  rw [Law.r_comm]
  refine congrArg b.q.r (funext fun x => ?_)
  refine congrArg (b.labels ι).r (funext fun z => ?_)
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

/-- The uniform bill controls either allocation. The iid label weight cancels
both the external power of `L` and the loss from resetting the active primes. -/
theorem alloc_bound (back : Bool) (l m B h n d : ℕ) (J K t : ℝ)
    (f : b.Labels ι → b.Res → ℂ) (hJ : 1 ≤ J) (hK : 1 ≤ K) (ht : 1/2 ≤ t) (hu : t ≤ 2)
    (hN : 1 ≤ 2 * t ^ Fintype.card ι) (hl : 0 < l) (hc : l + m ≤ Fintype.card ι)
    (hd : l + m ≤ d) (hh : 0 < h) (hhB : h ≤ B) (hok : b.RangeOK B n d) :
    b.L ^ Fintype.card ι * b.alloc back l m B h (1+1/J) K t f ≤
      2 * Real.exp (10*b.L) * billBound l m B d (Fintype.card ι) J K * b.energy t f := by
  have ht₀ : 0 ≤ t := by linarith
  let C := billBound l m B d (Fintype.card ι) J K
  have hC : 0 ≤ C := by
    have hj := zero_lt_one.trans_le hJ
    have hk := zero_lt_one.trans_le hK
    unfold C billBound
    positivity
  rw [b.alloc_eq, Law.r, energy]
  conv_lhs => rw [mul_sum]
  conv_rhs => rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  have hpay : (∑ E : Finset b.Pr, b.q.r fun x => b.bill back l m B h (1+1/J) K s E x *
      (b.dent t E x * ‖b.profile l f s E x‖^2)) ≤
      C * (2 * Real.exp (10*b.L) * b.prod univ s * b.levels t (f s)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.profile_weighted_le l f s ht hu hN) hC)
    rw [mul_sum]
    refine sum_le_sum fun E _ => ?_
    rw [← Law.r_mul]
    refine b.q.mono fun x => mul_le_mul_of_nonneg_right
      (b.bill_le back l m B h n d J K s E x hJ hK hl hc hd hh hhB hok) ?_
    unfold dent
    positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpay ((b.labels ι).pos s))
    (pow_nonneg b.Lpos.le _)).trans_eq ?_
  rw [b.iid_W]
  unfold C
  field_simp [b.Lpos.ne', (b.prod_pos univ s).ne']

end E821.Band
