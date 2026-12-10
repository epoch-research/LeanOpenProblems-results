import Mathlib

/-! Local valuation / residue calculations for Erdős problem 126. -/
noncomputable section
namespace Erdos126.Arith

open Nat

def plus (a b : ℕ) : ℕ := (a + b) / Nat.gcd a b
def minus (a b : ℕ) : ℕ := Nat.dist a b / Nat.gcd a b

def lab (p e a : ℕ) : ℕ × ZMod (p ^ e) := (a.factorization p, (ordCompl[p] a : ℕ))
def inv (p e : ℕ) (x : ℕ × ZMod (p ^ e)) := (x.1, -x.2)

theorem inv_involutive (p e : ℕ) : Function.Involutive (inv p e) := by
  rintro ⟨i, x⟩; simp [inv]

def start (p : ℕ) := if p = 2 then 2 else 1
def levels (B p : ℕ) : Finset ℕ := Finset.Icc (start p) B
def lost (p a b : ℕ) := if p = 2 ∧ a.factorization 2 = b.factorization 2 then 1 else 0

theorem start_pos (p : ℕ) : 0 < start p := by unfold start; split <;> decide

private def op (t : Bool) (a b : ℕ) := if t then a + b else Nat.dist a b
private def twist {R : Type*} [Neg R] (t : Bool) (x : R) := if t then -x else x

private theorem cast_rel_iff_dvd (m a b : ℕ) (t : Bool) :
    ((a : ZMod m) = twist t (b : ZMod m)) ↔ m ∣ op t a b := by
  cases t with
  | true =>
    simp only [twist, op, if_true]
    rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  | false =>
    simp only [twist, op, Bool.false_eq_true, if_false]
    rw [ZMod.natCast_eq_natCast_iff]
    rcases le_total a b with h | h
    · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.ModEq.comm, Nat.modEq_iff_dvd' h]

private theorem not_dvd_pair {p a b : ℕ} (hp : p.Prime) (hc : a.Coprime b)
    (h : p ∣ a ↔ p ∣ b) : ¬p ∣ a ∧ ¬p ∣ b := by
  have h' : ¬p ∣ a := by
    intro h0
    have h1 := Nat.dvd_gcd h0 (h.mp h0)
    rw [hc.gcd_eq_one] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  exact ⟨h', h'.imp h.mpr⟩

private theorem factor_same_of_coprime {p a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (h : a.factorization p = b.factorization p) : ¬p ∣ a ∧ ¬p ∣ b := by
  apply not_dvd_pair hp hc
  rw [hp.dvd_iff_one_le_factorization ha.ne', hp.dvd_iff_one_le_factorization hb.ne', h]

private theorem dvd_op_of_coprime {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (t : Bool) (hc : a.Coprime b) (h : p ^ e ∣ op t a b) : ¬p ∣ a ∧ ¬p ∣ b := by
  apply not_dvd_pair hp hc
  have h' := (cast_rel_iff_dvd p a b t).mpr ((dvd_pow_self p he.ne').trans h)
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, h']
  cases t <;> simp [twist]

private theorem shell_iff_coprime {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (t : Bool) :
    ((lab p e a).1 = (lab p e b).1 ∧ (lab p e a).2 = twist t (lab p e b).2) ↔
      p ^ e ∣ op t a b := by
  change (a.factorization p = b.factorization p ∧
      ((ordCompl[p] a : ℕ) : ZMod (p ^ e)) = twist t ((ordCompl[p] b : ℕ) : ZMod (p ^ e))) ↔ _
  constructor
  · rintro ⟨hf, h⟩
    obtain ⟨hna, hnb⟩ := factor_same_of_coprime hp ha hb hc hf
    rwa [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hp).mpr (.inr hna),
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd b hp).mpr (.inr hnb), cast_rel_iff_dvd] at h
  · intro h
    obtain ⟨hna, hnb⟩ := dvd_op_of_coprime hp he t hc h
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hp).mpr (.inr hna),
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd b hp).mpr (.inr hnb), cast_rel_iff_dvd,
      Nat.factorization_eq_zero_of_not_dvd hna, Nat.factorization_eq_zero_of_not_dvd hnb]
    exact ⟨rfl, h⟩

private theorem op_mul (g a b : ℕ) (t : Bool) : op t (g * a) (g * b) = g * op t a b := by
  cases t <;> simp [op, Nat.mul_add, Nat.dist_mul_left]

private theorem shell_iff {p e a b : ℕ} (hp : p.Prime) (he : 0 < e)
    (ha : 0 < a) (hb : 0 < b) (t : Bool) :
    ((lab p e a).1 = (lab p e b).1 ∧ (lab p e a).2 = twist t (lab p e b).2) ↔
      p ^ e ∣ op t a b / Nat.gcd a b := by
  let g := Nat.gcd a b
  let x := a / g
  let y := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ha hga) hg
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hb hgb) hg
  have hx' : g * x = a := Nat.mul_div_cancel' hga
  have hy' : g * y = b := Nat.mul_div_cancel' hgb
  have hc : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hunit : IsUnit ((ordCompl[p] g : ℕ) : ZMod (p ^ e)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_ordCompl hp hg.ne').symm.pow_right e)
  change _ ↔ p ^ e ∣ op t a b / g
  rw [← hx', ← hy', op_mul, Nat.mul_div_cancel_left _ hg, ← shell_iff_coprime hp he hx hy hc t]
  simp only [lab, Nat.ordCompl_mul, Nat.cast_mul]
  simp only [Nat.factorization_mul hg.ne' hx.ne', Nat.factorization_mul hg.ne' hy.ne',
    Finsupp.add_apply, Nat.add_left_cancel_iff]
  cases t <;> simp only [twist, Bool.false_eq_true, if_false, if_true,
    ← mul_neg, hunit.mul_right_inj]

theorem lab_opp_iff {p e a b : ℕ} (hp : p.Prime) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) :
    lab p e a = inv p e (lab p e b) ↔ p ^ e ∣ plus a b := by
  simpa [lab, inv, op, plus, twist] using shell_iff hp he ha hb true

theorem lab_same_iff {p e a b : ℕ} (hp : p.Prime) (he : 0 < e) (ha : 0 < a) (hb : 0 < b) :
    lab p e a = lab p e b ↔ p ^ e ∣ minus a b := by
  simpa [lab, op, minus, twist] using shell_iff hp he ha hb false

private def low (p a : ℕ) : ZMod (p ^ start p) := (lab p (start p) a).2

def sign (p a : ℕ) : Bool := decide ((low p a).val < (-low p a).val)

private theorem low_ne_neg {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : low p a ≠ -low p a := by
  intro h
  have h1 : p ^ start p ∣ op true (ordCompl[p] a) (ordCompl[p] a) :=
    (cast_rel_iff_dvd _ _ _ true).mp h
  have h2 : p ^ start p ∣ 2 * ordCompl[p] a := by simpa [op, two_mul] using h1
  have h3 : p ^ start p ∣ 2 :=
    ((Nat.coprime_ordCompl hp ha.ne').pow_left _).dvd_of_dvd_mul_right h2
  have h4 := Nat.le_of_dvd (by decide : 0 < 2) h3
  by_cases h5 : p = 2
  · subst p; norm_num [start] at h4
  · simp [start, h5] at h4; have := hp.two_le; omega

theorem sign_eq_of_same {p e a b : ℕ} (he : start p ≤ e) (h : lab p e a = lab p e b) :
    sign p a = sign p b := by
  let f := ZMod.castHom (pow_dvd_pow p he) (ZMod (p ^ start p))
  have h1 : low p a = low p b := by
    simpa only [lab, low, map_natCast] using congrArg f (congrArg Prod.snd h)
  simp [sign, h1]

theorem sign_ne_of_opp {p e a b : ℕ} (hp : p.Prime) (he : start p ≤ e) (hb : 0 < b)
    (h : lab p e a = inv p e (lab p e b)) : sign p a ≠ sign p b := by
  let f := ZMod.castHom (pow_dvd_pow p he) (ZMod (p ^ start p))
  have h1 : low p a = -low p b := by
    simpa only [lab, low, inv, map_natCast, map_neg] using congrArg f (congrArg Prod.snd h)
  have : NeZero (p ^ start p) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd := (ZMod.val_injective _).ne (low_ne_neg hp hb)
  rcases lt_or_gt_of_ne hd with hh | hh
  · simp [sign, h1, hh, hh.asymm]
  · simp [sign, h1, hh, hh.asymm]

private theorem gcd_dvd_dist (a b : ℕ) : a.gcd b ∣ Nat.dist a b := by
  rcases le_total a b with hab | hab
  · rw [Nat.dist_eq_sub_of_le hab]; exact Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
  · rw [Nat.dist_eq_sub_of_le_right hab]; exact Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem plus_pos {a b : ℕ} (ha : 0 < a) : 0 < plus a b := by
  apply Nat.div_pos _ (Nat.gcd_pos_of_pos_left b ha)
  exact le_trans (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (by omega)

theorem minus_pos {a b : ℕ} (ha : 0 < a) (hab : a ≠ b) : 0 < minus a b :=
  Nat.div_pos (Nat.le_of_dvd (Nat.dist_pos_of_ne hab) (gcd_dvd_dist a b))
    (Nat.gcd_pos_of_pos_left b ha)

private theorem zmod2_unit (a : ℕ) (ha : 0 < a) :
    ((ordCompl[2] a : ℕ) : ZMod 2) = 1 := by
  rw [ZMod.natCast_eq_one_iff_odd, ← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact Nat.not_dvd_ordCompl Nat.prime_two ha.ne'

private theorem two_dvd_plus {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ∣ plus a b ↔ a.factorization 2 = b.factorization 2 := by
  have h := lab_opp_iff (e := 1) Nat.prime_two (by decide) ha hb
  simpa [lab, inv, zmod2_unit a ha, zmod2_unit b hb, show (-(1:ZMod 2))=1 by decide] using h.symm

private theorem two_dvd_minus {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ∣ minus a b ↔ a.factorization 2 = b.factorization 2 := by
  have h := lab_same_iff (e := 1) Nat.prime_two (by decide) ha hb
  simpa [lab, zmod2_unit a ha, zmod2_unit b hb] using h.symm

private theorem sum_levels {p m B a b : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hB : m.factorization p ≤ B) (h2 : 2 ∣ m ↔ a.factorization 2 = b.factorization 2) :
    (∑ e ∈ levels B p, (if p ^ e ∣ m then 1 else 0 : ℝ)) =
      (m.factorization p : ℝ) - (lost p a b : ℝ) := by
  rw [Finset.sum_boole]
  have hF : {e ∈ levels B p | p ^ e ∣ m} = Finset.Icc (start p) (m.factorization p) := by
    ext e; simp [levels, hp.pow_dvd_iff_le_factorization hm]; omega
  rw [hF, Nat.card_Icc]
  by_cases h : p = 2
  · subst p; rw [start, if_pos rfl]; simp only [lost, true_and, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    by_cases hv : a.factorization 2 = b.factorization 2
    · have hf : 1 ≤ m.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hm).mp (h2.mpr hv)
      simp [hv, Nat.cast_sub hf]
    · have hf := Nat.factorization_eq_zero_of_not_dvd (h2.not.mpr hv)
      simp [hv, hf]
  · simp [start, lost, h]

theorem sum_opp {p B a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hB : (plus a b).factorization p ≤ B) :
    (∑ e ∈ levels B p, (if lab p e a = inv p e (lab p e b) then 1 else 0 : ℝ)) =
      ((plus a b).factorization p : ℝ) - (lost p a b : ℝ) := by
  rw [← sum_levels hp (plus_pos ha).ne' hB (two_dvd_plus ha hb)]
  apply Finset.sum_congr rfl; intro e he
  simp only [lab_opp_iff hp ((start_pos p).trans_le (Finset.mem_Icc.mp he).1) ha hb]

theorem sum_same {p B a b : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hB : (minus a b).factorization p ≤ B) :
    (∑ e ∈ levels B p, (if lab p e a = lab p e b then 1 else 0 : ℝ)) =
      ((minus a b).factorization p : ℝ) - (lost p a b : ℝ) := by
  rw [← sum_levels hp (minus_pos ha hab).ne' hB (two_dvd_minus ha hb)]
  apply Finset.sum_congr rfl; intro e he
  simp only [lab_same_iff hp ((start_pos p).trans_le (Finset.mem_Icc.mp he).1) ha hb]

end Erdos126.Arith
