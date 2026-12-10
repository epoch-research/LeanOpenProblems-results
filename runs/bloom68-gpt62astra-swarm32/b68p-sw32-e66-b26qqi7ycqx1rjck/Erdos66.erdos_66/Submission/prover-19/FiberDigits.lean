import Submission.Chart

/-! # Digit boxes describing the physical support-key fibers -/

namespace Erdos66.Roll.Chart

open Finset
variable (c : Chart)

/-- Natural quotient recursion from the positional expansion. -/
theorem quotient_step (a j : ℕ) : a / c.place j = c.digit a j + (c.slot j).r * (a / c.place (j+1)) := by
  simpa only [digit,place_succ,← Nat.div_div_eq_div_mul] using
    (Nat.mod_add_div (a / c.place j) (c.slot j).r).symm

theorem digit_mod_place {j h : ℕ} (hj : j < h) (a : ℕ) :
    c.digit (a % c.place h) j = c.digit a j := by
  simp only [digit,← Nat.mod_mul_right_div_self,← place_succ]
  rw [Nat.mod_mod_of_dvd _ (c.place_dvd (Nat.succ_le_of_lt hj))]

theorem digit_eq_of_quotient_eq {a b j k : ℕ} (hj : k ≤ j) (hab : a / c.place k = b / c.place k) :
    c.digit a j = c.digit b j := by
  obtain ⟨m,hm⟩ := c.place_dvd hj
  simp only [digit,hm,← Nat.div_div_eq_div_mul,hab]

/-- Digits between positions `lo` and `hi` plus the common high quotient determine the
quotient at position `lo`. -/
theorem quotient_eq_of_digits {lo hi a b : ℕ} (hh : lo ≤ hi)
    (h : a/c.place hi = b/c.place hi) (he : ∀ j, lo ≤ j → j < hi → c.digit a j = c.digit b j) :
    a/c.place lo = b/c.place lo := by
  induction hi, hh using Nat.le_induction with
  | base => exact h
  | succ i hi ih =>
    refine ih ?_ (fun j hj hji => he j hj (by omega))
    rw [c.quotient_step a i,c.quotient_step b i,he i hi (by omega),h]

/-- Digits in a low block determine exactly the prefix residue. -/
theorem mod_place_eq_iff_digits_eq {a b h : ℕ} : a % c.place h = b % c.place h ↔
    ∀ j < h, c.digit a j = c.digit b j := by
  constructor
  · intro H j hj
    rw [← c.digit_mod_place hj a,← c.digit_mod_place hj b,H]
  · intro H
    have H' := c.quotient_eq_of_digits (lo := 0) (hi := h) (a := a%c.place h) (b := b%c.place h)
      (Nat.zero_le _) (by simp [Nat.div_eq_of_lt (Nat.mod_lt _ (c.place_pos _))])
      (fun j _ hj => by rw [c.digit_mod_place hj a,c.digit_mod_place hj b]; exact H j hj)
    simpa using H'

/-- A key is physically realized if it supports at least one point (no Bernoulli activation
required). Target-edge finite supports can always be restricted to such keys. -/
def realized (k : Key) : Prop := ∃ a, c.inFiber k a

/-- For a fixed key the low prefix and high quotient encode singletons; each active local
digit ranges independently through precisely one label fiber. -/
def fiberAllows (k : Key) (j x : ℕ) : Prop :=
  if j < c.lo k.i then x = c.digit k.bot j
  else if j < c.hi k.i then (c.slot j).lab x = some (k.labels j)
  else x = c.digit (c.place (c.hi k.i)*k.top) j

theorem inFiber_properties {a k} (ha : c.inFiber k a) :
    0 < a ∧ c.stage a = k.i ∧ a / c.place (c.hi k.i) = k.top ∧ a % c.place (c.lo k.i) = k.bot ∧
    (∀ j ∈ c.active k.i, (c.slot j).lab (c.digit a j) = some (k.labels j)) ∧
    (∀ j ∉ c.active k.i, k.labels j = 0) := by
  obtain ⟨hs,e⟩ := c.key_eq_some.mp ha
  have ei := c.stage_of_mem_fiber ha
  have ha0 := hs.1
  have hs' := hs.2
  rw [ei] at e hs'
  refine ⟨ha0, ei, congrArg Key.top e, congrArg Key.bot e, ?_, ?_⟩
  · intro j hj
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (hs' j hj)
    have he := congrArg (fun k : Key => k.labels j) e
    simpa only [keyAt_labels,hj,if_true,hl,Option.getD_some,Option.some_inj] using he
  · intro j hj
    have he := congrArg (fun k : Key => k.labels j) e
    simpa [hj] using he.symm

theorem fiberAllows_of_mem {a k} (ha : c.inFiber k a) (j : ℕ) :
    c.fiberAllows k j (c.digit a j) := by
  obtain ⟨_,_,ht,hb,hl,_⟩ := c.inFiber_properties ha
  unfold fiberAllows
  split_ifs with H J
  · rw [← hb,c.digit_mod_place H a]
  · exact hl j (mem_Ico.mpr ⟨by omega,J⟩)
  · apply c.digit_eq_of_quotient_eq (by omega : c.hi k.i ≤ j)
    simpa [Nat.mul_div_cancel_left _ (c.place_pos _)] using ht

/-- Place boundaries are aligned with every lower-endpoint quotient.  Thus when
points have the same quotient at `hi ≤ i`, membership in stage `i` is identical. -/
theorem same_stage_of_same_cell {a b h i : ℕ} (hh : h ≤ i) (hab : a/c.place h = b/c.place h)
    (hb : 0 < b) (hi : c.stage b = i) : 0 < a ∧ c.stage a = i := by
  have hs := (c.stage_eq_iff hb).mp hi
  have eqdiv {j} (hj : h ≤ j) : a/c.place j = b/c.place j := by
    obtain ⟨m,hm⟩ := c.place_dvd hj
    simp only [hm,← Nat.div_div_eq_div_mul,hab]
  have ha : c.place i ≤ a := by
    have eb := (Nat.le_div_iff_mul_le (c.place_pos i)).mpr (by simpa using hs.1 : 1*c.place i ≤ b)
    rw [← eqdiv hh] at eb
    simpa using (Nat.le_div_iff_mul_le (c.place_pos i)).mp eb
  refine ⟨(c.place_pos i).trans_le ha, (c.stage_eq_iff ((c.place_pos i).trans_le ha)).mpr ⟨ha,?_⟩⟩
  have e := eqdiv (j := i+1) (by omega)
  rw [Nat.div_eq_of_lt hs.2] at e
  exact (Nat.div_eq_zero_iff_lt (c.place_pos _)).mp e

/-- Source of the slot-DP adapter. For `n < place d` and a realized key at a stage below `d`,
the true key fiber is exactly the restriction to a product of local digit tests. -/
theorem fiber_iff_box {n d k} (hn : n < c.place d) (hk : k.i < d) (hr : c.realized k) :
    c.inFiber k n ↔ ∀ j < d, c.fiberAllows k j (c.digit n j) := by
  refine ⟨fun H j _ => c.fiberAllows_of_mem H j, fun H => ?_⟩
  obtain ⟨a,ha⟩ := hr
  obtain ⟨ha0,hs,ht,hb,hlab,hz⟩ := c.inFiber_properties ha
  have had : a < c.place d := (c.lt_place_succ_stage a).trans_le (c.strictMono_place.monotone (by omega))
  have hhi := c.hhi k.i
  have hlo := c.hlo k.i
  have eqn {j} (hj : j < d) (h : j < c.lo k.i ∨ c.hi k.i ≤ j) : c.digit n j = c.digit a j := by
    have hd₁ := H j hj
    have hd₂ := c.fiberAllows_of_mem ha j
    rcases h with h | h
    · simp only [fiberAllows,h,if_true] at hd₁ hd₂
      exact hd₁.trans hd₂.symm
    · have hnlo : ¬j < c.lo k.i := by omega
      simp only [fiberAllows,hnlo,h.not_gt,if_false] at hd₁ hd₂
      exact hd₁.trans hd₂.symm
  have eqtop := c.quotient_eq_of_digits (lo := c.hi k.i) (hi := d) (a := n) (b := a) (by omega)
    (by rw [Nat.div_eq_of_lt hn,Nat.div_eq_of_lt had]) (fun j h₁ h₂ => eqn h₂ (Or.inr h₁))
  have eqbot : n % c.place (c.lo k.i) = a % c.place (c.lo k.i) :=
    c.mod_place_eq_iff_digits_eq.mpr fun j hj => eqn (by omega) (Or.inl hj)
  have eqact (j) (h : j ∈ c.active k.i) : (c.slot j).lab (c.digit n j) = some (k.labels j) := by
    obtain ⟨jlo,jhi⟩ := mem_Ico.mp h
    simpa only [fiberAllows,jlo.not_gt,jhi,if_true,if_false] using H j (by omega)
  obtain ⟨hnpos,hst⟩ := c.same_stage_of_same_cell hhi eqtop ha0 hs
  apply c.key_eq_some.mpr
  refine ⟨⟨hnpos,?_⟩,?_⟩
  · rw [hst]
    intro j hj
    rw [eqact j hj]; rfl
  · rw [hst]
    ext j
    · simp
    · exact eqtop.trans ht
    · exact eqbot.trans hb
    · by_cases hj : j ∈ c.active k.i
      · simp [hj,eqact j hj]
      · simp [hj,hz j hj]

end Erdos66.Roll.Chart
