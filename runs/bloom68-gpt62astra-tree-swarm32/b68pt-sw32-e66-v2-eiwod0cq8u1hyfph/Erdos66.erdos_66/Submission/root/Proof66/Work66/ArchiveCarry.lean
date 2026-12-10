import Submission.Proof66.Work66.PeriodMean

/-! Archive prefix carries and tags at the bottom of a mixed-radix word. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66.Period
open Finset

/-- A particular residue class in an arbitrary interval has mass within one integer of its mean. -/
lemma residue_sum_bounds {J j : ℕ} (hj : j < J) (s n : ℕ) :
    (n:ℝ)/J - 1 ≤ sumFrom (fun x => if x % J = j then 1 else 0) s n ∧
    sumFrom (fun x => if x % J = j then 1 else 0) s n ≤ (n:ℝ)/J + 1 := by
  let f : ℕ → ℝ := fun x => if x % J = j then 1 else 0
  have hJ : 0 < J := by omega
  have hJR : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hfull : sumFrom f 0 J = 1 := by
    have H : ∀ i ∈ range J, f (0+i) = if i = j then 1 else 0 := by
      intro i hi; simp [f,Nat.mod_eq_of_lt (mem_range.mp hi)]
    unfold sumFrom
    rw [sum_congr rfl H]; simp [hj]
  have hp : Function.Periodic f J := fun i => by simp [f]
  have h := periodic_weight_bounds (P:=J) (s:=s) (n:=n) (f:=f) (w:=fun _ => 1)
    (l:=1) (u:=1) (U:=1) (ρₗ:=1/J) (ρᵤ:=1/J) hJ (fun i => by simp [f]; split <;> norm_num) hp (fun _ => zero_le_one)
    zero_le_one zero_le_one (by positivity) (by positivity) zero_le_one (fun _ _ => le_rfl)
    (by rw [hfull]; simp [ne_of_gt hJR]) (by rw [hfull]; simp [ne_of_gt hJR]) (by simp)
  simp only [mul_one,one_mul,sumFrom, sum_const, card_range,nsmul_eq_mul] at h
  change (n:ℝ)/J - 1 ≤ ∑ i ∈ range n, f (s+i) ∧ _
  have e : ((n:ℝ)-J)*(1/J) = (n:ℝ)/J-1 := by field_simp
  constructor
  · rw [mul_comm, e] at h; exact h.1
  · exact h.2.trans_eq (by field_simp [ne_of_gt hJR])

/-- Bottom digit of the partner, under modular addition with target digit `u`. -/
def mate (L u a : ℕ) : ℕ := if a≤u then u-a else L+u-a

def overflow (u a : ℕ) : Bool := decide (u<a)

lemma mate_lt {L u a : ℕ} (hu : u<L) (ha : a<L) : mate L u a < L := by unfold mate; split <;> omega

lemma mate_eq_iff {L u a b : ℕ} (hu : u<L) (ha : a<L) (hb : b<L) :
    mate L u a = b ↔ (a+b)%L=u := by
  have hL : 0 < L := by omega
  have hm: (a+b)%L = if a+b<L then a+b else a+b-L := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · have e : a+b = a+b-L+L := by omega
      rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (show a+b-L<L by omega)]
      omega
  rw [hm]; unfold mate; split <;> split <;> omega

lemma mate_add (L u a : ℕ) (ha : a < L) :
    a + mate L u a = u + (if overflow u a = true then L else 0) := by
  unfold mate overflow; split <;> simp_all <;> omega

/-- Number of low choices of a given tag with prescribed outgoing carry. -/
noncomputable def archiveWeight (L J j u : ℕ) (c : Bool) : ℝ :=
  ∑ a ∈ range L, if a % J = j ∧ overflow u a = c then 1 else 0

def archiveLen (L u : ℕ) (c : Bool) : ℕ := if c then L-(u+1) else u+1

lemma archiveWeight_eq (L J j u : ℕ) (hu : u < L) (c : Bool) :
    archiveWeight L J j u c =
    sumFrom (fun a => if a % J = j then 1 else 0) (if c then u+1 else 0) (archiveLen L u c) := by
  rw [archiveWeight]
  have e : L = u+1 + (L-(u+1)) := by omega
  nth_rw 1 [e]; rw [sum_range_add]
  cases c <;> simp only [archiveLen, Bool.false_eq_true, if_false, if_true, sumFrom]
  · simp only [Nat.zero_add]
    have E : ∀ a∈range (u+1), (if a%J=j ∧ overflow u a = false then (1:ℝ) else 0) = (if a%J=j then 1 else 0) := by
      intro a ha; have : ¬u<a := by have := mem_range.mp ha; omega
      simp [overflow,this]
    simp_rw [sum_congr rfl E]
    have H (a : ℕ) : overflow u (u+1+a) = true := by simp [overflow]; omega
    simp [H]
  · have E : ∀ a∈range (u+1), (if a%J=j ∧ overflow u a = true then (1:ℝ) else 0) = 0 := by
      intro a ha; have : ¬u<a := by have := mem_range.mp ha; omega
      simp [overflow,this]
    simp_rw [sum_congr rfl E]
    have H (a : ℕ) : overflow u (u+1+a) = true := by simp [overflow]; omega
    simp [H]

/-- Per-carry sandwich independent of the tag, with nonnegative lower weight. -/
lemma archiveWeight_bounds {L J u j : ℕ} (hu : u<L) (hj : j<J) (c : Bool) :
    max 0 ((archiveLen L u c:ℝ)/J-1) ≤ archiveWeight L J j u c ∧
    archiveWeight L J j u c ≤ (archiveLen L u c:ℝ)/J+1 := by
  rw [archiveWeight_eq _ _ _ _ hu]
  have H := residue_sum_bounds hj (if c then u+1 else 0) (archiveLen L u c)
  exact ⟨max_le (sumFrom_nonneg (fun i => by split <;> norm_num) _ _) H.1,H.2⟩

end Erdos66.Period
