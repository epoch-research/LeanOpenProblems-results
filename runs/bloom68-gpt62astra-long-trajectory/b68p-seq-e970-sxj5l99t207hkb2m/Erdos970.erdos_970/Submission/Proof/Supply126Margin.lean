import Submission.Proof.Supply126Scales
import Submission.Proof.Supply126Columns

/-! # Geometric power margin after optional defect division; restricted banks -/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

theorem fullBank_prime {L a b : ℝ} {p : ℕ} (hp : p ∈ fullBank L a b) : p.Prime := (mem_band.mp (mem_filter.mp hp).1).1

theorem fullBank_card {L a b : ℝ} {A : Finset ℕ} (h : A ⊆ fullBank L a b) (hL : 0 ≤ L) :
    (A.card:ℝ) ≤ L^b := by
  have hh : A ⊆ Ioc 0 ⌊L^b⌋₊ := by
    intro p hp; obtain ⟨pr,_,hu⟩ := mem_band.mp (mem_filter.mp (h hp)).1
    exact mem_Ioc.mpr ⟨pr.pos,Nat.le_floor hu⟩
  have hc : A.card ≤ ⌊L^b⌋₊ := by simpa using card_le_card hh
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (rpow_nonneg hL _))

/-- `X` stands for `sqrt T`, `t ≤ N^u` may be the optional forced prime.
One power gap suffices, with no fixed-power bound on the *number* of defects. -/
theorem eventually_power_margin (k : ℝ) {x u η : ℝ} (gap : u+η < x) :
    ∀ᶠ N : ℝ in atTop, ∀ (X : ℝ) (q t : ℕ), N^x ≤ X → q.Prime →
      (q:ℝ) ≤ (log N)^k → 0<t → (t:ℝ) ≤ N^u → N^η ≤ X/(base q:ℝ)/t := by
  have small := (isLittleO_log_rpow_rpow_atTop k (sub_pos.mpr gap)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [small,eventually_gt_atTop (1:ℝ)] with N h hN
  intro X q t hX hq hq' ht htu
  have hn := zero_lt_one.trans hN
  simp only [Real.norm_of_nonneg (rpow_nonneg (log_pos hN).le _),Real.norm_of_nonneg (rpow_nonneg hn.le _),one_mul] at h
  have hb : (0:ℝ)< base q := by exact_mod_cast base_pos q
  have hbase := (Nat.cast_le.mpr (in_prime_dyad hq.ne_zero).1 : (base q:ℝ)≤q).trans (hq'.trans h)
  rw [le_div_iff₀ (Nat.cast_pos.mpr ht),le_div_iff₀ hb]
  calc _ ≤ N^η*N^u*N^(x-(u+η)) := mul_le_mul (mul_le_mul_of_nonneg_left htu (rpow_nonneg hn.le _)) hbase hb.le (by positivity)
       _ = N^x := by rw [← rpow_add hn,← rpow_add hn]; congr 1; ring
       _ ≤ _ := hX

/-- From complete target/slot banks to the *finite* admissibility certificate,
uniformly in masks, defect vetoes and all large cofactor dyads. The slot loss
condition is on the allowed bank only (selected primes need not be typical). -/
theorem eventually_admissible {M α B η : ℝ} {r : ℕ} (hM : 0<M) (ha : 0<α)
    (hB : 40*(r:ℝ) ≤ log B) (hB₀ : 0<B) (hr : 1 ≤ r) (hη : 0<η) :
    ∀ᶠ N : ℝ in atTop, let L := log N; let T := fullBank L M (2*M); let S₀ := fullBank L α (α*B)
      ∀ (D S : Finset ℕ), S ⊆ S₀ → (32*(r:ℝ) ≤ recip S ∨ recip (S₀ \ S) ≤ 6*(r:ℝ)) → recip D ≤ 1/1000 →
        ∀ V : ℕ, N^η ≤ V → Admissible T D S r V := by
  let k := max (2*M) (α*B)
  filter_upwards [tendsto_log_atTop.eventually (target_bank hM),tendsto_log_atTop.eventually (slot_bank ha hr hB hB₀),
    eventually_rounding k hη,tendsto_log_atTop.eventually_ge_atTop 1] with N hT hS hm hL
  dsimp only
  intro D S hs loss hD V hV
  let L := log N; let T := fullBank L M (2*M); let S₀ := fullBank L α (α*B)
  have sum : recip (S₀ \ S) + recip S = recip S₀ := sum_sdiff hs
  have hh := hm T S V hV
    ((fullBank_card (L := L) (a := M) (b := 2*M) Subset.rfl (zero_le_one.trans hL)).trans
      (rpow_le_rpow_of_exponent_le hL (le_max_left ..)))
    ((fullBank_card hs (zero_le_one.trans hL)).trans (rpow_le_rpow_of_exponent_le hL (le_max_right ..)))
  change 38*(r:ℝ) ≤ recip S₀ at hS; change 32*(r:ℝ) ≤ recip S ∨ recip (S₀ \ S) ≤ 6*(r:ℝ) at loss
  exact ⟨fun _ hp => fullBank_prime (hs hp),hT.2.2,hr,loss.elim id (fun hl => by linarith only [sum,hl,hS]),hT.2.1,hD,hh.1,hh.2⟩

/-- Construct the separation hypotheses from endpoints. The sentinel `{1}`
is treated separately from true defect primes by `Banks.poles`. -/
theorem physical_banks {L M α B : ℝ} (hL : 1 ≤ L) (sep : α*B ≤ M) {D S Q P : Finset ℕ}
    (hd : ∀ t ∈ D, t.Prime ∧ L^(2*M) < (t:ℝ)) (hM : 0 ≤ M)
    (hs : S ⊆ fullBank L α (α*B)) (hq : Q ⊆ fullBank L M (2*M)) (ht : P={1} ∨ P⊆D) :
    Banks (fullBank L M (2*M)) D S Q P := by
  refine ⟨fun _ => fullBank_prime,fun _ h => (hd _ h).1,fun _ h => fullBank_prime (hs h),hq,ht,?_,?_,?_⟩ <;>
    apply disjoint_left.mpr <;> intro p hp hp'
  · exact not_lt_of_ge (mem_band.mp (mem_filter.mp hp).1).2.2 (hd p hp').2
  · exact not_lt_of_ge (((mem_band.mp (mem_filter.mp (hs hp)).1).2.2).trans
      (rpow_le_rpow_of_exponent_le hL sep)) (mem_band.mp (mem_filter.mp hp').1).2.1
  · exact not_lt_of_ge (((mem_band.mp (mem_filter.mp (hs hp)).1).2.2).trans
      (rpow_le_rpow_of_exponent_le hL (by linarith : α*B ≤ 2*M))) (hd p hp').2

end
end Erdos970.Research.Supply126
