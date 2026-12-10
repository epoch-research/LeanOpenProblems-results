import Submission.EGBackupTimes
import Submission.EGBackupRounds

/-!
# Global dyadic accounting of extraction and compression

Choosing all constants before the induction, so all closures below hold uniformly for every
finite vertex type. The potential on a support of size `n` at exponent `t` consists of a linear
base fee and a multiple of `reserve n t`. Prefix subtractions pay for long cycles and rounding;
losing vertices at a large peak pays for all bank costs in that prefix.
-/

namespace Erdos184.EG.BackupLedger
set_option exponentiation.threshold 12000
open Finset
universe u

private lemma double_cap (q : ℕ) :
    2 * (2 ^ q : ℕ) ^ 10000 ≤ (2 ^ (q + 1)) ^ 10000 := by
  rw [pow_succ 2 q, mul_pow, Nat.mul_comm 2 ((2 ^ q) ^ 10000)]
  exact Nat.mul_le_mul_left _ (Nat.le_pow (by decide))

/-- A bound at fixed initial exponent, retaining the dyadic reserves needed for recursive calls. -/
private theorem at_scale {V : Type u} {A C K L Cd Td Cc Tc Ta : ℕ}
    (hK : 1 ≤ K) (hI : ∀ t L, 10000 ≤ L → Nonempty (Itinerary t L K))
    (hL : 10000 ≤ L) (hDa : Ta ≤ 2 ^ L) (hDd : Td ≤ 2 ^ L) (hDc : Tc ≤ 2 ^ L)
    (hCterm : (2 ^ L) ^ 10000 + (8 * Cd) * (3 * K) ≤ C)
    (hCbig : (Cc + (8 * Cd) * (4 * K)) * Cc ≤ C)
    (hA : (8 * Cd) * (4 * K) + 2 ≤ A)
    (ha : Extracts V Ta) (hd : DenseBound V Cd Td) (hc : Compresses V Cc Tc) (t : ℕ)
    (S : Finset V) (E : Edges V) (hl : Loopless E) (hs : Supported E S)
    (hcap : E.card ≤ S.card * (2 ^ t) ^ 10000) :
    cost E ≤ C * S.card + A * reserve S.card t := by
  classical
  induction t using Nat.strong_induction_on generalizing S E with
  | h t ih =>
    obtain ⟨I⟩ := hI t L hL
    have hD (X) (hX : X ≤ 2 ^ L) (i) (hi : i < I.count) : X ≤ 2 ^ I.time i :=
      hX.trans (Nat.pow_le_pow_right (by decide) (I.active i hi))
    have hAb : 2 ≤ A := (Nat.le_add_left _ _).trans hA
    have base (t₁ : ℕ) (ht₁ : t₁ ≤ L) : S.card * (2 ^ t₁) ^ 10000 ≤ (2 ^ L) ^ 10000 * S.card := by
      rw [mul_comm S.card]; gcongr; decide
    by_cases hempty : I.count = 0
    · have h := I.done_
      rw [hempty, I.start] at h
      apply (cost_le_card E).trans (hcap.trans ((base _ h.le).trans ?_))
      exact (Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans hCterm)).trans (Nat.le_add_right ..)
    obtain ⟨run⟩ := I.exists_run ha hDa hl hs hcap
    obtain ⟨j, hj, hterm | hpeak⟩ :=
      exists_peak_prefix run.u (Nat.pos_of_ne_zero hempty) hK (fun i hi ↦ run.u_le hi)
    · have hcost := run.cost_prefix hd (hD _ hDd) (le_refl I.count)
      have h₁ := (cost_le_card _).trans ((run.cap _ le_rfl).trans (base _ I.done_.le))
      have h₂ := Nat.mul_le_mul_left (8 * Cd) hterm.2
      have h₃ := I.prefix_le_reserve S.card (le_refl I.count)
      calc
        cost E ≤ _ := hcost
        _ ≤ (2 ^ L) ^ 10000 * S.card + (8 * Cd) * (3 * K * S.card) + reserve S.card t :=
          Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃
        _ = ((2^L)^10000 + (8 * Cd)*(3*K))*S.card + 1 * reserve S.card t := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ hCterm) (Nat.mul_le_mul_right _ (by omega))
    · let r := j + K + 1
      have hr : r ≤ I.count := hpeak.1
      have hjr : j < r := by dsimp [r]; omega
      let t' := I.time r + 1
      have ht' : t' < t := by have := I.time_bounds hjr hr; dsimp [t']; omega
      let Q := ∑ i ∈ range r, S.card / 2 ^ I.time i
      have hq : S.card / 2 ^ I.time j ≤ Q := single_le_sum_of_canonicallyOrdered (f := fun i ↦ S.card / 2 ^ I.time i) (mem_range.mpr hjr)
      let B := (8 * Cd) * (4 * K)
      have hb : (8 * Cd) * (∑ i ∈ range r, run.u i) ≤ B * run.u j := by
        simpa only [B, Nat.mul_assoc, r] using Nat.mul_le_mul_left (8*Cd) hpeak.2
      by_cases hsmall : run.u j * 2 ^ I.time j ≤ S.card
      · have huq := ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hsmall).trans hq
        have hprefix := run.cost_prefix hd (hD _ hDd) hr
        have hrec := ih t' ht' S (run.w r) (run.loop r hr) (run.supp r hr) <|
          (run.cap r hr).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (I.time r) 1)) _))
        have hbudget := I.reserve_add_prefix_le S.card (Nat.zero_lt_of_lt hjr) hr
        calc
          cost E ≤ _ := hprefix
          _ ≤ (C * S.card + A * reserve S.card t') + B * Q + Q := by
            exact Nat.add_le_add_right (Nat.add_le_add hrec (hb.trans (Nat.mul_le_mul_left _ huq))) _
          _ = C * S.card + (A * reserve S.card t' + (B+1) * Q) := by ring
          _ ≤ C * S.card + (A * reserve S.card t' + A * Q) := by
            apply Nat.add_le_add_left _; apply Nat.add_le_add_left _
            exact Nat.mul_le_mul_right _ ((by dsimp [B]; omega) : B+1 ≤ A)
          _ = C * S.card + A * (reserve S.card t' + Q) := by ring
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbudget) _
      · obtain ⟨S', E', hnle, hhalf, hsave, hs', hl', he', hjoin⟩ :=
          run.compress_at hc hjr hr (hD _ hDc j hj) (I.weak_window run hpeak.1) (Nat.lt_of_not_ge hsmall)
        have hprefix := run.cost_prefix_skip hd (hD _ hDd) hjr hr
        have hcap' : E'.card ≤ S'.card * (2 ^ t') ^ 10000 := calc
          E'.card ≤ S.card * (2 ^ I.time r) ^ 10000 := he'.trans (run.cap r hr)
          _ ≤ (2 * S'.card) * (2 ^ I.time r) ^ 10000 := Nat.mul_le_mul_right _ hhalf
          _ = S'.card * (2 * (2 ^ I.time r) ^ 10000) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (double_cap _)
        have hrec := ih t' ht' S' E' hl' hs' hcap'
        have hbank : (Cc + B) * run.u j ≤ C * (S.card - S'.card) := calc
          _ ≤ (Cc + B) * (Cc * (S.card - S'.card)) := Nat.mul_le_mul_left _ hsave
          _ = ((Cc + B) * Cc) * _ := by rw [Nat.mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_right _ hCbig
        have hbudget := I.reserve_add_prefix_le_of_le hnle (Nat.zero_lt_of_lt hjr) hr (rfl : t' = _)
        calc
          cost E ≤ _ := hprefix
          _ ≤ (cost E' + Cc * run.u j + Q) + B * run.u j + Q := by
            exact Nat.add_le_add_right (Nat.add_le_add (hjoin.trans (Nat.add_le_add_left hq _)) hb) _
          _ ≤ (C * S'.card + A * reserve S'.card t' + Cc * run.u j + Q) + B * run.u j + Q := by
            gcongr
          _ = C * S'.card + (Cc+B) * run.u j + (A * reserve S'.card t' + 2*Q) := by ring
          _ ≤ C * S'.card + C*(S.card-S'.card) + (A*reserve S'.card t' + A*Q) := by
            exact Nat.add_le_add (Nat.add_le_add_left hbank _) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hAb) _)
          _ = C * S.card + A * (reserve S'.card t' + Q) := by
            rw [←Nat.mul_add, Nat.add_sub_of_le hnle, Nat.mul_add A]
          _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbudget) _

/-- Uniform cost theorem, given the three graph-theoretic oracles with uniform parameters. -/
theorem linear_of_oracles {Cd Td Cc Tc Ta : ℕ}
    (ha : ∀ {V : Type u} [Fintype V], Extracts V Ta)
    (hd : ∀ {V : Type u} [Fintype V], DenseBound V Cd Td)
    (hc : ∀ {V : Type u} [Fintype V], Compresses V Cc Tc) :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (S : Finset V) (E : Edges V),
      Loopless E → Supported E S → cost E ≤ C * S.card := by
  classical
  obtain ⟨K, hK, hI⟩ := exists_itinerary
  let L := 10000 + Ta + Td + Tc
  let C := ((2^L)^10000+(8*Cd)*(3*K)) + ((Cc+(8*Cd)*(4*K))*Cc)
  let A := (8*Cd)*(4*K)+2
  refine ⟨C+A*2, ?_⟩
  intro V _ S E hl hs
  have hL₀ : 10000 ≤ L := by dsimp [L]; omega
  have hu : L ≤ 2^L := Nat.lt_two_pow_self.le
  have hpow := Nat.le_pow (a := 2 ^ S.card) (by decide : 0 < 10000)
  have hcap : E.card ≤ S.card * (2^S.card)^10000 :=
    hs.card_le_sq.trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.lt_two_pow_self.le.trans hpow))
  have hcap' := at_scale hK hI hL₀
    (((by dsimp [L]; omega) : Ta ≤ L).trans hu) (((by dsimp [L]; omega) : Td ≤ L).trans hu)
    (((by dsimp [L]; omega) : Tc ≤ L).trans hu) (show _ ≤ C from Nat.le_add_right ..)
    (show _ ≤ C from Nat.le_add_left ..) (show _ ≤ A from le_rfl) ha hd hc S.card S E hl hs hcap
  calc
    cost E ≤ _ := hcap'
    _ ≤ C * S.card + A * (2 * S.card) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (reserve_le ..)) _
    _ = _ := by ring

end Erdos184.EG.BackupLedger
