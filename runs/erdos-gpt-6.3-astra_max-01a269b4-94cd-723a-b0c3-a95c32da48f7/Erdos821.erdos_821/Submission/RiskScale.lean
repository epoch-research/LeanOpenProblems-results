import Submission.Risk
import Submission.Generic

/-! Uniform bounds for the exceptional collisions at the dyadic scales. -/
namespace E821.Band
open Finset Filter
open scoped Classical

private lemma risk_absorb {i j k m : ℕ} (hk : 0 < k) (hij : i < j) (hm : m ≤ k) :
    k^i * m ≤ k^j := by
  apply le_trans _ (Nat.pow_le_pow_right hk hij)
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ hm

private lemma risk_marks (b : Band) {u m : ℕ} (hu : 0 < u) (hm : u ≤ 2^m) :
    #(b.marks u) ≤ m := by
  refine le_trans (b := u.primeFactors.card) (card_le_card_of_injOn Subtype.val
    (fun p hp => Nat.mem_primeFactors.mpr ⟨b.pr p, (b.marks_mem u p).mp hp, hu.ne'⟩)
    Subtype.val_injective.injOn) ?_
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  exact (pow_card_le_prod _ (fun p : ℕ => p) 2
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans
      ((Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd _)).trans hm)

theorem risk_scale : ∀ᶠ k : ℕ in Filter.atTop,
    let B : ℕ := 2^(k^2)
    let P : ℝ := 2^(k^4)
    ∀ (b : Band) (l h Z : ℕ), (∀ p ∈ b.P, 2^(k^19) ≤ p) →
      (∀ p ∈ b.P, p < 2^(k^22)) → 1 ≤ h → h ≤ B → 2^(k^199) ≤ Z →
      Z ≤ 2^(k^201) → b.RiskOK (Fin k) P l B h Z := by
  filter_upwards [eventually_ge_atTop 1000] with k hk
  intro B P b l h Z hmin hmax hh hhB hZ hZ'
  let Q : ℕ := 2^(k^4)
  have hk0 : 0 < k := by omega
  have hB : 0 < B := by unfold B; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  have hBQ : B^60 < Q := by
    dsimp only [B, Q]
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right (by decide)
    exact (Nat.mul_lt_mul_of_pos_left (show 60 < k by omega) (by positivity)).trans_le
      (risk_absorb hk0 (by decide) le_rfl)
  have hY : Q^200 ≤ 2^(k^19) := by
    unfold Q
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (risk_absorb hk0 (by decide) (by omega))
  have hYZ : 2^(k^19) ≤ Z := (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right hk0 (by decide : 19 ≤ 199))).trans hZ
  have hhY : h < 2^(k^19) :=
    ((hhB.trans (Nat.le_pow (by decide))).trans_lt hBQ).trans_le
      ((Nat.le_pow (by decide)).trans hY)
  -- The polynomial base for the markers also controls the generic union bound.
  have ht : 205 * (k+1) ≤ k^2 := by
    have t := Nat.mul_le_mul_left k (show 410 ≤ k by omega)
    rw [← pow_two] at t
    omega
  have hpoly : (k^205)^(k+1) ≤ Q := by
    rw [← pow_mul]
    calc
      _ ≤ k^(k^2) := Nat.pow_le_pow_right hk0 ht
      _ ≤ (2^k)^(k^2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ Q := by
        rw [← pow_mul, mul_comm k]
        exact Nat.pow_le_pow_right (by decide) (risk_absorb hk0 (by decide) le_rfl)
  have h205 : k^205 ≤ Q := (Nat.le_pow (by omega)).trans hpoly
  have hkQ : k ≤ Q := (Nat.le_pow (by decide)).trans h205
  rw [show P = (Q : ℝ) by simp only [P, Q, Nat.cast_pow, Nat.cast_ofNat]]
  refine ⟨?_, hh.trans (hhY.le.trans hYZ), ?_, hh, hhY.le.trans hYZ, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact_mod_cast hk.trans hkQ
  · exact_mod_cast hY.trans hYZ
  · intro p hp
    exact_mod_cast hY.trans (hmin p hp)
  · exact fun p hp => hhY.trans_le (hmin p hp)
  · intro s T
    calc
      _ ≤ ∏ _i ∈ T, 2^(k^22) := prod_le_prod (fun _ _ => Nat.zero_le _)
        fun i _ => (hmax _ (s i).property).le
      _ = 2^(k^22 * T.card) := by rw [prod_const, ← pow_mul]
      _ ≤ 2^(k^199) := Nat.pow_le_pow_right (by decide)
        (risk_absorb hk0 (by decide) (by simpa using card_le_univ T))
      _ ≤ Z := hZ
  · rintro s I ⟨i, hi⟩
    have hp : 2^(k^19) ≤ b.prod I s := (hmin _ (s i).property).trans
      (Nat.le_of_dvd (b.prod_pos I s) (dvd_prod_of_mem (fun j => (s j : ℕ)) hi))
    norm_cast
    rw [rad, Nat.le_div_iff_mul_le (by positivity)]
    calc
      _ ≤ Q^150 * Q := Nat.mul_le_mul_left _ hBQ.le
      _ = Q^151 := (pow_succ Q 150).symm
      _ ≤ Q^200 := Nat.pow_le_pow_right hQ (by decide)
      _ ≤ 2^(k^19) := hY
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.le_log2 (b.prod_pos I s).ne').mpr hp)
  · have hc : B^40 < Q := (Nat.pow_le_pow_right hB (by decide : 40 ≤ 60)).trans_lt hBQ
    exact_mod_cast Nat.succ_le_of_lt hc
  · rw [Fintype.card_fin]
    exact_mod_cast hkQ
  · intro u hu huz
    have hm : #(b.marks u) ≤ 3 + k^201*2 := risk_marks b hu (calc
      _ ≤ 8*(2^(k^201))^2 := huz.trans (by gcongr)
      _ = 2^(3 + k^201*2) := by rw [pow_add, pow_mul]; rfl)
    have hbase : 1 + #(b.marks u) ≤ k^205 := by
      have ha : k^201 * 6 ≤ k^205 := risk_absorb hk0 (by decide) (by omega)
      have hb : 1 ≤ k^201 := Nat.one_le_pow _ _ hk0
      omega
    rw [Fintype.card_fin]
    exact_mod_cast (Nat.pow_le_pow_left hbase (k+1)).trans hpoly
  · refine (b.generic_rare (ι := Fin k) (2^(k^19)) (k^22) l (hh.trans hhY.le) hmin hmax).trans ?_
    rw [Fintype.card_fin, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    norm_cast
    have h10 : 2^(10*(k+1)) ≤ Q := Nat.pow_le_pow_right (by decide)
      (((Nat.mul_le_mul_right _ (by decide : 10 ≤ 205)).trans ht).trans
        (Nat.pow_le_pow_right hk0 (by decide)))
    have h22 : k^22+1 ≤ Q := Nat.succ_le_of_lt
      ((Nat.pow_lt_pow_right (by omega : 1 < k) (by decide : 22 < 205)).trans_le h205)
    calc
      _ ≤ Q * Q^4 * Q^150 := by gcongr
      _ = Q^155 := by rw [← pow_succ', ← pow_add]
      _ ≤ Q^200 := Nat.pow_le_pow_right hQ (by decide)
      _ ≤ _ := hY

end E821.Band
