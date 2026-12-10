import Submission.E66CohortBirth
import Submission.E66CohortCell
/-! Direct uses of the infinite factory: the exact width window, near-site guards,
the physical dyadic window, and the new-x orientation of the cycle determinant. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort.Factory
open E66Layout E66Time Filter
variable {q : Requests} (F : Factory q)

theorem spacing_poly : PolyBound F.time.L := ⟨1,4,by simp [time]⟩

theorem near_dyads (z : Policy) : ∀ᶠ k : ℕ in atTop, ∀ a, nearStart k ≤ a → a < 2^(k+1) →
    let P := F.physical z
    (P.era a = P.era (nearStart k) ∨ P.era a = P.era (nearStart k)+1) ∧
      2^(depth k)*(P.layout (P.era a)).period ≤ nearStart k := by
  have h := F.time_geometry.eventually_near_dyads F.level_le F.shape_poly F.count_poly F.spacing_poly
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [h] with k hk a ha hb
  exact ⟨(hk a ha hb).1, (congrArg (2^(depth k)*·) (F.period_eq _)).le.trans (hk a ha hb).2⟩

/-- Every scale in the physical near band divides each endpoint guard,
including a tag acquired in the successor epoch. No assumed alignment. -/
theorem near_tag_guards (z : Policy) : ∀ᶠ k : ℕ in atTop, ∀ a, nearStart k ≤ a → a < 2^(k+1) →
    ∀ b, nearStart k ≤ b → b < 2^(k+1) → let P := F.physical z
      ∀ e ∈ (P.layout (P.era a)).links,
        P.tagMod (P.era b) ∣ P.guard e.bits ∧ P.tagMod (P.era b) ≤ (F.spec e.bits).Q := by
  dsimp only
  filter_upwards [F.near_dyads z] with k hk a ha ha' b hb hb' e he
  have h₁ := (hk a ha ha').1; have h₂ := (hk b hb hb').1
  have hba : (F.physical z).era b ≤ (F.physical z).era a+1 := by omega
  have hround : F.schedule.roundOf ((F.physical z).era b) ≤ F.schedule.roundOf ((F.physical z).era a)+1 := by
    apply le_trans _ (F.round_next _); rw [F.round_eq,F.round_eq]; exact round_mono _ hba
  exact ⟨F.tag_dvd_guard (F.seen_link he) hround,F.tag_le_pitch (F.seen_link he) hround⟩

/-- Exact width window including natural repeat counts. This also holds
for sufficiently large unused (non-binary) bit widths of the total factory. -/
theorem sized_widths : ∀ᶠ b : ℕ in atTop,
    let W : ℕ := 2^b
    let h := F.guard b
    let p := F.prime b
    let H := (F.spec b).H
    let C := (F.cohort b).gap.C
    (W:ℝ)/(C*h*H:ℕ) ≤ p ∧ (p:ℝ) ≤ (W:ℝ)/(h*H:ℕ) ∧ h ∣ W ∧ H ≤ W/(h*p) ∧ W ⌈/⌉ (h*p) ≤ C*H := by
  filter_upwards [F.eventually_fit_bits] with b hb
  have w := (F.cohort b).window hb
  exact ⟨w.1,w.2,(F.cohort b).guard_dvd hb,(F.cohort b).repeats hb⟩

theorem prime_height (b : ℕ) : (F.cohort b).height < F.prime b := by
  let H := (F.cohort b).height
  have hh : 0 < H := Nat.succ_pos _
  have hk : 1 ≤ (F.spec b).P := (F.spec b).P_pos
  have hp : H^1 ≤ H^(F.spec b).P := Nat.pow_le_pow_right hh hk
  rw [pow_one] at hp
  exact hp.trans_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) ((F.cohort b).gt_det b))

/-- f99 orientation: new x_(πj)→y_j, instead of new x_j→y_(πj).
No new private-prime or noncoincidence witness is required. -/
theorem atom_det_newX {I : Type*} [Fintype I] (b : ℕ) (hb : 0 < b)
    {x y : I → ℕ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hxy : ∀ i, x i < (F.spec b).P ∧ y i < (F.spec b).P) (π : Equiv.Perm I)
    (t u : I → ℕ) {i : I} (hi : π i ≠ i) (hk : Fintype.card I ≤ (F.spec b).P) :
    (∏ j, (F.denom (atom b (x (π j)) (y j)) (u j) : ZMod (F.prime b))) ≠
      (-1 : ZMod (F.prime b))^Fintype.card I * ∏ j, (F.denom (atom b (x j) (y j)) (t j) : ZMod (F.prime b)) := by
  have hi' : π.symm (π i) ≠ π i := by rwa [π.symm_apply_apply,ne_comm]
  have h := F.atom_det b hb hx hy hxy π.symm t (fun j => u (π.symm j)) hi' hk
  have he := π.symm.prod_comp (fun j => (F.denom (atom b (x (π j)) (y j)) (u j) : ZMod (F.prime b)))
  simp only [Equiv.apply_symm_apply] at he
  rwa [he] at h

end E66Cohort.Factory
