import Submission.Proof.Supply126Margin
import Submission.Proof.Supply126Annulus
import Submission.Proof.Supply126Square

/-! # Extraction (3) with optional prescribed poles and restricted slot bank -/
namespace Erdos970.Research.Supply126
open Finset Real Filter
open scoped Topology
noncomputable section

/-- Finite (3). The same absolute upper constant works for all the bank
parameters. The lower bound needs no additive constant, even with the floor. -/
theorem finite_gain : ∃ C > (0:ℝ), ∀ {T D S Q P : Finset ℕ}, Banks T D S Q P →
    ∀ {r : ℕ} {X W L : ℝ}, 1 ≤ X → 16 ≤ W → 1 ≤ L →
    (∀ q ∈ Q, ∀ t ∈ P, 1 ≤ X/(base q:ℝ)/t) →
    (∀ q ∈ Q, ∀ t ∈ P, ∀ i < blocks W, Admissible T D S r (start (X/(base q:ℝ)/t) i)) →
    let G := phiMass (combined T D S Q P r ⌊X/L^10⌋₊ X W)
    log X - 10*log L + recip Q*recip P*(log W/512) ≤ G ∧ G ≤ log X + log W + C := by
  obtain ⟨C,hC,up⟩ := ordinary_bounds
  refine ⟨C+log 2,by linarith only [hC,log_two_gt_d9],?_⟩
  intro T D S Q P b r X W L hX hW hL hz adm
  let Z := ⌊X/L^10⌋₊
  have hX₀ := zero_lt_one.trans_le hX
  have hL₀ := zero_lt_one.trans_le hL
  have hW₀ : 0<W := by linarith
  have hZ : (Z:ℝ) ≤ X := (Nat.floor_le (show 0 ≤ X/L^10 by positivity)).trans
    (div_le_self hX₀.le (one_le_pow₀ hL))
  have hD : 1 ≤ 2*X*W := by nlinarith only [hX,hW,mul_le_mul hX hW (by norm_num : (0:ℝ)≤16) hX₀.le]
  have low : log (X/L^10) ≤ phiMass (ordinary Z) := calc
    _ ≤ log ((Z:ℝ)+1) := log_le_log (by positivity) (Nat.lt_floor_add_one _).le
    _ ≤ _ := by rw [ordinary_mass]; exact Brun.Sharp.log_le_mass (fun _ => Nat.prime_of_mem_primesLE) (by rfl)
  rw [log_div hX₀.ne' (pow_ne_zero _ hL₀.ne'), log_pow] at low
  have hu : phiMass (combined T D S Q P r Z X W) ≤ phiMass (ordinary ⌊2*X*W⌋₊) :=
    sum_le_sum_of_subset_of_nonneg (combined_subset b hZ (by linarith)) fun j _ _ => by positivity
  have hD0 := (Nat.one_le_floor_iff _).mpr hD
  have hh := hu.trans (up _ hD0).2
  have hlog := log_le_log (Nat.cast_pos.mpr hD0 : (0:ℝ)< ⌊2*X*W⌋₊) (Nat.floor_le (zero_le_one.trans hD))
  rw [log_mul (by positivity) hW₀.ne',log_mul (by norm_num) hX₀.ne'] at hlog
  constructor
  · rw [combined_split b hZ]
    exact add_le_add low (extra_gain b hX₀.le hW hz adm)
  · change phiMass (combined T D S Q P r Z X W) ≤ _; linarith only [hlog,hh]

/-- Uniform physical-scale wrapper. Set `H=N/P_owner`, `X=√H`, and
`u=0, P={1}, D=∅` for Extraction; for Cofactor take `P⊆D`,
`t≤N^u`, e.g. `x=.26,u=.24`. No unproved density, cardinality,
orthogonality or rounding estimates are inputs. `Q` and `S` can be masked
*after seeing the word*. The lower coefficient is proportional to the actual
allowed target and defect harmonic masses. -/
theorem extraction {A M α B x u : ℝ} {r : ℕ} (hA : 0<A) (hM : 0<M) (ha : 0<α)
    (hB : 40*(r:ℝ) ≤ log B) (hB₀ : 0<B) (hr : 1 ≤ r) (sep : α*B ≤ M) (hu : 0 ≤ u) (gap : u<x) :
    ∃ C > (0:ℝ), ∀ᶠ N : ℝ in atTop, let L := log N; let ℓ := log L; let W := L^A
      let T := fullBank L M (2*M); let S₀ := fullBank L α (α*B)
      ∀ (H : ℝ) (D S Q P : Finset ℕ), N^x ≤ sqrt H →
        (∀ t ∈ D, t.Prime ∧ L^(2*M) < (t:ℝ)) → S ⊆ S₀ → Q ⊆ T → (P={1} ∨ P ⊆ D) →
        (∀ t ∈ P, (t:ℝ) ≤ N^u) → (32*(r:ℝ) ≤ recip S ∨ recip (S₀ \ S) ≤ 6*(r:ℝ)) → recip D ≤ 1/1000 →
        let G := phiMass (combined T D S Q P r ⌊sqrt H/L^10⌋₊ (sqrt H) W)
        log H / 2 - 10*ℓ + recip Q*recip P*(A*ℓ/512) ≤ G ∧ G ≤ log H / 2 + A*ℓ + C := by
  let η := (x-u)/2
  have hη : 0<η := by dsimp [η]; linarith only [gap]
  obtain ⟨C,hC,hgain⟩ := finite_gain
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_admissible hM ha hB hB₀ hr hη,
    eventually_power_margin (2*M) (x:=x) (u:=u) (η:=η) (by dsimp [η]; linarith only [gap]),
    tendsto_log_atTop.eventually ((tendsto_rpow_atTop hA).eventually_ge_atTop 16),
    tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with N hAdm hMargin hW hL hN
  dsimp only at hAdm ⊢
  intro H D S Q P hX hd hs hq ht htu loss hD
  let L := log N; let W := L^A
  let T := fullBank L M (2*M); let S₀ := fullBank L α (α*B)
  have b := physical_banks hL sep hd hM.le hs hq ht
  have hz {q t : ℕ} (hh : q ∈ Q) (hp : t ∈ P) : N^η ≤ sqrt H/(base q:ℝ)/t :=
    hMargin _ _ _ hX (b.targetPrime _ (hq hh)) (mem_band.mp (mem_filter.mp (hq hh)).1).2.2 (b.pole_pos hp) (htu _ hp)
  have h₁ : 1 ≤ N^η := one_le_rpow hN hη.le
  have hX₁ : 1 ≤ sqrt H := (one_le_rpow hN (hu.trans gap.le)).trans hX
  have h := hgain b (r:=r) (L:=L) hX₁ hW hL (fun _ hh _ hp => h₁.trans (hz hh hp)) (by
    intro q hh t hp i _
    apply hAdm D S hs loss hD
    exact (hz hh hp).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (pow_pos (by decide) i)))))
  have hh₀ : 0 < H := sqrt_pos.mp (zero_lt_one.trans_le hX₁)
  simpa only [L,W,log_rpow (zero_lt_one.trans_le hL),log_sqrt hh₀.le] using h

end
end Erdos970.Research.Supply126
