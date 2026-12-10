import Submission.Proof66.Work66.Entropy
import Submission.Proof66.Work66.Physical
/-! # Color and selector costs of a scheduled family of physical slots -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66

private theorem sum_log_field_le {W : Finset ℕ} {M D : ℝ} {P S : ℕ → ℝ}
    (hM : M = D * ∏ i ∈ W, (P i*S i)^2) (hD : 1 ≤ D)
    (hp : ∀ i ∈ W, 1 ≤ P i) (hs : ∀ i ∈ W, 1 ≤ S i) :
    ∑ i ∈ W, Real.log (P i) ≤ Real.log M := by
  have ppos i hi := lt_of_lt_of_le zero_lt_one (hp i hi)
  have spos i hi := lt_of_lt_of_le zero_lt_one (hs i hi)
  have tpos i hi := sq_pos_of_pos (mul_pos (ppos i hi) (spos i hi))
  have hT : Real.log M = Real.log D + ∑ i ∈ W, 2*(Real.log (P i)+Real.log (S i)) := by
    rw [hM, Real.log_mul (by linarith : D ≠ 0) (Finset.prod_pos tpos).ne',
      Real.log_prod (fun i hi ↦ (tpos i hi).ne')]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_pow,Real.log_mul (ppos i hi).ne' (spos i hi).ne']; norm_num
  rw [hT]
  calc
    _ ≤ ∑ i ∈ W, 2*(Real.log (P i)+Real.log (S i)) := by
      apply Finset.sum_le_sum
      intro i hi
      linarith [Real.log_nonneg (hp i hi), Real.log_nonneg (hs i hi)]
    _ ≤ _ := by linarith [Real.log_nonneg hD]

private theorem room_bridge {r c i : ℕ} {T : ℝ}
    (h : (2^((r+10)^2)+c)^10 ≤ i) (hT : (i:ℝ)/2 ≤ T) :
    (2:ℝ)^r ≤ T^(1/8:ℝ) ∧ (c:ℝ) ≤ T^(1/8:ℝ) := by
  have e := Erdos66.Entropy.envelope_of_room (I := i) (T := T) (H := (2:ℝ)^((r+10)^2)+c)
    (by
      have e₀ : 1 ≤ (r+10)^2 := Nat.succ_le_iff.mpr (pow_pos (by omega) _)
      have h' : (2:ℝ)^1 ≤ 2^((r+10)^2) := pow_le_pow_right₀ (by norm_num) e₀
      simp only [pow_one] at h'
      linarith [show 0 ≤ (c:ℝ) by positivity])
    (by exact_mod_cast h) hT
  have hrR : (2:ℝ)^r ≤ (2:ℝ)^((r+10)^2) := by gcongr <;> nlinarith
  exact ⟨le_trans (by linarith [show 0 ≤ (c:ℝ) by positivity]) e,le_trans (by linarith [show 0 ≤ (2:ℝ)^((r+10)^2) by positivity]) e⟩

open Filter
open scoped Topology

namespace PhysicalBudget
/-- Total logarithmic entropy of color states at one epoch. -/
noncomputable def Cbits (L : Layout) (i : ℕ) := ∑ s ∈ L.active i, Real.log (L.slot s).C
/-- Total logarithmic entropy of guard digits at one epoch. -/
noncomputable def Sbits (L : Layout) (i : ℕ) := ∑ s ∈ L.active i, Real.log (L.slot s).S

private theorem factorization (L : Layout) (i : ℕ) :
    (L.M i : ℝ) = (L.D i : ℝ) * ∏ j ∈ L.active i, ((L.slot j).p * (L.slot j).S : ℝ)^2 := by
  have h := Finset.prod_range_mul_prod_Ico (fun s ↦ (L.slot s).size) (L.bot_le i)
  change ((∏ j ∈ Finset.range i, (L.slot j).size : ℕ) : ℝ) = _
  rw [← h, Nat.cast_mul]
  congr 1
  rw [Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Slot.size, Nat.cast_mul]
  ring

private theorem time_tendsto (L : Layout) : Tendsto L.T atTop atTop :=
  tendsto_atTop_mono' _ (.of_forall L.index_le_T) tendsto_natCast_atTop_atTop

private theorem data {cost : ℕ → ℕ} {G : Grid cost} {L : Layout} (hp : Scheduled G L)
    (hC : ∀ s, Real.log (L.slot s).C ≤ 10 * Real.log (L.slot s).p /
      (2:ℝ)^(G.r s + G.r s/2) + cost (G.r s+3))
    (hS : ∀ s, Real.log (L.slot s).S ≤ (cost (G.r s+3):ℝ)) :
    ∀ᶠ i in atTop, Erdos66.Entropy.AtEpoch (L.T i) (Real.log (L.D i)) (G.B i) ((L.T i)^(1/8:ℝ))
      (Cbits L i) (Sbits L i) (G.k i) (Real.log (L.slot i).S) (G.r i) := by
  filter_upwards [G.bigK,G.smallK,G.roomMajorant,hp.archive_bounds,(time_tendsto L).eventually_gt_atTop 0]
    with i hbig hsmall hroom harch htime
  have rb {j} (hj : j ≤ G.r i+3) := room_bridge (hroom j hj) (by linarith [L.index_le_T i] : (i:ℝ)/2 ≤ L.T i)
  have old (s) (hs : s ∈ L.active i) : s ∈ Finset.Icc (G.bottom i) i := by
    have hx : L.bot i ≤ s ∧ s < i := Finset.mem_Ico.mp hs
    simpa [← hp.bot_eq] using (Finset.mem_Icc.mpr ⟨hx.1,hx.2.le⟩ : s ∈ Finset.Icc (L.bot i) i)
  have cap (s) (hs : s ∈ L.active i) : (cost (G.r s+3):ℝ) ≤ (L.T i)^(1/8:ℝ) :=
    (rb (Nat.add_le_add_right (G.r_mono (Finset.mem_Icc.mp (old s hs)).2) 3)).2
  have ss0 (j) : (1:ℝ) ≤ (L.slot j).S := by exact_mod_cast (lt_trans Nat.zero_lt_one (L.slot j).hS)
  have pp0 (j) : (1:ℝ) ≤ (L.slot j).p := by exact_mod_cast (lt_trans Nat.zero_lt_one (L.slot j).hp)
  have cc0 (j) : (1:ℝ) ≤ (L.slot j).C := by exact_mod_cast (L.slot j).hC
  have ptime := sum_log_field_le (factorization L i) (by exact_mod_cast L.M_pos (L.bot i) : (1:ℝ) ≤ L.D i)
    (fun j _ ↦ pp0 j) (fun j _ ↦ ss0 j)
  have sR : 2*G.k i ≤ G.r i := by
    have hnk : 2 * G.k i ≤ (G.k i+10)^2 := by nlinarith
    exact (hnk.trans (Nat.lt_two_pow_self.le)).trans hsmall
  have bpos := G.B_pos i
  apply Erdos66.Entropy.of_slots (W := L.active i) (C := fun j ↦ Real.log (L.slot j).C)
    (p := fun j ↦ Real.log (L.slot j).p) (S := fun j ↦ Real.log (L.slot j).S) (r := G.r) le_rfl
    (rb (j := G.r i+3) le_rfl).1 sR (by exact_mod_cast bpos)
  · exact_mod_cast (le_trans (Nat.pow_le_pow_left (by omega : G.B i ≤ G.B i+1) 5) hbig)
  · exact (Real.rpow_pos_of_pos htime _).trans_le harch.1
  · exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm (Real.log (L.D i))] using harch.2.2)
  · exact harch.2.1
  · exact Real.log_nonneg (ss0 _)
  · exact (hS i).trans (rb le_rfl).2
  · exact fun j hj ↦ G.coverInterval i j (old j hj)
  · simp only [Layout.active, Nat.card_Ico, hp.bot_eq, Grid.index_sub_bottom,le_refl]
  · exact fun j _ ↦ Real.log_nonneg (pp0 j)
  · exact ptime
  · exact fun j _ ↦ Real.log_nonneg (cc0 j)
  · exact fun j _ ↦ Real.log_nonneg (ss0 j)
  · intro j hj
    exact (hC j).trans (add_le_add_right (cap j hj) _)
  · exact fun j hj ↦ (hS j).trans (cap j hj)

private theorem multiplier (L : Layout) (i : ℕ) :
    (((L.P i * L.D i * (∏ j ∈ L.active i, (L.slot j).S^2) *
      (∏ j ∈ L.active i, (L.slot j).C)):ℕ) : ℝ) =
      Real.exp (L.T i/2 + Real.log (L.D i)/2 + Cbits L i + Sbits L i) := by
  have hh := Erdos66.Entropy.log_selector (L.active i) (fun j ↦ ((L.slot j).p:ℝ))
    (fun j ↦ ((L.slot j).S:ℝ)) (fun j ↦ ((L.slot j).C:ℝ)) _ _
    (show 0 < (L.D i:ℝ) by exact_mod_cast L.M_pos (L.bot i))
    (fun j _ ↦ Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (L.slot j).hp)) (fun j _ ↦ Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (L.slot j).hS))
    (fun j _ ↦ Nat.cast_pos.mpr (L.slot j).hC) (factorization L i)
  rw [Finset.prod_mul_distrib,Finset.sum_add_distrib] at hh
  have h₁ := Finset.prod_pos (s := L.active i) (fun j _ ↦ Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (L.slot j).hp) : ∀ j ∈ L.active i, (0:ℝ) < (L.slot j).p)
  have h₂ := Finset.prod_pos (s := L.active i) (fun j _ ↦ sq_pos_of_pos (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (L.slot j).hS)) : ∀ j ∈ L.active i, (0:ℝ) < ((L.slot j).S:ℝ)^2)
  have h₃ := Finset.prod_pos (s := L.active i) (fun j _ ↦ Nat.cast_pos.mpr (L.slot j).hC : ∀ j ∈ L.active i, (0:ℝ) < (L.slot j).C)
  have h₄ : (0:ℝ) < L.D i := by exact_mod_cast L.M_pos (L.bot i)
  simp only [Layout.P,Nat.cast_mul,Nat.cast_prod,Nat.cast_pow]
  rw [mul_assoc _ _ (∏ j ∈ L.active i, ((L.slot j).C:ℝ)),← Real.exp_log (mul_pos (mul_pos h₁ h₄) (mul_pos h₂ h₃)),hh]
  congr 1
  dsimp only [Layout.T, Cbits, Sbits]
  ring

end PhysicalBudget
open PhysicalBudget

/-- Available entropy ratios on the physical grid; in particular, color bits are negligible
even compared with the logarithm of the archived modulus. `K` is an arbitrary fixed constant. -/
theorem Scheduled.colorBudget {cost : ℕ → ℕ} {G : Grid cost} {L : Layout} (hp : Scheduled G L)
    (hC : ∀ s, Real.log (L.slot s).C ≤ 10 * Real.log (L.slot s).p /
      (2:ℝ)^(G.r s + G.r s/2) + cost (G.r s+3))
    (hS : ∀ s, Real.log (L.slot s).S ≤ (cost (G.r s+3):ℝ)) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun i ↦ Cbits L i/Real.log (L.D i)) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ ((L.J i:ℝ)*Cbits L i + (G.k i:ℝ)*(L.J i:ℝ)*(Real.log (L.slot i).S + Real.log (L.J i))+
      Real.log (L.D i)+K*(L.T i/(G.B i:ℝ)))/L.T i) atTop (𝓝 0) ∧
    Tendsto (fun i ↦ (Real.log (L.D i)/2 + Cbits L i + Sbits L i)*(G.B i:ℝ)/L.T i) atTop (𝓝 0) := by
  have hh := Erdos66.Entropy.profile_limits hK (time_tendsto L)
    (tendsto_natCast_atTop_atTop.comp G.B_tendsto) G.r_tendsto (data hp hC hS)
  simpa only [hp.tags_eq, Grid.tags, Nat.cast_pow, Nat.cast_ofNat, Function.comp_apply] using hh

/-- Uniform feasibility of every Bernoulli selector in a phase and for every address above
its start. In particular the probability is exponentially small. -/
theorem Scheduled.piBounds {cost : ℕ → ℕ} {G : Grid cost} {L : Layout} (hp : Scheduled G L)
    (hC : ∀ s, Real.log (L.slot s).C ≤ 10 * Real.log (L.slot s).p /
      (2:ℝ)^(G.r s + G.r s/2) + cost (G.r s+3))
    (hS : ∀ s, Real.log (L.slot s).S ≤ (cost (G.r s+3):ℝ)) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ i in atTop, ∀ (n : ℕ) (f : ℝ), L.N i ≤ n → f ≤ b*Real.sqrt (Real.log n/(n:ℝ)) →
      f * ((L.P i * L.D i * (∏ j ∈ L.active i, (L.slot j).S^2) *
        (∏ j ∈ L.active i, (L.slot j).C)):ℕ) ≤ Real.exp (-(L.T i/(4*(G.B i:ℝ)))) := by
  have hh := Erdos66.Entropy.small_selectors (time_tendsto L)
    (tendsto_natCast_atTop_atTop.comp G.B_tendsto) G.r_tendsto (data hp hC hS) hb
  filter_upwards [hh,hp.start_slack,(time_tendsto L).eventually_gt_atTop 0] with i hsl hst ht n f hn hf
  have hgap : 0 ≤ L.T i/(G.B i:ℝ) := div_nonneg ht.le (Nat.cast_nonneg _)
  have hNi : 1 < (L.N i:ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp (by linarith)
  have hNn : (L.N i:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hpt := hst.trans (Real.log_le_log (zero_lt_one.trans hNi) hNn)
  rw [multiplier L i]
  exact hsl n f (hNi.trans_le hNn) hpt hf

end E66
