import Submission.Proof66.Work66.Base
import Submission.Proof66.Work66.Clock
import Submission.Proof66.Work66.SignArray
import Submission.Proof66.Work66.SlotBuilder

/-! Arithmetic and logarithmic size estimates for the physical digit periods. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66
open Real Filter
open scoped Topology

namespace Layout

def T (L : Layout) (i : ℕ) : ℝ := log (L.M i)

lemma T_mono (L : Layout) : Monotone L.T := fun a _ h ↦
  Real.log_le_log (by exact_mod_cast L.M_pos a) (by exact_mod_cast L.M_strictMono.monotone h)

lemma index_le_T (L : Layout) (i : ℕ) : (i:ℝ) ≤ L.T i := by
  induction i with
  | zero => simp [T]
  | succ i ih =>
    have hp := (L.slot i).hp
    have hS := (L.slot i).hS
    have hs : 4 ≤ (L.slot i).size := calc
      (4:ℕ) ≤ 2*2*2*2 := by decide
      _ ≤ _ := by unfold Slot.size; gcongr <;> omega
    have hlog : (1:ℝ) ≤ log (4:ℝ) := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_gt_d9]
    have hlog' : log (4:ℝ) ≤ log ((L.slot i).size : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hs)
    have hd := SlotBuilder.log_succ_sub L i
    change (i+1:ℕ) ≤ Real.log (L.M (i+1) : ℝ)
    push_cast
    dsimp only [T] at ih
    linarith

lemma T_tendsto (L : Layout) : Tendsto L.T atTop atTop :=
  tendsto_atTop_mono L.index_le_T tendsto_natCast_atTop_atTop

lemma T_nonneg (L : Layout) (i : ℕ) : 0 ≤ L.T i := (Nat.cast_nonneg i).trans (L.index_le_T i)

lemma twoPow_dvd (L : Layout) (h : ∀s, Even (L.slot s).S) (i : ℕ) : 2^i ∣ L.M i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,L.M_succ]
    exact Nat.mul_dvd_mul ih ((h i).two_dvd.trans (dvd_mul_left _ _))
end Layout

namespace Grid
variable {cost : ℕ → ℕ} (G : Grid cost)

private lemma room_base (r : ℕ) : 4*r+60 ≤ 2^((r+10)^2) := by
  have h := (Nat.lt_two_pow_self (n:=(r+10)^2)).le
  nlinarith

lemma archive_far : ∀ᶠ i in atTop, 4*G.r i+60 ≤ i := by
  filter_upwards [G.room] with i hi
  have h : (2^((G.r i+10)^2)+cost (G.r i+3))^1 ≤ (2^((G.r i+10)^2)+cost (G.r i+3))^10 := by
    apply Nat.pow_le_pow_right (by positivity) (by decide)
  rw [pow_one] at h
  have := room_base (G.r i)
  omega

lemma low_tendsto : Tendsto (fun i ↦ i-(2*G.k i+20)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [G.archive_far, eventually_ge_atTop (2*c)] with i hi ic
  have := G.k_le i
  omega

lemma bot_tendsto : Tendsto G.bottom atTop atTop := by
  apply tendsto_atTop_mono _ G.low_tendsto
  intro i
  unfold bottom
  omega

lemma cost_budget : ∀ᶠ i in atTop, ∀ j ≤ G.r i + 3, (cost j : ℝ)*(G.B i:ℝ) ≤ (i:ℝ)/10 := by
  filter_upwards [G.roomMajorant,G.bigK] with i hi hB j hj
  let m := 2^((G.r i+10)^2)+cost j
  have hbase : 4*G.r i+60 ≤ m := (room_base _).trans (Nat.le_add_right ..)
  have hk := G.k_le i
  have hb0 : G.B i+1 ≤ (G.B i+1)^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=G.B i+1) (by omega) (show 1≤5 by decide)
  have h10 : 10 ≤ m := by omega
  have hB' : G.B i ≤ m := by omega
  have hc : cost j ≤ m := Nat.le_add_left ..
  have hh := calc
    10*cost j*G.B i ≤ m*m*m := by gcongr
    _ = m^3 := by ring
    _ ≤ m^10 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ i := hi j hj
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<10)).mpr
  exact_mod_cast (by nlinarith : cost j * G.B i * 10 ≤ i)

lemma tag_pow_near {i j : ℕ} (hij : j ≤ i+20) : G.r j ≤ G.r i+1 :=
  G.coverWindow i i j (by omega) (by omega)

lemma archive_index : ∀ᶠ i in atTop, ∀ j ≤ i+20, G.r j ≤ G.bottom i := by
  filter_upwards [G.archive_far] with i hi j hj
  have := G.tag_pow_near hj
  have := G.k_le i
  unfold bottom
  omega

lemma archive_factor : ∀ᶠ i in atTop, (3:ℕ)^(20*(2*G.k i+20)) ≤ i := by
  filter_upwards [G.room] with i hi
  have hk := G.k_le i
  calc
    (3:ℕ) ^ (20*(2*G.k i+20)) ≤ (2^2:ℕ)^(20*(2*G.k i+20)) := by gcongr <;> decide
    _ = 2^(2*(20*(2*G.k i+20))) := (pow_mul ..).symm
    _ ≤ 2^(((G.r i+10)^2)*10) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.zero_le ((G.r i)^2)]
    _ ≤ (2^((G.r i+10)^2)+cost (G.r i+3))^10 := by rw [pow_mul]; gcongr; omega
    _ ≤ i := hi
end Grid

/-- A numerical schedule, independent of the particular prime-curve labels. -/
structure Scheduled {cost : ℕ→ℕ} (G : Grid cost) (L : Layout) : Prop where
  bot_eq : L.bot = G.bottom
  tags_eq : L.J = G.tags
  guard_even : ∀s, Even (L.slot s).S
  growth : ∃ start, Clock.Growth L.T G.B start

namespace Scheduled
variable {cost : ℕ→ℕ} {G : Grid cost} {L : Layout}

theorem tags_dvd_archive (h : Scheduled G L) :
    ∀ᶠ i in atTop, ∀ j ≤ i+20, L.J j ∣ L.D i := by
  filter_upwards [G.archive_index] with i hi j hj
  simp only [h.tags_eq,Grid.tags,Layout.D,h.bot_eq]
  exact (pow_dvd_pow 2 (hi j hj)).trans (L.twoPow_dvd h.guard_even _)

theorem archive_lo (h : Scheduled G L) :
    ∀ᶠ i in atTop, ∀ m, i-(2*G.k i+20) ≤ m → m ≤ i → (L.T i)^(19/20:ℝ) ≤ L.T m := by
  rcases h.growth with ⟨start,g⟩
  filter_upwards [G.low_tendsto.eventually_ge_atTop start,G.archive_factor,eventually_ge_atTop 1] with i hi hf h1 m hm hmi
  have ht : 0 < L.T i := (by exact_mod_cast h1 : (0:ℝ) < i).trans_le (L.index_le_T i)
  have hh : ((3:ℝ)^(i-m))^20 ≤ L.T i := by
    apply le_trans _ (L.index_le_T i)
    exact_mod_cast (by
      rw [←pow_mul]
      have hmex : i-m ≤ 2*G.k i+20 := by omega
      exact (Nat.pow_le_pow_right (n:=3) (by decide) (by omega)).trans hf : ((3:ℕ)^(i-m))^20 ≤ i)
  have hpow : (3:ℝ)^(i-m) ≤ (L.T i)^(1/20:ℝ) := by
    rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) ht.le (by norm_num)]
    simpa only [show (20:ℝ) = (20:ℕ) by norm_num, Real.rpow_natCast] using hh
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht (1/20:ℝ))
  calc
    (L.T i)^(19/20:ℝ) * (L.T i)^(1/20:ℝ) = L.T i := by
      rw [←Real.rpow_add ht]; norm_num
    _ ≤ (3:ℝ)^(i-m) * L.T m := g.upper_iter (hi.trans hm) hmi
    _ ≤ _ := by rw [mul_comm (L.T m)]; exact mul_le_mul_of_nonneg_right hpow (L.T_nonneg m)

theorem archive_bounds (h : Scheduled G L) :
    ∀ᶠ i in atTop,
      (L.T i)^(19/20:ℝ) ≤ Real.log (L.D i) ∧
      Real.log (L.D i) ≤ L.T i / (1 + (G.k i:ℝ)/(G.B i:ℝ)) ∧
      L.T i ≤ (3:ℝ)^(G.k i) * Real.log (L.D i) := by
  rcases h.growth with ⟨start,g⟩
  filter_upwards [h.archive_lo,G.bot_tendsto.eventually_ge_atTop start] with i hi hj
  change _ ≤ L.T (L.bot i) ∧ L.T (L.bot i) ≤ _ ∧ _ ≤ _*L.T (L.bot i)
  rw [h.bot_eq]
  have hu := g.lower_linear hj (G.bottom_le i)
  have hl := g.upper_iter hj (G.bottom_le i)
  rw [G.index_sub_bottom] at hu hl
  exact ⟨hi _ (by dsimp only [Grid.bottom]; omega) (G.bottom_le i), (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (L.T (G.bottom i))] using hu), hl⟩

theorem far_archive_lo (h : Scheduled G L) :
    ∀ᶠ j in atTop, ∀ i ≤ j, L.bot j ≤ i+5 → (L.T j)^(19/20:ℝ) ≤ Real.log (L.D i) := by
  filter_upwards [h.archive_lo] with j hi i hij hb
  apply hi
  · have hk := G.k_mono hij
    simp only [h.bot_eq,Grid.bottom] at hb ⊢
    omega
  · exact (L.bot_le _).trans hij

theorem start_slack (h : Scheduled G L) :
    ∀ᶠ i in atTop, L.T i + L.T i / (G.B i:ℝ) ≤ Real.log (L.N i) := by
  rcases h.growth with ⟨start,g⟩
  filter_upwards [eventually_ge_atTop start] with i hi
  change _ ≤ L.T (i+4)
  calc
    L.T i + L.T i/(G.B i:ℝ) = (1+1/(G.B i:ℝ))*L.T i := by ring
    _ ≤ L.T (i+1) := g.lower i hi
    _ ≤ _ := L.T_mono (by omega)

/-- The raw high quotient in a bounded set of adjacent epochs has sublinear log entropy. -/
theorem near_entropy (h : Scheduled G L) (d : ℕ) :
    Tendsto (fun i ↦ (L.T (i+d) - L.T i)/(L.T i)) atTop (𝓝 0) := by
  rcases h.growth with ⟨start,g⟩
  apply squeeze_zero' (Eventually.of_forall (fun i ↦ div_nonneg (sub_nonneg.mpr <| L.T_mono (by omega)) (L.T_nonneg i)))
    _ (((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G.B_tendsto).const_div_atTop ((d:ℝ)*2*3^d))
  filter_upwards [eventually_ge_atTop start,eventually_ge_atTop 1] with i hi hi1
  have hT : 0 < L.T i := (by exact_mod_cast hi1 : (0:ℝ) < i).trans_le (L.index_le_T _)
  change (L.T (i+d)-L.T i) / L.T i ≤ (d:ℝ)*2*3^d / (G.B i:ℝ)
  apply (div_le_iff₀ hT).mpr
  calc
    _ ≤ _ := g.high_cost hi d
    _ = _ := by ring

end Scheduled

/-- Uniform constructor. Local inputs can depend on the whole sign row, provided the
cost is uniform over the finitely many sign patterns used at a given level. -/
theorem exists_scheduled_layout {cost : ℕ → ℕ} (G : Grid cost) (Q : ℕ → Slot → Prop)
    (avail : ∀ i t, (cost (G.r i+3):ℝ) ≤ t → ∃ s : Slot,
      Q i s ∧ Even s.S ∧ t ≤ log (s.size : ℝ) ∧ log (s.size : ℝ) ≤ 2*t) :
    ∃ L : Layout, Scheduled G L ∧ ∀ i, Q i (L.slot i) := by
  obtain ⟨L,hbot,hJ,hslots,h⟩ := SlotBuilder.exists_layout_schedule G.bottom G.tags G.B
    G.bottom_le G.tags_pos G.B_pos (fun i ↦ (cost (G.r i+3):ℝ)) (fun i s ↦ Q i s ∧ Even s.S)
    (fun _ _ _ _ ↦ True) (by
      intro i
      obtain ⟨s,hq,hg,-⟩ := avail i _ le_rfl
      exact ⟨s,hq,hg⟩) (by
      intro i _ t hi
      obtain ⟨s,hq,hg,hl,hu⟩ := avail i t hi
      exact ⟨s,⟨hq,hg⟩,trivial,hl,hu⟩) (G.cost_budget.mono (fun i hi ↦ hi _ le_rfl))
  obtain ⟨start,hs⟩ := eventually_atTop.mp h
  refine ⟨L,⟨hbot,hJ,fun i ↦ (hslots i).2,?_,⟩,fun i ↦ (hslots i).1⟩
  refine ⟨start,L.T_nonneg,G.B_pos,G.B_mono,?_,?_⟩
  · intro i hi
    have := (hs i hi).2.1
    change L.T i / (G.B i:ℝ) ≤ L.T (i+1)-L.T i at this
    linarith [show (1+1/(G.B i:ℝ))*L.T i = L.T i+L.T i/(G.B i:ℝ) by ring]
  · intro i hi
    have := (hs i hi).2.2
    change L.T (i+1)-L.T i ≤ 2*(L.T i/(G.B i:ℝ)) at this
    linarith [show (1+2/(G.B i:ℝ))*L.T i = L.T i+2*(L.T i/(G.B i:ℝ)) by ring]

end E66
