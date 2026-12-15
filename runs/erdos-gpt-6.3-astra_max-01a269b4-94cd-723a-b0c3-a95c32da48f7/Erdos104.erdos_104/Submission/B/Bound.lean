import Submission.B.Abstract
import Submission.B.Energy
import Submission.B.Arms

noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ}

theorem bounded (a : Frame) {τ : ℝ} (ht : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, Achieve a τ n → (n : ℝ) ≤ D := by
  have hk := zero_lt_one.trans_le a.hk
  obtain ⟨r,hr,hfoot⟩ := near_foot a
  obtain ⟨D,hD,hmajor⟩ := major a ht (a.K+1) (by linarith)
  refine ⟨4000*a.K^4*D/(τ*r),by positivity,?_⟩
  rintro _ ⟨ι,inst,Y,h,C,F,z,rfl,hh,hf⟩
  obtain ⟨p,hm,hp⟩ := moments (z := z) hh (fun _ => 1) continuous_const
  refine rank_le hh hf (fun f hc => ?_) (mass_pos hh hm) (by positivity) hm ?_
  · obtain ⟨s,hs,_⟩ := moments (z := z) hh f hc
    exact ⟨s,hs⟩
  intro u s hs l hl
  have hmj := hmajor hh.equip hl.active (bd_disk hl.disk l.mag)
  have hc : p ≤ D * l.θ 0 1 := by
    apply le_of_tendsto hp
    filter_upwards [hmj] with i hi
    rw [div_le_iff₀ (by unfold k; positivity : 0 < (k i:ℝ))]
    simp only [Finset.sum_const, nsmul_eq_mul,mul_one]
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card (centers z i))) hi
  have hθ := (H.flat hh.equip z l hl.active).1
  have hd : 0 < τ * l.θ 0 1 * r / 4 := by positivity
  have he := arms hl hh (x := footX l.b l.m) (r := r) (fun t ha hb j hj =>
    central_of (t.active j) (hfoot hl ha hb j hj)) hd
    ((reach ht hh.equip hl.active _ hr).mono fun i hi => by linarith only [hi]) u
  obtain ⟨s',hs',hlm⟩ := moments (z := z) hh (fun x => (u ⬝ᵥ x)^2) (by fun_prop)
  obtain rfl := Z.Sum.eq hs hs' (fun _ => rfl)
  have hq : τ * l.θ 0 1 * r / 4 * (u ⬝ᵥ h.val l)^2 ≤ 1000*a.K^4*s := by
    apply ge_of_tendsto (hlm.const_mul _)
    filter_upwards [he] with i hi
    rw [← mul_div_assoc,le_div_iff₀ (by unfold k; positivity : 0 < (k i:ℝ))]
    rwa [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < τ*r)]
  linarith only [mul_le_mul_of_nonneg_left hq hD.le]

theorem achievable (Y : Pulse a τ) : Achieve a τ 2 := by
  obtain ⟨C,hc,_⟩ := (base Y).charge (f := Empty.elim) (g := Empty.elim) (r := Empty.elim)
    (v := Empty.elim) nofun nofun nofun nofun
  have ht : Target Y Y.E := by
    obtain ⟨δ,hd,h⟩ := Y.live.freq
    exact ⟨δ,hd,h.mono fun _ hi => ⟨Finset.Subset.refl _,hi⟩⟩
  obtain ⟨z⟩ := focus hc.bank ht
  refine ⟨_,_,_,_,_,_,z,Fintype.card_bool,hc,?_⟩
  intro u hu
  obtain ⟨x,hx⟩ := Lab.inhabited hc z 0
  obtain ⟨y,hy⟩ := Lab.inhabited hc z 1
  have hg : x true ≠ y true := by
    have hg := Lab.gap hc hx hy (by decide)
    change 1 ≤ a.K * |x true - y true| at hg
    exact fun h => by simp [h] at hg; norm_num at hg
  have h1 : x false = 1 := (Lab.pole hc hx).1
  have h2 : y false = 1 := (Lab.pole hc hy).1
  have ha := hu _ _ hx
  have hb := hu _ _ hy
  simp [dotProduct, h1, h2] at ha hb
  have he : u true = 0 := (mul_eq_zero.mp (show u true * (x true - y true) = 0 by
    linarith)).resolve_right (sub_ne_zero.mpr hg)
  funext j; cases j <;> simp_all

theorem highest (ht : 0 < τ) (Y : Pulse a τ) :
    ∃ n, Achieve a τ n ∧ ¬Achieve a τ (n+1) := by
  classical
  obtain ⟨D,_,hb⟩ := bounded a ht
  obtain ⟨m,hm⟩ := exists_nat_gt D
  have h : ∃ i : ℕ, i ≤ m ∧ Achieve a τ i :=
    ⟨2, Nat.cast_le.mp ((hb _ (achievable Y)).trans hm.le),achievable Y⟩
  exact ⟨Nat.findGreatest (Achieve a τ) m,Nat.findGreatest_spec h.choose_spec.1 h.choose_spec.2,
    fun hf => Nat.not_succ_le_self _ (Nat.le_findGreatest (Nat.cast_le.mp ((hb _ hf).trans hm.le)) hf)⟩
end Erdos104.B
