import Submission.RunExits

/-! Quantitative profile estimates for cumulative losses, with a fixed additive error per
whole run and not per near-modal step. The density is cubed to use rational expressions only. -/
namespace Erdos104.RunExits
noncomputable section
structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ
  m : ℕ

namespace Profile
variable (P Q : Profile)

def size := max P.a (max P.b P.c)
def vol : ℝ := (P.a:ℝ)*P.b*P.c
def density : ℝ := (P.m:ℝ)^3 / P.vol^2
def Caps (d : ℕ) : Prop := P.m ≤ d*P.a*P.b ∧ P.m ≤ d*P.b*P.c ∧ P.m ≤ d*P.c*P.a

def Inside : Prop := Q.a ≤ P.a ∧ Q.b ≤ P.b ∧ Q.c ≤ P.c ∧ Q.m ≤ P.m

def drop (n k : ℕ) : ℝ := ((n:ℝ)-k)/n
def loss := max (drop P.a Q.a) (max (drop P.b Q.b) (drop P.c Q.c))

def pairLoss : ℝ := ((P.a:ℝ)-Q.a)*(P.b-Q.b) + (P.b-Q.b)*(P.c-Q.c) + (P.c-Q.c)*(P.a-Q.a)

lemma capsR {d : ℕ} (h : P.Caps d) : (P.m:ℝ) ≤ d*(P.a:ℝ)*P.b ∧ (P.m:ℝ) ≤ d*(P.b:ℝ)*P.c ∧ (P.m:ℝ) ≤ d*(P.c:ℝ)*P.a :=
  ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩

lemma size_bounds : P.a ≤ P.size ∧ P.b ≤ P.size ∧ P.c ≤ P.size := by simp [size]

lemma m_pos (h : 0 < P.density) : 0 < P.m := by by_contra! hz; simp [density,Nat.eq_zero_of_le_zero hz] at h
lemma dims_pos (h : 0 < P.density) : 0<P.a ∧ 0<P.b ∧ 0<P.c := by
  refine ⟨?_,?_,?_⟩ <;> by_contra! hz <;> simp [density,vol,Nat.eq_zero_of_le_zero hz] at h
lemma vol_pos (h : 0 < P.density) : 0<P.vol := by
  obtain ⟨ha,hb,hc⟩ := P.dims_pos h; unfold vol; positivity
lemma density_nonneg : 0 ≤ P.density := by dsimp [density]; positivity

lemma ceiling {d : ℕ} (h : P.Caps d) : P.density ≤ (d:ℝ)^3 := by
  obtain ⟨ha,hb,hc⟩ := P.capsR h
  rcases eq_or_ne P.vol 0 with hz|hn
  · simp [density,hz]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hn)).mpr
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg P.m)) (Nat.cast_nonneg P.m) |>.trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (Nat.cast_nonneg P.m)).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))) using 1 <;> (try unfold vol) <;> ring

lemma scaled_mass {d : ℕ} (h : P.Caps d) : P.density*P.size^2 ≤ (d:ℝ)^2*P.m := by
  obtain ⟨hab,hbc,hca⟩ := P.capsR h
  rcases eq_or_ne P.vol 0 with hz|hn
  · simp [density,hz]; positivity
  have H (a b c : ℝ) (hle : (P.m:ℝ) ≤ d*b*c) (hv : P.vol = a*b*c) : P.density*a^2 ≤ (d:ℝ)^2*P.m := by
    rw [density,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_ne_zero hn),hv]
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg P.m : 0 ≤ (P.m:ℝ)) hle 2
    convert mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg P.m) (sq_nonneg a)) using 1 <;> ring
  rcases max_choice P.a (max P.b P.c) with hs|hs <;> rw [size,hs]
  · exact H P.a P.b P.c hbc rfl
  rcases max_choice P.b P.c with hs|hs <;> rw [hs]
  · exact H P.b P.c P.a hca (by dsimp [vol]; ring)
  · exact H P.c P.a P.b hab (by dsimp [vol]; ring)

lemma loss_near {e : ℝ} (h : P.loss Q ≤ e) : drop P.a Q.a ≤ e ∧ drop P.b Q.b ≤ e ∧ drop P.c Q.c ≤ e := by simpa [loss] using h
lemma loss_le_iff {e : ℝ} : P.loss Q ≤ e ↔ drop P.a Q.a ≤ e ∧ drop P.b Q.b ≤ e ∧ drop P.c Q.c ≤ e := by simp [loss]
lemma loss_nonneg (h : P.Inside Q) : 0 ≤ P.loss Q := (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.1)) (Nat.cast_nonneg _)).trans (le_max_left ..)
lemma le_loss : drop P.a Q.a ≤ P.loss Q ∧ drop P.b Q.b ≤ P.loss Q ∧ drop P.c Q.c ≤ P.loss Q := P.loss_near Q le_rfl
@[simp] lemma loss_self : P.loss P = 0 := by simp [loss,drop]
lemma inside_self : P.Inside P := ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
lemma inside_trans {Q T : Profile} (h : P.Inside Q) (h' : Q.Inside T) : P.Inside T :=
  ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2.1.trans h.2.2.1,h'.2.2.2.trans h.2.2.2⟩
lemma drop_sub {a b : ℕ} (h : b ≤ a) : drop a b*a = (a:ℝ)-b := by
  rcases eq_or_ne a 0 with rfl|hn
  · simp [show b=0 by omega]
  · exact div_mul_cancel₀ _ (by exact_mod_cast hn)
lemma drop_triangle {a b c : ℕ} (hab : b ≤ a) (hbc : c ≤ b) : drop a c ≤ drop a b + drop b c := by
  rcases eq_or_ne a 0 with rfl|hn; · simp [show b=0 by omega,show c=0 by omega,drop]
  apply (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
  rw [add_mul,drop_sub hab]
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab : (b:ℝ)≤a) (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hbc : (c:ℝ)≤b)) (Nat.cast_nonneg b))
  change drop b c*b ≤ drop b c*a at h'; rw [drop_sub hbc] at h'; linarith

lemma loss_triangle {Q T : Profile} (h : P.Inside Q) (h' : Q.Inside T) : P.loss T ≤ P.loss Q + Q.loss T := by
  obtain ⟨a,b,c⟩ := P.le_loss Q; obtain ⟨u,v,w⟩ := Q.le_loss T
  exact (P.loss_le_iff T).mpr ⟨(drop_triangle h.1 h'.1).trans (add_le_add a u),
    (drop_triangle h.2.1 h'.2.1).trans (add_le_add b v),(drop_triangle h.2.2.1 h'.2.2.1).trans (add_le_add c w)⟩

lemma lost_scaled (h : P.Inside Q) :
    (P.a:ℝ)-Q.a ≤ P.loss Q*P.size ∧ (P.b:ℝ)-Q.b ≤ P.loss Q*P.size ∧ (P.c:ℝ)-Q.c ≤ P.loss Q*P.size := by
  have H {a b : ℕ} (hba:b≤a) (ha:a≤P.size) (h' : drop a b ≤ P.loss Q) : (a:ℝ)-b ≤ P.loss Q*P.size := by
    rw [← drop_sub hba]; exact mul_le_mul h' (Nat.cast_le.mpr ha) (Nat.cast_nonneg _) (P.loss_nonneg Q h)
  exact ⟨H h.1 P.size_bounds.1 (P.le_loss Q).1,H h.2.1 P.size_bounds.2.1 (P.le_loss Q).2.1,
    H h.2.2.1 P.size_bounds.2.2 (P.le_loss Q).2.2⟩

lemma pairLoss_le (h : P.Inside Q) : P.pairLoss Q ≤ 3*(P.loss Q)^2*P.size^2 := by
  obtain ⟨a,b,c⟩ := P.lost_scaled Q h
  have hpos := mul_nonneg (P.loss_nonneg Q h) (Nat.cast_nonneg P.size)
  obtain ⟨aa,bb,cc,_⟩ := h
  have H1 := mul_le_mul a b (sub_nonneg.mpr (Nat.cast_le.mpr bb)) hpos
  have H2 := mul_le_mul b c (sub_nonneg.mpr (Nat.cast_le.mpr cc)) hpos
  have H3 := mul_le_mul c a (sub_nonneg.mpr (Nat.cast_le.mpr aa)) hpos
  unfold pairLoss; linarith only [H1,H2,H3]

end Profile
end
end Erdos104.RunExits
