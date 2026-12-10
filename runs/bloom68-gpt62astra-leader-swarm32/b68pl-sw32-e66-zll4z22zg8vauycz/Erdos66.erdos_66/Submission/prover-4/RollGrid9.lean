import Submission.SlowClock9
import Submission.Base

/-! The two clocks in the rolling construction. The outer clock makes the fields
and epochs develop sufficiently slowly to meet any finite menu of local recipes.
The inner clock makes the width grow sufficiently slowly compared to the number
of labels. Neither clock imposes a bound on how expensive a fixed menu can be. -/

namespace Erdos66.Roll

open Filter Finset
open Erdos66.SlowClock9

/-- Window length as a function of label round (not of factor number). -/
structure Width9 where
  d : ℕ → ℕ
  two_le : ∀ j, 2 ≤ d j
  mono : Monotone d
  next : ∀ j, d (j+1) ≤ d j + 1
  unbounded : Tendsto d atTop atTop

namespace Width9

/-- Diagonal width choice. Any fixed-dimensional estimates which hold as the
round goes to infinity may be forced already at the current, growing width.
The additive lookahead allows for the finitely many changes of window at a boundary. -/
theorem exists_for (P : ℕ → ℕ → Prop) (hp : ∀ d, ∀ᶠ j in atTop, P d j) (look : ℕ) :
    ∃ W : Width9, ∀ᶠ j in atTop, ∀ u ≥ j, ∀ i ≤ W.d j + look, P i u := by
  let rad : ℕ → ℕ := fun _ => 0
  obtain ⟨C,hC⟩ := exists_cost_with_lookahead (fun _ => look+2) rad P hp
  let σ := stage C rad
  have hd : Tendsto (fun j => σ j + 2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right ..) (tendsto_stage C rad)
  refine ⟨⟨fun j => σ j + 2, fun _ => by omega,
    fun _ _ h => Nat.add_le_add_right (stage_mono C rad h) _,
    fun j => Nat.add_le_add_right (stage_succ_le C rad j) 2, hd⟩, ?_⟩
  filter_upwards [eventually_ge_atTop (start C rad 1)] with j hj
  have hpos : 0 < σ j := (le_stage_iff ..).mpr hj
  intro u hju i hi
  exact hC (σ j) hpos u ((start_stage_le C rad j).trans hju) i (by
    change i ≤ σ j + 2 + look at hi; omega)

end Width9

/-- Rolling clock data. `cost j` is the minimum factor index required by
round `j`'s local recipes and quantitative bounds. Round zero is handled
by choosing the initial mixed-radix prefix sufficiently large. -/
structure Grid9 where
  W : Width9
  cost : ℕ → ℕ

namespace Grid9

variable (G : Grid9)

def radius (j : ℕ) : ℕ := 6 * G.W.d j + 10
def cutoff (j : ℕ) : ℕ := max (G.cost j) (j + G.radius j)
def round : ℕ → ℕ := stage G.cutoff G.radius
def width (t : ℕ) : ℕ := G.W.d (G.round t)
def left (t : ℕ) : ℕ := t - G.width t
/-- Layer size, assigned by the epoch of the *endpoint*. -/
def k (t : ℕ) : ℕ := 2 ^ G.round t
/-- The maximum layer size that this *factor* will serve before it exits the window. -/
def capacity (c : ℕ) : ℕ := 2 ^ (G.round c + 1)
/-- Each true digit is preceded by a power-of-two buffer. -/
def buffer (c : ℕ) : ℕ := 2 ^ (G.round c + 1)
/-- Hue norm parameter. For `j` the label round it is of order `k_j^(3/2)`. -/
def hueDepth (c : ℕ) : ℕ := 2 ^ (G.round c + G.round c / 2 + 2)

theorem round_mono : Monotone G.round := stage_mono ..
theorem tendsto_round : Tendsto G.round atTop atTop := tendsto_stage ..
theorem round_succ (t : ℕ) : G.round (t+1) ≤ G.round t + 1 := stage_succ_le ..
theorem width_mono : Monotone G.width := G.W.mono.comp G.round_mono
theorem tendsto_width : Tendsto G.width atTop atTop := G.W.unbounded.comp G.tendsto_round

theorem width_succ (t : ℕ) : G.width (t+1) ≤ G.width t + 1 :=
  (G.W.mono (G.round_succ t)).trans (G.W.next _)

theorem left_mono : Monotone G.left := by
  apply monotone_nat_of_le_succ
  intro t
  have h := G.width_succ t
  unfold left
  omega

theorem left_succ (t : ℕ) : G.left (t+1) ≤ G.left t + 1 := by
  have h : G.width t ≤ G.width (t+1) := G.width_mono (Nat.le_succ t)
  unfold left
  omega

theorem local_round {s t : ℕ} (h : t ≤ s + G.radius (G.round t)) :
    G.round t ≤ G.round s + 1 :=
  local_stage G.cutoff G.radius (h.trans (Nat.add_le_add_left (le_max_right ..) s))

theorem local_width {s t : ℕ} (h : t ≤ s + G.radius (G.round t)) :
    G.width t ≤ G.width s + 1 :=
  (G.W.mono (G.local_round h)).trans (G.W.next _)

theorem local_k {s t : ℕ} (h : t ≤ s + G.radius (G.round t)) : G.k t ≤ G.capacity s :=
  Nat.pow_le_pow_right (by decide) (G.local_round h)

theorem capacity_eq (t : ℕ) : G.capacity t = 2 * G.k t := by simp [capacity,k,pow_succ,mul_comm]
theorem k_dvd_k {s t : ℕ} (h : s ≤ t) : G.k s ∣ G.k t :=
  pow_dvd_pow _ (G.round_mono h)
theorem k_pos (t : ℕ) : 0 < G.k t := pow_pos (by decide) _
theorem buffer_pos (t : ℕ) : 0 < G.buffer t := pow_pos (by decide) _
theorem buffer_even (t : ℕ) : 2 ∣ G.buffer t := by simp [buffer,pow_succ]
theorem two_le_buffer (t : ℕ) : 2 ≤ G.buffer t := Nat.le_of_dvd (G.buffer_pos t) (G.buffer_even t)

theorem round_deep (t : ℕ) : G.round t ≤ t - G.radius (G.round t) := by
  rcases Nat.eq_zero_or_pos (G.round t) with hj | hj
  · rw [hj]; exact Nat.zero_le _
  have h := (cost_le_start G.cutoff G.radius hj).trans (start_stage_le G.cutoff G.radius t)
  change G.cutoff (G.round t) ≤ t at h
  have h' := (le_max_right ..).trans h
  omega

theorem cost_le_round (t : ℕ) (hj : 0 < G.round t) : G.cost (G.round t) ≤ t :=
  (le_max_left ..).trans ((cost_le_start G.cutoff G.radius hj).trans (start_stage_le ..))

theorem cost_le_prefix (t : ℕ) {seed : ℕ} (hs : G.cost 0 ≤ seed) :
    G.cost (G.round t) ≤ seed + t := by
  rcases Nat.eq_zero_or_pos (G.round t) with hj | hj
  · simp only [hj]; omega
  · exact (G.cost_le_round t hj).trans (Nat.le_add_left ..)

theorem eventually_width_le : ∀ᶠ t in atTop, G.width t ≤ t := by
  filter_upwards [G.tendsto_round.eventually_ge_atTop 1] with t ht
  have h : G.round t + G.radius (G.round t) ≤ t :=
    (le_max_right ..).trans ((cost_le_start G.cutoff G.radius ht).trans (start_stage_le ..))
  change G.round t + (6*G.width t + 10) ≤ t at h
  omega

theorem width_eq_actual {t : ℕ} (ht : G.width t ≤ t) : t - G.left t = G.width t := by
  unfold left; omega

theorem left_round_le (t : ℕ) : G.round t ≤ G.left t := by
  have h := G.round_deep t
  change G.round t ≤ t - (6*G.width t+10) at h
  unfold left; omega

/-- Even across neighboring charts the layer divides every common bottom prefix,
not merely the prefix of its own target. -/
theorem round_le_other_left {u t : ℕ} (h : t ≤ u + 4 * G.width t + 5) :
    G.round t ≤ G.left u := by
  rcases le_total t u with htu | hut
  · exact (G.left_round_le t).trans (G.left_mono htu)
  have hd := G.width_mono hut
  have h' := G.round_deep t
  change G.round t ≤ t - (6*G.width t+10) at h'
  unfold left
  omega

theorem local_k_wall {s t c : ℕ} (h : t ≤ s+1) (hc : c ∈ Ico (G.left s) s) :
    G.k t ≤ G.capacity c := by
  apply G.local_k
  obtain ⟨hcs,hsc⟩ := mem_Ico.mp hc
  have : s ≤ c + G.width s := by change s-G.width s ≤ c at hcs; omega
  rcases le_total s t with hst | hts
  · have hd := G.width_mono hst
    change t ≤ c + (6*G.width t+10); omega
  · rcases le_total t c with htc | hct
    · omega
    have hnear : G.round s ≤ G.round c + 1 := G.local_round (by
      change s ≤ c + (6*G.width s+10); omega)
    have h₁ := G.W.mono hnear
    have h₂ := G.W.next (G.round c)
    have h₃ := G.width_mono hct
    change G.width s ≤ G.W.d (G.round c + 1) at h₁
    change G.W.d (G.round c + 1) ≤ G.width c + 1 at h₂
    change t ≤ c + (6*G.width t+10); omega

/-- Every earlier factor in either of two adjacent active walls is among the
small list which the newest sign row was balanced against. -/
def past (c : ℕ) := Ico (c - (2 * G.width c + 4)) c

theorem mem_past_of_wall {r c t : ℕ} (hr : r ∈ Ico (G.left t) t)
    (hc : c ∈ Ico (G.left t) t) (hrc : r < c) : r ∈ G.past c := by
  obtain ⟨hr₁,hr₂⟩ := mem_Ico.mp hr
  obtain ⟨hc₁,hc₂⟩ := mem_Ico.mp hc
  change t - G.width t ≤ r at hr₁
  change t - G.width t ≤ c at hc₁
  have hd := G.local_width (s := c) (t := t) (by
    change t ≤ c + (6*G.width t+10); omega)
  apply mem_Ico.mpr; omega

theorem card_past_le (c : ℕ) : (G.past c).card ≤ 2 * G.width c + 4 := by
  simp only [past, Nat.card_Ico]; omega

theorem two_pow_dvd_U (M : Model) (hb : ∀ c, 2 ∣ M.b c) (t : ℕ) : 2^t ∣ M.U t := by
  induction t with
  | zero => simp
  | succ t ht =>
    have hrad : 2 ∣ M.rad t :=
      ((hb t).trans (dvd_mul_right ..)).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    exact mul_dvd_mul ht hrad

theorem k_dvd_L_of_close (M : Model) (hb : ∀ c, 2 ∣ M.b c) (hleft : M.left = G.left)
    {u t : ℕ} (h : t ≤ u + 4 * G.width t + 5) : G.k t ∣ M.L u := by
  rw [Model.L,hleft]
  exact (pow_dvd_pow 2 (G.round_le_other_left h)).trans (two_pow_dvd_U M hb _)

end Grid9

end Erdos66.Roll
