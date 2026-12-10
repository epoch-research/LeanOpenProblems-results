import FormalConjecturesUtil

/-! # Delayed growing levels with arbitrarily long plateaus -/
open Filter
open scoped Topology
namespace Erdos66.LevelLadder

def enter (start lag : ℕ) (need : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (need (start+n+1)) (enter start lag need n + start+n+1+lag)

private lemma enter_gap (s h : ℕ) (need : ℕ → ℕ) (n : ℕ) :
    enter s h need n + s+n+1+h ≤ enter s h need (n+1) := le_max_right ..

private lemma self_le_enter (s h : ℕ) (need : ℕ → ℕ) (n : ℕ) : n ≤ enter s h need n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := enter_gap s h need n; omega

def index (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) := Nat.findGreatest (fun k ↦ enter s h need k ≤ t) t

def level (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) := s + index s h need t

private lemma enter_index (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) :
    enter s h need (index s h need t) ≤ t :=
  Nat.findGreatest_spec (P := fun k ↦ enter s h need k ≤ t) (Nat.zero_le t) (Nat.zero_le t)

private lemma le_index {s h : ℕ} {need : ℕ → ℕ} {t k : ℕ} (hk : enter s h need k ≤ t) :
    k ≤ index s h need t := Nat.le_findGreatest ((self_le_enter _ _ _ _).trans hk) hk

@[simp] theorem level_zero (s h : ℕ) (need : ℕ → ℕ) : level s h need 0 = s := by
  simp [level,index]

theorem level_mono (s h : ℕ) (need : ℕ → ℕ) : Monotone (level s h need) := by
  intro t u htu
  exact Nat.add_le_add_left (le_index ((enter_index s h need t).trans htu)) _

theorem level_ge (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) : s ≤ level s h need t := Nat.le_add_right ..

theorem level_le (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) : level s h need t ≤ s + t :=
  Nat.add_le_add_left (Nat.findGreatest_le _) _

theorem level_top (s h : ℕ) (need : ℕ → ℕ) : Tendsto (level s h need) atTop atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [eventually_ge_atTop (enter s h need k)] with t ht
  exact (le_index ht).trans (Nat.le_add_left _ _)

theorem level_recent (s h : ℕ) (need : ℕ → ℕ) (t u : ℕ) (hclose : t ≤ u + level s h need t + h) :
    level s h need t ≤ level s h need u + 1 := by
  have ht := enter_index s h need t
  unfold level at *
  cases hn : index s h need t with
  | zero => omega
  | succ n =>
    rw [hn] at ht hclose
    have hg := enter_gap s h need n
    have hprior : enter s h need n ≤ u := by omega
    have := le_index hprior
    omega

theorem level_step (s h : ℕ) (need : ℕ → ℕ) (hs : 0 < s) (t : ℕ) :
    level s h need (t+1) ≤ level s h need t + 1 :=
  level_recent s h need (t+1) t (by have := level_ge s h need (t+1); omega)

theorem level_slow (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) :
    level s h need t ≤ level s h need (t - level s h need t) + 1 :=
  level_recent s h need _ _ (by omega)

theorem need_level (s h : ℕ) (need : ℕ → ℕ) (t : ℕ) :
    level s h need t = s ∨ need (level s h need t) ≤ t := by
  cases hk : index s h need t with
  | zero => left; simp [level, hk]
  | succ k =>
    right
    have hh := enter_index s h need t
    rw [hk] at hh
    simpa only [level, hk, Nat.add_succ] using (le_max_left _ _).trans (show enter s h need (k+1) ≤ t from hh)

theorem exists_level (s h : ℕ) (hs : 0 < s) (T : ℕ → ℝ) :
    ∃ (g : ℕ → ℕ) (A : ℝ), 1 ≤ A ∧ g 0=s ∧ (∀ t, s ≤ g t) ∧ Monotone g ∧ Tendsto g atTop atTop ∧
      (∀ t, g (t+1) ≤ g t + 1) ∧ (∀ t u, t ≤ u + g t + h → g t ≤ g u + 1) ∧
      (∀ t, g t ≤ s+t) ∧ (∀ t : ℕ, T (g t) ≤ A * 2^t) := by
  let need := fun r ↦ ⌈T r⌉₊
  let g := level s h need
  let A := max 1 (T s)
  refine ⟨g,A,le_max_left _ _,level_zero ..,level_ge s h need,level_mono ..,level_top ..,
    level_step _ _ _ hs,level_recent s h need,level_le s h need,?_⟩
  intro t
  have hp : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  rcases need_level s h need t with hz | hu
  · change T (level s h need t) ≤ _
    rw [hz]
    exact (show T s ≤ A from le_max_right _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (show 0 ≤ A from zero_le_one.trans (le_max_left _ _)))
  · have hk : (t:ℝ) ≤ 2^t := by exact_mod_cast (Nat.lt_two_pow_self (n := t)).le
    have hT : T (g t) ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast hu)
    exact (hT.trans hk).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ A from le_max_left _ _) (zero_le_one.trans hp))

end Erdos66.LevelLadder
