import Mathlib

/-! Real-level, integer-endpoint states of the ordinary two-phase Rosser recursion.
Use endpoint `⌈z⌉₊` for primes strictly below a real `z`. `false` means the
minus state, i.e. the next checked power for a passed edge is 2; `true` means 3.
All downstream estimates assume `Good` to preclude small logarithms. -/
namespace Pass31
open Finset Real

structure State where
  E : ℝ
  w : ℕ
  σ : Bool

def beta (σ : Bool) : ℕ := if σ then 3 else 2
noncomputable def State.ell (s : State) : ℝ := log s.E
noncomputable def State.param (s : State) : ℝ := s.ell / log s.w
def State.Good (s : State) : Prop := 2 ≤ s.w ∧ (s.w : ℝ) ≤ s.E
noncomputable def State.kids (s : State) : Finset ℕ :=
  (range s.w).filter (fun p => Nat.Prime p ∧ (p : ℝ)^beta s.σ ≤ s.E)
noncomputable def State.child (s : State) (p : ℕ) : State := ⟨s.E / p, p, !s.σ⟩
@[simp] theorem mem_kids {s : State} {p : ℕ} :
    p ∈ s.kids ↔ p < s.w ∧ Nat.Prime p ∧ (p:ℝ)^beta s.σ ≤ s.E := by simp [State.kids]
@[simp] theorem child_w (s : State) (p : ℕ) : (s.child p).w = p := rfl
@[simp] theorem child_E (s : State) (p : ℕ) : (s.child p).E = s.E / p := rfl
@[simp] theorem child_σ (s : State) (p : ℕ) : (s.child p).σ = !s.σ := rfl
lemma beta_two_le (σ : Bool) : 2 ≤ beta σ := by cases σ <;> decide
lemma child_logp_le {s : State} {p : ℕ} (hp : p ∈ s.kids) : 2 * log p ≤ s.ell := by
  obtain ⟨_, hpr, hE⟩ := mem_kids.mp hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
  have hp2 := (pow_le_pow_right₀ hp1 (beta_two_le s.σ)).trans hE
  simpa [State.ell, log_pow] using log_le_log (by positivity) hp2
lemma Good.ell_pos {s : State} (h : s.Good) : 0 < s.ell := by
  apply log_pos
  exact lt_of_lt_of_le (by exact_mod_cast (h.1 : 2 ≤ s.w)) h.2
lemma Good.log_w_pos {s : State} (h : s.Good) : 0 < log s.w := log_pos (by exact_mod_cast h.1)
lemma Good.one_le_param {s : State} (h : s.Good) : 1 ≤ s.param := by
  rw [State.param, le_div_iff₀ (Good.log_w_pos h), one_mul]; exact log_le_log (by exact_mod_cast (zero_lt_two.trans_le h.1)) h.2
lemma good_child {s : State} {p : ℕ} (hp : p ∈ s.kids) : (s.child p).Good := by
  obtain ⟨_, hpr, hE⟩ := mem_kids.mp hp
  refine ⟨hpr.two_le, (le_div_iff₀ (by exact_mod_cast hpr.pos)).mpr ?_⟩
  rw [child_w, ← pow_two]; exact (pow_le_pow_right₀ (by exact_mod_cast hpr.one_le) (beta_two_le _)).trans hE
lemma ell_child {s : State} {p : ℕ} (hp : p ∈ s.kids) : (s.child p).ell = s.ell - log p := by
  have he : s.E ≠ 0 := ((pow_pos (Nat.cast_pos.mpr (mem_kids.mp hp).2.1.pos) _).trans_le
    (mem_kids.mp hp).2.2).ne'
  exact Real.log_div he (Nat.cast_ne_zero.mpr (mem_kids.mp hp).2.1.ne_zero)
lemma ell_half_le_child {s : State} {p : ℕ} (hp : p ∈ s.kids) : s.ell / 2 ≤ (s.child p).ell := by rw [ell_child hp]; linarith [child_logp_le hp]

noncomputable def State.transfer (s : State) (f : State → ℝ) : ℝ := ∑ p ∈ s.kids, f (s.child p)
noncomputable def Q (j : ℕ) (G : Bool → ℝ → ℝ) (s : State) : ℝ :=
  ∑ p ∈ s.kids, (1/(p:ℝ))*(s.ell/(s.child p).ell)^j * G (!s.σ) (s.child p).param
noncomputable def b (u : ℝ) : ℝ := 1/(1+u)^2
noncomputable def barrier (H J : Bool → ℝ → ℝ) (t : ℝ) (s : State) : ℝ :=
  s.E / s.ell^2 * (H s.σ s.param + t/s.ell * J s.σ s.param)

end Pass31
