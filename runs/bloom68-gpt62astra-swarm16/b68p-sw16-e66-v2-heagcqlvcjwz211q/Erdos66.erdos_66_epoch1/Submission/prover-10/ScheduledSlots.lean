import Submission.SlotCertificate
import Submission.ScheduleAdapter
import Submission.StreamCounts

/-! # Initializing a single physical stream from rankwise local slot certificates

All slot certificates on this stream refer to the same configuration of masks, colors
and density factors, including their interpretation at the initial (always free) digit.
-/

noncomputable section
namespace Erdos66.ScheduledSlots
open Finset Real Filter Sliding SlotCertificate Erdos66.Stream

/-- Worst-case weight above any cut in a cell of this rank, including all of its last
    radix. Used for the residual estimate, not for the MGF at a compressed near target. -/
def W (k : ℕ) : ℕ := G k ^ (k^2+1)

def loops (k : ℕ) : ℕ := 2*32^(k^2)

def trim (k : ℕ) : ℝ := loops k + (4096 * ((k:ℝ)+1)^2)^2 * W k

/-- A rank is entered only after paying for both the number of representatives in a
    row of the residual event and the number of rows charged to that event. -/
irreducible_def F (k : ℕ) : ℝ := max (((k:ℝ)+1)^2) (max (W k:ℝ) ((trim k)^2))

abbrev GoodWindow : Prop := ∀ k : ℕ, ∀ᶠ X : ℝ in atTop,
  ∃ b : ℕ, 1 < b ∧ Good k b ∧ X ≤ log b ∧ log b ≤ 64*X

def init (h : GoodWindow) : Chain Good F := (Sliding.exists_chain Good F h).some

lemma F_rank (k : ℕ) : ((k:ℝ)+1)^2 ≤ F k := by rw [F_def]; exact le_max_left ..
lemma F_W (k : ℕ) : (W k:ℝ) ≤ F k := by rw [F_def]; exact (le_max_left ..).trans (le_max_right ..)
lemma F_trim (k : ℕ) : (trim k)^2 ≤ F k := by rw [F_def]; exact (le_max_right ..).trans (le_max_right ..)
lemma eps_tendsto : Tendsto RankBudget.eps atTop (nhds 0) := by
  have h1 : Tendsto (fun k:ℕ ↦ (k:ℝ)+1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp h1)

lemma W_mono : Monotone W := by
  intro a b hab
  exact (Nat.pow_le_pow_left (G_mono hab) _).trans (Nat.pow_le_pow_right (G_pos _) (by gcongr))

variable {D : ℕ→ℝ} (s : Chain Good D)

/-- Chain-indexed slot data (before prepending the finite initial dummy slot). -/
def dataAt (j : ℕ) : ScalarSlot (s.r j) (s.B j) := (s.good j).some

def mask (j : ℕ) : Finset ℕ := (dataAt s j).S
def color (j : ℕ) : ℕ → ℕ := (dataAt s j).col

def C := s.config (mask s) (color s)

/-- Physical arrays, including dummy at zero. Its prime/density factor and row bound
    are both 1, and its local error parameters are zero. -/
def prime : ℕ → ℕ | 0 => 1 | j+1 => (dataAt s j).p
def radixCost : ℕ → ℕ | 0 => 1 | j+1 => G (s.r j)
def rowError : ℕ → ℝ | 0 => 0 | j+1 => delta (s.r j)
def markError : ℕ → ℝ | 0 => 0 | j+1 => gamma (s.r j)

def mark (u : ℕ) : ℕ × ℕ → Prop := ambiguous ((C s).S u) ((C s).color u)

def alphabet (u : ℕ) : ℕ := ((C s).S u |>.image ((C s).color u)).card

def profiles (u : ℕ) : ℕ := (1+2*(alphabet s u)^2) ^ (2*radixCost s u)

lemma prime_pos (j : ℕ) : 0 < prime s j := by cases j with | zero => exact Nat.zero_lt_one | succ i => exact (dataAt s i).prime.pos
lemma prime_sq_le (j : ℕ) : (prime s j)^2 ≤ (C s).B j := by
  cases j with
  | zero => change 1^2 ≤ s.Q 0; have hp := s.posQ 0; omega
  | succ i => exact (dataAt s i).p_sq_le

lemma profile_log (i r : ℕ) (hr : r ≤ s.r i+4) :
    (r+1:ℝ)^2 * log (profiles s (i+1)) ≤ RankBudget.eps r * log (prime s (i+1)) :=
  (dataAt s i).profile_log _ hr

lemma counts : CountsHyp (C s) (radixCost s) := by
  constructor
  · intro i; exact Nat.zero_lt_of_lt (s.aug_pos i)
  · rintro (_ | i) x hx
    · exact (notMem_empty _ hx).elim
    · exact (dataAt s i).bounded x hx
  · rintro (_ | i)
    · exact Nat.zero_lt_one
    · exact G_pos _
  · rintro (_ | i)
    · change card (∅ : Finset ℕ)^2 ≤ 1^2*s.Q 0; simp
    · exact (dataAt s i).size_sq_le
  · rintro (_ | i) n
    · change (((∅:Finset ℕ)×ˢ∅).filter _).card ≤ 1; simp
    · exact (dataAt s i).pair_le n

lemma pinned (i : ℕ) : ∀ a ∈ (C s).S i ×ˢ (C s).S i, ∀ u ∈ (C s).S i ×ˢ (C s).S i,
    (C s).color i a.1=(C s).color i u.1 → (C s).color i a.2=(C s).color i u.2 →
    a.1+a.2 ≡ u.1+u.2 [MOD (C s).B i] → a.1+a.2=u.1+u.2 := by
  cases i with
  | zero => change ∀ a ∈ (∅:Finset ℕ)×ˢ∅, _; simp
  | succ i => exact (dataAt s i).pinned

lemma fiber_le (i : ℕ) : ∀ a ∈ (C s).S i ×ˢ (C s).S i, (fiber ((C s).S i) ((C s).color i) a).card ≤ 2 := by
  cases i with
  | zero => change ∀ a ∈ (∅:Finset ℕ)×ˢ∅, _; simp
  | succ i => exact (dataAt s i).fiber_le

lemma loopable (i : ℕ) : ∀ (t : Fin ((C s).B i)) (c : Fin 2), ∃ V : Finset ℕ, V.card ≤ 16 ∧
    ∀ a ∈ (C s).S i, ∀ u ∈ (C s).S i, (C s).color i a=(C s).color i u →
      a+u+c.val ≡ t.val [MOD (C s).B i] → a∈V := by
  cases i with
  | zero => intro t c; refine ⟨∅,by simp,?_⟩; change ∀a∈(∅ : Finset ℕ), _; simp
  | succ i => exact (dataAt s i).loops

lemma weightLoss_bound : ∀ᶠ i : ℕ in atTop,
    weightLoss (radixCost s) ((C s).lo (i+1)) (i+1+1) ≤ W (s.r i) := by
  filter_upwards [s.prefix_bounds] with i h
  change (∏ j ∈ Ico (s.lo i+1) (i+1+1), radixCost s j) ≤ _
  rw [← Finset.prod_Ico_add' (radixCost s) (s.lo i) (i+1) 1]
  refine (Finset.prod_le_pow_card _ _ (G (s.r i)) ?_).trans ?_
  · intro j hj; exact G_mono (s.rank_mono (Nat.le_of_lt_succ (mem_Ico.mp hj).2))
  · rw [Nat.card_Ico]
    exact Nat.pow_le_pow_right (G_pos _) (by have := s.lo_le i; have := h.2.2.2; omega)

end Erdos66.ScheduledSlots
end
