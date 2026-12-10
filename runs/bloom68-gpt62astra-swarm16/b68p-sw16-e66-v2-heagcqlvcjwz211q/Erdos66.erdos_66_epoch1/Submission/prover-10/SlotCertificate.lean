import Submission.RankBudget

/-! # Rank-indexed interface of a physical prime slot

This module describes the properties used by the infinite construction; it makes no
reference to the number field used to construct the colors. All finite sets in this
interface consist of ordinary natural digit values (not elements of the finite field).
-/

namespace Erdos66.SlotCertificate
open RankBudget Finset Real
noncomputable section

/-- Ideal number of ordered representations per target in the shared-active state. -/
def g (k : ℕ) : ℕ := K k * H k
/-- Crude upper row bound used both by the count descriptor and by the far estimates. -/
def G (k : ℕ) : ℕ := 16*g k
/-- Relative local error for the undistinguished row. -/
def delta (k : ℕ) : ℝ :=
  (4*(K k:ℝ)+10*(H k:ℝ)*(K k:ℝ)^(3/4:ℝ))/((H k:ℝ)*(K k:ℝ))
/-- Relative local error for pairs with a second representation of the same color pair. -/
def gamma (k : ℕ) : ℝ := 32*((m k:ℝ)+1)/K k

@[simp] theorem g_pos (k : ℕ) : 0 < g k := Nat.mul_pos (K_pos _) (H_pos _)
@[simp] theorem G_pos (k : ℕ) : 0 < G k := Nat.mul_pos (by decide) (g_pos _)
@[simp] theorem delta_nonneg (k : ℕ) : 0 ≤ delta k := by unfold delta; positivity
@[simp] theorem gamma_nonneg (k : ℕ) : 0 ≤ gamma k := by unfold gamma; positivity

theorem K_mono : Monotone K := fun _ _ h ↦ Nat.pow_le_pow_left (monotone_core h) _
theorem H_mono : Monotone H := monotone_core
theorem g_mono : Monotone g := fun _ _ h ↦ Nat.mul_le_mul (K_mono h) (H_mono h)
theorem G_mono : Monotone G := fun _ _ h ↦ Nat.mul_le_mul_left 16 (g_mono h)

theorem delta_le_one (k : ℕ) : delta k ≤ 1 := by
  have hx := normal_budget (k:=k) (r:=0) (by omega) (V:=1) (by norm_num) (by norm_num)
  simpa [delta,eps] using hx

/-- A single modular row in natural-valued digit coordinates (incoming carry 0). -/
def row (b : ℕ) (S : Finset ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (S×ˢS).filter (fun z ↦ z.1+z.2+0 ≡ n [MOD b])
/-- Ordered ordinary sum and equal endpoints in the color table. -/
def fiber (S : Finset ℕ) (col : ℕ → ℕ) (z : ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (S×ˢS).filter fun u ↦ u.1+u.2 = z.1+z.2 ∧ col u.1=col z.1 ∧ col u.2=col z.2

def ambiguous (S : Finset ℕ) (col : ℕ→ℕ) (z : ℕ×ℕ) : Prop := ∃u∈fiber S col z, u≠z

noncomputable def markedRow (b : ℕ) (S : Finset ℕ) (col : ℕ → ℕ) (n : ℕ) : Finset (ℕ×ℕ) := by
  classical exact (row b S n).filter (ambiguous S col)

/-- The deterministic rank-slot data needed for all physical, profile and probability bounds. -/
structure ScalarSlot (k b : ℕ) where
  S : Finset ℕ
  col : ℕ → ℕ
  p : ℕ
  prime : p.Prime
  base_eq : b = g k * p^2
  size_eq : S.card = g k * p
  bounded : ∀ x ∈ S, x < b
  close : ∀ n < b, |((row b S n).card:ℝ) - g k| ≤ delta k * g k
  marked : ∀ n < b, ((markedRow b S col n).card:ℝ) ≤ gamma k * g k
  pinned : ∀ a ∈ S×ˢS, ∀ u ∈ S×ˢS, col a.1=col u.1 → col a.2=col u.2 →
    a.1+a.2 ≡ u.1+u.2 [MOD b] → a.1+a.2=u.1+u.2
  fiber_le : ∀ a ∈ S×ˢS, (fiber S col a).card ≤ 2
  loops : ∀ (t : Fin b) (c : Fin 2), ∃ V : Finset ℕ, V.card ≤ 16 ∧
    ∀ a ∈ S, ∀ u ∈ S, col a=col u → a+u+c.val ≡ t.val [MOD b] → a∈V
  profile_log : ∀ r : ℕ, r ≤ k+4 →
    (r+1:ℝ)^2 * log (((1+2*(S.image col).card^2)^(2*G k) : ℕ):ℝ) ≤ eps r*log p

abbrev Good (k b : ℕ) : Prop := Nonempty (ScalarSlot k b)

variable {k b : ℕ} (d : ScalarSlot k b)

include d in
@[simp] theorem ScalarSlot.bpos : 0 < b := (Nat.mul_pos (g_pos _) (Nat.pow_pos d.prime.pos)).trans_eq d.base_eq.symm

theorem ScalarSlot.p_sq_le : d.p^2 ≤ b := (Nat.le_mul_of_pos_left _ (g_pos k)).trans_eq d.base_eq.symm

theorem ScalarSlot.p_le : d.p ≤ b := Nat.le_trans (by simpa only [sq] using Nat.le_mul_of_pos_right d.p d.prime.pos) d.p_sq_le

theorem ScalarSlot.density : d.S.card * d.p = b := Eq.trans (by rw [d.size_eq]; ring) d.base_eq.symm

theorem ScalarSlot.size_sq_le : d.S.card^2 ≤ (G k)^2 * b := by
  rw [d.size_eq,mul_pow,G,mul_pow]
  conv_rhs => arg 2; rw [d.base_eq]
  calc _ ≤ (g k)^2 * d.p^2 * (16^2*g k) := Nat.le_mul_of_pos_right _ (by have := g_pos k; positivity)
       _ = _ := by ring

theorem ScalarSlot.pair_le (n : ℕ) :
    (((d.S ×ˢ d.S).filter fun z ↦ (z.1+z.2)%b=n%b).card) ≤ G k := by
  have h := d.close (n%b) (Nat.mod_lt _ d.bpos)
  have heq : row b d.S (n%b) = ((d.S ×ˢ d.S).filter fun z ↦ (z.1+z.2)%b=n%b) := by
    ext z; simp only [row,Nat.ModEq,Nat.add_zero,Nat.mod_mod]
  rw [heq] at h
  have hu := (le_abs_self _).trans h
  have hd := mul_le_mul_of_nonneg_right (delta_le_one k) (Nat.cast_nonneg (α:=ℝ) (g k))
  unfold G; exact_mod_cast (show (((d.S ×ˢ d.S).filter fun z ↦ (z.1+z.2)%b=n%b).card:ℝ) ≤ 16*(g k:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) (g k)])

end
end Erdos66.SlotCertificate
