import Submission.Proof.GateSieveBracket60
import Submission.Proof.GateSieveMass60
import Submission.Proof.BrunBudget

/-! A two-sided block step: the hypotheses refer to whole restricted finsets. -/
namespace Erdos970.Research.Gate60.SieveAux
open Finset
open Brun (cut)
noncomputable section

/-- Extend a sieve on `s` by the block `P`, using approximations on each joint row of `P`.
Both truncations fit the same absolute-error budget. -/
theorem step {α : Type*} (T : Finset α) (H : ℕ → α → Prop) {s P : Finset ℕ} {ρ : ℕ → ℝ}
    (hdis : Disjoint s P) (hs₀ : 0 ≤ vol ρ s) (hρ : ∀ p ∈ P, 0 ≤ ρ p)
    (hP : ∀ p ∈ P, p.Prime) {z : ℕ} (hz : 1 ≤ z) (hzP : ∀ p ∈ P, p ≤ z)
    {B M δ F : ℝ} (hB : boost ρ P ≤ B * vol ρ P) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hF : 0 ≤ F)
    (t : ℕ) (hrow : ∀ A ∈ cut P (2*t+1),
      |((clean (row T H A) H s).card : ℝ) - (M * wt ρ A) * vol ρ s| ≤
        (M * wt ρ A) * vol ρ s * δ + F) :
    |((clean T H (s ∪ P)).card : ℝ) - M * vol ρ (s ∪ P)| ≤
      M * vol ρ (s ∪ P) * (B * (δ + ((2 : ℝ)^(2*t))⁻¹)) + F * (z : ℝ)^(2*t+1) := by
  let b := M * vol ρ s
  let f (A : Finset ℕ) : ℝ := joint (clean T H s) H A
  let ε := b * vol ρ P * (B * (δ + ((2 : ℝ)^(2*t))⁻¹)) + F * (z : ℝ)^(2*t+1)
  have hb : 0 ≤ b := mul_nonneg hM hs₀
  have hau : 0 ≤ boost ρ P := prod_nonneg fun p hp => by have := hρ p hp; positivity
  have hcut (u : ℕ) (hl : 2*t ≤ u) (hu : u ≤ 2*t+1) :
      |(∑ A ∈ cut P u, (-1 : ℝ)^A.card * f A) - b * vol ρ P| ≤ ε := by
    have heval := eval_cut hρ hb hδ u f (F := F) (by
      intro A hA
      have hA' : A ∈ cut P (2*t+1) :=
        mem_filter.mpr ⟨(mem_filter.mp hA).1, (mem_filter.mp hA).2.trans hu⟩
      dsimp only [f]
      rw [joint_clean, show b * wt ρ A = (M * wt ρ A) * vol ρ s by dsimp [b]; ring,
        show b * δ * wt ρ A = (M * wt ρ A) * vol ρ s * δ by dsimp [b]; ring]
      exact hrow A hA')
    have hpow : ((2 : ℝ)^u)⁻¹ ≤ ((2 : ℝ)^(2*t))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl)
    have hcard : ((cut P u).card : ℝ) ≤ (z : ℝ)^(2*t+1) := by
      exact_mod_cast (Brun.cut_card_le hP hz hzP u).trans (Nat.pow_le_pow_right hz hu)
    apply heval.trans
    apply add_le_add _ (mul_le_mul_of_nonneg_left hcard hF)
    calc
      _ ≤ b * boost ρ P * (δ + ((2 : ℝ)^(2*t))⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hpow) (mul_nonneg hb hau)
      _ ≤ b * (B * vol ρ P) * (δ + ((2 : ℝ)^(2*t))⁻¹) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hb) (by positivity)
      _ = _ := by ring
  have hV : M * vol ρ (s ∪ P) = b * vol ρ P := by
    rw [show vol ρ (s ∪ P) = vol ρ s * vol ρ P from prod_union hdis, ← mul_assoc]
  rw [hV, clean_union]
  obtain ⟨lo, hi⟩ := bracket (clean T H s) H P t
  have L := (abs_le.mp (hcut _ (by omega) le_rfl)).1
  have U := (abs_le.mp (hcut _ le_rfl (by omega))).2
  exact abs_le.mpr ⟨L.trans (sub_le_sub_right lo _), (sub_le_sub_right hi _).trans U⟩

end
end Erdos970.Research.Gate60.SieveAux
