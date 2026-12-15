import Submission.TypeIExistence
import Submission.TypeIIBox
import Submission.DispersionTest

/-! # A sufficient condition using both dispersions

The finite test uses rectangular sums on the longer and shorter inputs of
Type II, with no product restriction, and diagonal, model, coefficient and
shifted-correlation estimates. The same `w` is used on all those rectangles
and on the Type I interval. One may extend it outside the latter interval.
-/

namespace Erdos1057
open Finset Filter Dispersion
open scoped Topology

/-- The cost on every rectangle only needs a fixed power of the bit length
in savings. All choices in the dispersion can depend on the rectangle. -/
def PassesDispersion (U X : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ M N : ℕ, N ≤ M → M*N ≤ X → X/4 < 2*M*(2*N) →
    ∀ D : Box,
      (∀ m ∈ D.A, m ∈ Ioc U X ∧ m ∈ Ico M (2*M)) →
      (∀ n ∈ D.B, n ∈ Ioc U X ∧ n ∈ Ico N (2*N)) →
      (∀ m ∈ D.A, |D.a m| ≤ coefficientBound m) →
      (∀ n ∈ D.B, |D.b n| ≤ coefficientBound n) →
      ∃ h : D.Test w, 2000 * ((Nat.log 2 X : ℝ)+2)^3 * h.cost ≤ (X:ℝ)

theorem PassesDispersion.typeII {U X : ℕ} {w : ℕ → ℝ} (h : PassesDispersion U X w)
    {v : ℕ → ℝ} (hw : ∀ z ∈ Ioc (X/4) X, v z = w z) : TypeII U X v := by
  let E := (X:ℝ) / (2000 * ((Nat.log 2 X:ℝ)+2)^3)
  have hb : TypeIIBox U X w E := by
    intro M N h₁ h₂ h₃ A B ha hb a b hma hnb
    obtain ⟨H,hc⟩ := h M N h₁ h₂ h₃ ⟨A,B,a,b⟩ ha hb hma hnb
    exact H.estimate.trans ((le_div_iff₀' (by positivity)).mpr hc)
  have ht := hb.typeII (by unfold E; positivity)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X) (by
      rw [Nat.cast_succ,add_assoc,one_add_one_eq_two]
      exact le_of_eq (mul_div_cancel₀ _ (by positivity)))
  intro c d hc hd hu hu'
  have he : convError X v c d = convError X w c d :=
    sum_congr rfl fun z hz => by rw [hw z hz]
  rw [he]
  exact ht c d hc hd hu hu'

theorem carmichael_of_dispersion {a : ℕ} (ha : 1000000 ≤ a)
    (h : ∀ M : ℕ, ∃ l : ℕ, M ≤ l ∧ ∀ᶠ n : ℕ in atTop, ∃ v w : ℕ → ℝ,
      TypeIWeight a l n v ∧
      (∀ z ∈ Ioc (n^(20*l)/4) (n^(20*l)), v z = w z) ∧
      PassesDispersion (n^l) (n^(20*l)) w) :
    Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1) := by
  apply carmichael_of_typeII_weight ha
  intro M
  obtain ⟨l,hl,hw⟩ := h M
  refine ⟨l,hl,?_⟩
  filter_upwards [hw] with n h'
  obtain ⟨v,w,hI,he,hD⟩ := h'
  exact ⟨v,hI,hD.typeII he⟩

end Erdos1057
