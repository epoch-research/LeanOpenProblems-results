import Submission.SmallSieve
import Submission.Reserve
import Submission.Shapes
/-! Any one progression of suitable length has very few visits. Indeed, a dense
set of visits gives many copies of the same path shape. Each prime not
annihilating the direction then excludes `b` distinct parameter classes. -/
noncomputable section
namespace Moat.Sieve
open Finset Filter
open scoped BigOperators

private theorem period_budget {C D b : ℕ} (hb : 4*C*D+D+2 ≤ b) :
    1 + 4*(↑(C*b:ℕ):ℤ)*↑(D*b:ℕ) ≤ ↑(b^3:ℕ) - ↑(D*b:ℕ) := by
  have he : 1 + 4*(C*b)*(D*b) + D*b ≤ b^3 := by
    calc
      _ ≤ b^2 + 4*(C*b)*(D*b) + D*b^2 := by
        have he : 1 ≤ b := by omega
        have hl : b ≤ b^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ he
        exact Nat.add_le_add (Nat.add_le_add (he.trans hl) le_rfl) (Nat.mul_le_mul_left _ hl)
      _ = (4*C*D+D+1) * b^2 := by ring
      _ ≤ b * b^2 := Nat.mul_le_mul_right _ (by omega)
      _ = b^3 := by ring
  rw [le_sub_iff_add_le]; exact_mod_cast he

theorem obstruction (K : ℕ) : ∃ C : ℕ, ∀ᶠ b : ℕ in atTop,
    ∀ {N : ℕ} {z : Path}, Walk K N z → Avoid (2^(C*b)) N z →
    ∀ (x v : GaussianInt), v ≠ 0 → nn v ≤ 2^(2^b) →
    ∀ T ⊆ times (b^3), E (↑(b^3:ℕ) - 5*b) ≤ ((T : Finset ℕ).card:ℝ) →
      (∀ m ∈ T, ∃ t < N, z t = x + m • v) → False := by
  let D := (2*K+1)^2+10
  obtain ⟨C,hC⟩ := reserve D K
  refine ⟨C,?_⟩
  filter_upwards [hC, eventually_ge_atTop 100, eventually_ge_atTop (4*C*D+D+2)] with b h hb hb'
  intro N z w av x v hv hn T hT hT' hx
  obtain ⟨W,hW,hW',y,hy,hy'⟩ := common_shape w av hb x v hv T hT' hx
  obtain ⟨I,A,hI,hr,ha⟩ := h v hv hn y hy
  rw [← Nat.cast_mul] at hr
  have hs := small_sieve (D*b) hI A hr (hW.trans hT) (fun m hm ↦ ha m (hy' m hm))
  have ht := E_sum_le (le_refl (E (↑(b^3:ℕ)-↑(D*b:ℕ)))) (E_le.mpr (period_budget hb'))
  have hu := E_le.mp (hW'.trans (hs.trans ht))
  have hd : (↑(D*b:ℕ):ℤ) = (↑((2*K+1)^2+6:ℕ):ℤ)*b+4*b := by
    unfold D; push_cast; ring
  omega
end Moat.Sieve
