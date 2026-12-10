import Submission.Proof.BoxCRT4

/-! Arithmetic and support data for a signed CRT sum on one occupied rectangle. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset
namespace Erdos970.Cell4
open BoxCRT4
noncomputable section

/-- Data exposed by clipping the true bank axes and matching their period to a floor
count. `high` permits the prime restriction on only one of the two branches. -/
structure Sheet (high : Bool) (M N w s v Y : ℕ) (A c : ℤ) (val U V : ℝ) where
  I : Finset ℕ
  K : Finset ℕ
  L : ℕ
  H : ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  pos : 0<w ∧ 0<s
  dyadI : I ⊆ Ico M (2*M)
  dyadK : K ⊆ Ico N (2*N)
  unitS : s.Coprime (v*w)
  unitI : ∀ m∈I, m.Coprime (v*w)
  unitK : ∀ n∈K, n.Coprime (v*w)
  primeI : high = true → ∀ m∈I, m.Prime ∧ m≠2
  red : IsCoprime A (v:ℤ)
  bad : ∀ p : ℕ, p.Prime → p∣w → ¬(p:ℤ)∣A-(v:ℤ)*c
  cpos : 0≤U ∧ 0≤V
  ha : ∀ m∈I, |a m|≤U
  hb : ∀ n∈K, |b n|≤V
  count : val = sumBox I K L H (fun m n ↦ a m*b n*jointErr w s v c A 0 Y m n)

end
end Erdos970.Cell4
