import Submission.Proof.RunHost17

/-! Sharp transfer from a real cofactor cap on the original bad pairs to the
signed Keys length required by `RectRun17.actual`. No change of pivot or exponent. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.FiscalLength13
open Brun18.DelMeso.Keys Box21

lemma length_le_of_cofactor (b : ℤ) {H m ell : ℕ} (hm : 0 < m)
    (hc : (H : ℝ) / m ≤ ell) : length b H m ≤ ell := by
  have hreal := (div_le_iff₀ (by exact_mod_cast hm : 0 < (m : ℝ))).mp hc
  have hn : H ≤ m * ell := by exact_mod_cast hreal.trans_eq (mul_comm _ _)
  apply le_of_not_gt
  intro h
  have h' : base b m + m * ell < H := (lt_count hm (base_lt b hm)).mp h
  omega

/-- Same `bad`, `t`, signed origin and integral `ell` as in f705. In f711 take
`ell = w^(K+1)`; use `Nat.cast_pow` on its real upper bound. -/
theorem edge_lengths {bad : Finset Pair} {R J : ℕ} {P : ℕ → Prop} {α : ℝ} {t : Box21.Key}
    (den : Dense bad R J P α t) (a : ℤ) {H ell : ℕ}
    (cap : ∀ v ∈ bad, 0 < v.1.lcm v.2 ∧ (H : ℝ) / (v.1.lcm v.2 : ℝ) ≤ ell) :
    ∀ u ∈ edges bad t, length (-a) H (t.1 * u.1 * u.2) ≤ ell :=
  RectRun17.cap_of_all den (fun v hv ↦ length_le_of_cofactor (-a) (cap v hv).1 (cap v hv).2)

end Erdos970.FiscalLength13
