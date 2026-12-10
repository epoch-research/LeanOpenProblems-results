import Submission.Proof.UnitAP17
/-! Natural unit residue specialization, including the extra floor endpoint. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.UnitAP17
open Finset Filter
open scoped ArithmeticFunction.Moebius

theorem unit_windows (h:CharWindows) (C A:ℕ) : ∀ᶠ x:ℕ in atTop, ∀q:ℕ,(q:ℝ)≤(Real.log x)^C → 0 < q →
    ∀r:(ZMod q)ˣ,∀y:ℕ,x≤y → y≤2*x+1 → |∑n∈Ioc x y with ((n:ℕ):ZMod q)=r,(μ n:ℝ)| ≤ (x:ℝ)/(Real.log x)^A := by
  filter_upwards [all_windows h C A] with x hx q qb qpos r y y1 y2
  let : NeZero q := ⟨qpos.ne'⟩
  let a := (r:ZMod q).val
  have eq : (a:ZMod q)=r := ZMod.natCast_zmod_val _
  have cop := (ZMod.isUnit_iff_coprime a q).mp (eq.symm ▸ r.isUnit)
  simpa only [←eq,ZMod.natCast_eq_natCast_iff] using hx q a y qpos qb cop y1 y2

end Erdos970.UnitAP17