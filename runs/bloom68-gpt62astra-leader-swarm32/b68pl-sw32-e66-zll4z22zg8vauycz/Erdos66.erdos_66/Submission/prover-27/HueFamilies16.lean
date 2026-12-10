import Submission.HueNat16
import Submission.HueRoots8
/-! The prime menu may be built directly from the nonempty normalized exceptional-family
criterion used in the prime-table orienting lemma. -/

namespace Erdos66.Roll.NatHue
open Finset

/-- A pointwise finite plane construction can use *normalized* hues and the
 denominator-cleared `ParQuad` equations, with right labels and a reference supplied. -/
theorem hueOK_of_norm_families {k p m C : ℕ} [Fact p.Prime] (hk : 0 < k) (slope : ℕ → ℕ)
    {α : Type*} [Fintype α] (H : Fin k → ZMod p → α)
    (hu : ∀ i : Fin k, (slope i : ZMod p) ≠ 0) (hpow : (Fintype.card α)^m ≤ p^C)
    (bound : ∀ (h : ℕ) (X Y : ZMod p) (B : Finset (Fin k)) (j : B → Fin k) (_r : B),
      (∀ z : B, (z.1 : ℕ) + (j z : ℕ) = h) →
      (∀ z : B, ∃ x y : ZMod p,
        PrimeHue.ParQuad (slope z.1 : ZMod p) (slope (j z)) X Y x ∧
        PrimeHue.ParQuad (slope z.1 : ZMod p) (slope (j z)) X Y y ∧ x ≠ y ∧
          H z.1 (x/(slope z.1 : ZMod p)) = H z.1 (y/(slope z.1 : ZMod p))) →
      Fintype.card B ≤ 4 * m.sqrt + 3) :
    Factor3.hueOK p k m C slope := by
  refine hueOK_of_field hk slope (fun i x => H i (x / (slope i : ZMod p))) hpow (fun h X Y => ?_)
  apply card_fieldBad_le_of_families
  intro B hB j x y hj hx hy hxy hH
  obtain ⟨r,hr⟩ := hB
  rw [← Fintype.card_coe]
  apply bound h X Y B j ⟨r,hr⟩ hj
  intro z
  exact ⟨x z,y z,(PrimeHue.parQuad_iff (hu _) (hu _)).2 (hx z),
    (PrimeHue.parQuad_iff (hu _) (hu _)).2 (hy z),hxy z,hH z⟩

end Erdos66.Roll.NatHue
