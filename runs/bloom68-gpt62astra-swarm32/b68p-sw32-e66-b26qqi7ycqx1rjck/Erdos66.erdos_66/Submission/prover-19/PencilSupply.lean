import Submission.PencilTile
import Submission.FlatPencil
import Submission.VerticalPatch

/-! # Absolute row error of the algebraic pencil before patching -/

namespace Erdos66.Pencil
open Finset

theorem unpatched_bound {k p : ℕ} [Fact p.Prime] (hp : 2 < p) (U : Finset (ZMod p))
    (hs : U.card=k) (hU : ∀ u∈U, u≠0) (hUV : ∀u∈U, ∀v∈U, u+v≠0)
    (he : ((∑ z : ZMod p, |CR.signedBin U U z| : ℤ) : ℝ) ≤ 2*(k:ℝ)*Real.sqrt k) (s t : ZMod p) :
    |((∑ u∈U, ∑ v∈U, CR.graphCount u v s t : ℕ) : ℝ)-(k:ℝ)^2| ≤ 2*(k:ℝ)*Real.sqrt k := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hb := CR.uniform_bound hF U U s t hU hU hUV
  rw [hs, ← sq] at hb
  apply le_trans _ he
  exact_mod_cast hb

/-- For arbitrarily large primes with the prescribed balanced quadratic characters and
separating colours, realize a genuine flat set with the stated uniform raw and live label caps.
The cutoff depends only on the fixed raw palette size, not on the number of colours or guards. -/
theorem tiles_at_large (k : ℕ) (hk : 2 ≤ k) (hev : Even k) : ∃ P₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], P₀ ≤ p → ∀ (s h : ℕ), 2 ≤ s → ∀ U : Finset (ZMod p),
    U.card = k → (∀ u∈U, u ≠ 0) → (∀ u∈U, ∀ v∈U, u+v ≠ 0) →
    (((∑ z : ZMod p, |CR.signedBin U U z| : ℤ) : ℝ) ≤ 2*(k:ℝ)*Real.sqrt k) →
    ∀ c : ZMod p → Fin h, Separating U c → ∃ t : Roll.Tile,
    t.p = p ∧ t.s = s ∧ t.K = k+k^2 ∧ t.H = (k+k^2)*h ∧ t.Good (50/Real.sqrt k) := by
  obtain ⟨P,hP⟩ := Patch.exists_patch (k^2/2)
  refine ⟨max P (k^2),?_⟩
  intro p hprime hp s h hs U hcard hU hUV he c hc
  obtain ⟨h1,h2⟩ := max_le_iff.mp hp
  obtain ⟨V,hV,hneg,hsid⟩ := hP p h1 hprime.out
  rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp (hev.pow_of_ne_zero (by decide : 2 ≠ 0)))] at hV
  apply tile_of_patched hk h2 hs U V c hcard hV hU hUV hc
  · exact (card_patched U V hU).trans (by rw [ZMod.card, hcard, hV])
  · exact patched_uniform U V hcard hU hUV hV hneg hsid (unpatched_bound (by nlinarith) U hcard hU hUV he)
end Erdos66.Pencil
