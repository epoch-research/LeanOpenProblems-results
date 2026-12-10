import Submission.Proof.PaletteScheme20
import Submission.Proof.RectScheme20
import Submission.Proof.FiscalPaletteScope13
import Submission.Proof.Active17

/-! A genuinely funded diagnostic campaign on one canonical dense box. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Scheme20
open Finset Filter Brun18.DelMeso Brun18.DelMeso.Keys
open ShelfFiscal17 Box21 RectRun17

/-- A candidate-window estimate on a genuine physical parent. The test, period,
key and length are fixed together. Very expensive periods need not be tested. -/
def Offer (T : Test) (a : ℤ) (H M w L Z : ℕ) (c : ℝ) : Prop :=
  ∀ m q : ℕ, Ready 4 L w (w^2) q m (key (-a) H M m) M c → M ≤ q →
    (catalog T M q (key (-a) H M m)).card * w^Z ≤ q

/-- The word bank and K (hence the threshold and required saving) precede H. The
true post-split edges are used unchanged, not thinned separately at each pivot. -/
theorem market {g : ℕ} (hg : 0<g) (K L : ℕ) {c : ℝ} (hc : 0<c)
    (words : Finset (List ℕ)) : ∀ᶠ H : ℕ in atTop,
    ∀ (a : ℤ) (bad : Finset Pair) (t : Box21.Key) (J : ℕ) (α : ℝ),
    let w := gridW g H
    let x := run a H g (K+6) (w^2) bad t
    Dense bad H.sqrt J (avoids (w^2).primesLE) α t →
    (∀ y ∈ x.B, (w:ℝ)^c ≤ (length x.b x.Y (CloudBook.stride x.g y):ℝ) ∧
      length x.b x.Y (CloudBook.stride x.g y) ≤ w^L) →
    ∀ (P : Finset ℕ) (rate : ℕ→ℝ) (tiny : Test) (sparse : Finset ℕ → List ℕ → Test),
      (∀p∈P,0<p) → (∀p∈P,0≤rate p) → (∀p∈P,rate p≤1) →
      (∀ y∈x.B, Funded P rate words tiny sparse x w (K+2) y) →
      Offer tiny a H (primorial w) w L (2*(K+6+2)+8) c →
      (∀ S ⊆ P, ∀ r ∈ words, Offer (sparse S r) a H (span w S) w L (2*(K+6+2)+8) c) →
      ∃ d : Scheme ℕ Index, Tests x d H g (K+6) 4 := by
  filter_upwards [FiscalPaletteScope13.eventually_edges hg, ready (κ:=Index) hg hc L 4,
    (grid_tends hg).eventually_ge_atTop (words.card+1)] with H hm hr hw
  intro a bad t J α w x den hl P rate tiny sparse hp h0 h1 hf ht hs
  have wx : 1 ≤ w := by dsimp only [w]; omega
  obtain ⟨masks,hM,hcov⟩ := stockpile P rate words tiny sparse x w (K+2) 3 wx
    (hm bad J _ α t den) hp h0 h1 hf
  let b := stock P words tiny sparse masks
  let d := b.standard H g
  have hready (s : ℕ) (hi : s ∈ band 5 H) (k : Index) (y : ℕ×ℕ) (hy : y ∈ x.active d s k)
      (q : ℕ) (hq : q ∈ Meso17.shell s) :=
    hr (w^2) (K+6) a bad t H.sqrt J α le_rfl den hl d s k s hi rfl y hy q hq
  refine ⟨d, b.standard_ok x H g (K+5) hM hw hcov ?_ ?_⟩
  · intro s hi y hy q hq
    have ok := hready s hi none y hy q hq
    exact ht _ _ ok (by exact_mod_cast (core_price w).trans ok.fits.le)
  · intro s hi S _ r hR hSP hPaid y hy q hq
    have ok := hready s hi (some (S,r)) y hy q hq
    exact hs S hSP r hR _ _ ok (by exact_mod_cast hPaid.2.trans ok.fits.le)

end Erdos970.Scheme20
