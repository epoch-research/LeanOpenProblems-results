import Submission.Proof.LeftFace13
import Submission.Proof.RectRun17

/-! # Same-pivot income of the canonical one-scheme selector -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Face13
open Finset Filter Box21 ShelfFiscal17 RectRun17 Brun18.DelMeso.Keys

/-- Index type of all actual tests. The type stays fixed while the finite
set of tests, and their signed common scheme, may depend on the row. -/
abbrev TestIndex := Option (Finset ℕ × List ℕ)

def Right : Prop := ∀ (K N:ℕ) (δ c α:ℝ), 499≤K → 100≤N → 0<δ → 0<c → c<1 → 0<α → α≤1 →
  ∀ᶠ H:ℕ in atTop, ∀ (a:ℤ) (B:Finset Pair) (t:Box21.Key),
    shape K N α H B t → rows K N δ c H a B →
    ∃d:Scheme ℕ TestIndex, Tests (run a H (500*N) (K+6) ((gridW (500*N) H)^2) B t) d H (500*N) (K+6) 4

end Erdos970.Face13
