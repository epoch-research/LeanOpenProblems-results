import Submission.Proof.RowRead13
import Submission.Proof.PivotInput21
import Submission.Proof.ShelfFiscal17

/-! # Common data of the hot-row and empirical branches

There is no import of either branch here. The operations are the genuine
signed row and the actual deterministic outer wheel. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Face13
open Finset Filter Real Box21 ShelfFiscal17

def hot (β : ℝ) (H : ℕ) (a : ℤ) : Prop :=
  2*H/(log H+β*log (log H)) <
    (((Ico a (a+H)).filter fun x => ∀p∈H.sqrt.primesLE, ¬(p:ℤ)∣x).card : ℝ)

def shape (K N : ℕ) (α : ℝ) (H : ℕ) (B : Finset Pair) (t : Box21.Key) : Prop :=
  let v := gridW (500*N) H
  Dense B H.sqrt (depth v (K+1)) (avoids (v^2).primesLE) α t

def rows (K N : ℕ) (δ c : ℝ) (H : ℕ) (a : ℤ) (B : Finset Pair) : Prop :=
  ∀v∈B, RowRead13.Row K δ c a H (meshBase (500*N) H) N v

/-- Exact, separately checkable left income. All prices, the population and
its density are fixed before the mesh, beyond which every signed origin can
be queried on its actual interval. -/
def Left : Prop := ∃ β>(0:ℝ), 4<β*(log 2+1/2) ∧ ∃K:ℕ, 499≤K ∧ ∃c>(0:ℝ), c<1 ∧
  ∃δ>(0:ℝ), ∃α>(0:ℝ), α≤1 ∧ ∀N:ℕ, 100≤N → ∀ᶠ H:ℕ in atTop, ∀a:ℤ, hot β H a →
    ∃B t, shape K N α H B t ∧ rows K N δ c H a B

end Erdos970.Face13
