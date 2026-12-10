import FormalConjecturesUtil

namespace Erdos66
namespace RawMask
open Finset

/-- One prime-field Cauchy fiber, listing the first abscissas (second is `X-x`). -/
noncomputable def roots {K p : ℕ} [Fact p.Prime] (a : ℕ) (i j : Fin K) (X Y : ZMod p) : Finset (ZMod p) :=
  univ.filter fun x => x ^ 2 / (↑(a + i.val) : ZMod p) + (X - x) ^ 2 / (↑(a + j.val) : ZMod p) = Y

/-- Labels with a specified non-modular sum. -/
def pairs (K H : ℕ) : Finset (Fin K × Fin K) :=
  univ.filter fun t => t.1.val + t.2.val = H

/-- The nonsingular, almost-flat local mask and its vertex coloring. -/
structure Seed (p K L EB : ℕ) [Fact p.Prime] (ED : ℝ) where
  off : ℕ
  off_pos : 0 < off
  large : 2 * (off + K) < p
  col : Fin K → ZMod p → Fin L
  few (i j : Fin K) (X Y : ZMod p) : (roots off i j X Y).card ≤ 2
  flat (H : ℕ) (X Y : ZMod p) :
    |(∑ t ∈ pairs K H, (((roots off t.1 t.2 X Y).card : ℝ) - 1))| ≤ ED
  split (H : ℕ) (X Y : ZMod p) :
    ((pairs K H).filter fun t => ¬ Set.InjOn (col t.1) ↑(roots off t.1 t.2 X Y)).card ≤ EB

end RawMask
end Erdos66
