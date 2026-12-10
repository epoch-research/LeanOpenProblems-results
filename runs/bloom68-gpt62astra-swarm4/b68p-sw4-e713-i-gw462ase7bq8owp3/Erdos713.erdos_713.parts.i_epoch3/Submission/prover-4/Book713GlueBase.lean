import Submission.Book713.Basic
import Submission.BaseFinish713

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Converting the book counter's complete block core to the finite base used by
`OneSide.near_core`.  The conversion loses neither vertices nor edges. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical

/-- Unique common neighbours also rule out ordinary, not necessarily induced,
copies of the cycle on four vertices. -/
theorem c4_free_of_codegUnique {V : Type*} {B : SimpleGraph V} (hu : CodegUnique B) :
    (cycleGraph 4).Free B := by
  rintro ⟨c⟩
  have he := hu (c.injective.ne (by decide : (0 : Fin 4) ≠ 2))
    (c.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1))
    (c.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 1))
    (c.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 3))
    (c.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3))
  exact (by decide : (1 : Fin 4) ≠ 3) (c.injective he)

/-- Explicit unscaled base data. The peeled-degree condition is optional to
use. `blow` here is the one in the downstream detector API. -/
def StableBase {q : ℕ} (L : SimpleGraph (Fin (5*q^2))) (K : ℕ) (ε : ℝ) : Prop :=
  ∃ b : ℕ, ∃ B : SimpleGraph (Fin b), Nonempty ((OneSide.blow B 5).Copy L) ∧
    b ≤ q^2 ∧ CodegUnique B ∧ (cycleGraph 4).Free B ∧
    (∀ x, B.degree x ≠ 0 → K ≤ B.degree x) ∧ (1-ε)*(q : ℝ)^3 ≤ 2*(B.edgeFinset.card : ℝ)

/-- `25` converts both the target number of darts and the number supplied by
five-by-five complete rectangles; `5` similarly cancels from the size bound. -/
theorem stableBase_of_hasCore {q K : ℕ} {ε : ℝ} {L : SimpleGraph (Fin (5*q^2))}
    (hc : Book713.HasCore L K ((1-ε)*25*(q : ℝ)^3)) : StableBase L K ε := by
  obtain ⟨b,B,hcopy,hcn,hmin,hsize,he⟩ := hc
  have hu : CodegUnique B := by
    intro x y hxy p r hp hy hr hs
    exact card_le_one_iff.mp (hcn x y hxy) ((Book713.mem_cn B).mpr ⟨hp,hy⟩)
      ((Book713.mem_cn B).mpr ⟨hr,hs⟩)
  rw [Fintype.card_fin] at hsize
  rw [Book713.dartCount_eq, Nat.cast_mul, Nat.cast_ofNat] at he
  exact ⟨b,B,hcopy,by omega,hu,c4_free_of_codegUnique hu,hmin,by linarith only [he]⟩

/-- At a missing order the base copy really does lift and compose in `L`. -/
theorem detector_of_stableBase {j K : ℕ} {L : SimpleGraph (Fin (5*(3*2^j)^2))}
    (hq : 10^160 ≤ 3*2^j) (hc : StableBase L K (1/10^150)) : Nonempty (OneSide.F.Copy L) := by
  obtain ⟨b,B,⟨f⟩,hsize,hu,_,_,he⟩ := hc
  have hn : Fintype.card (Fin b) ≤ (3*2^j)^2 := by simpa only [Fintype.card_fin] using hsize
  obtain ⟨g⟩ := OneSide.near_core j hq B hn hu (by simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using he)
  exact ⟨f.comp g⟩

end Erdos713.Peel
