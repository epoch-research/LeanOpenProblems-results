import Submission.KillTileLocal

/-! # Elimination of all saturated-interval tile signals

`E571.killTile` is the guarded-chain tile step. The prepared smaller powers
are queried only at actual exits of the interval and always in the inherited
orientation. Neither monotonicity of `out` nor the absence of path signals is
required. `KillTile.uniform` gives the explicit, density-independent choice of
amplitude; `KillTile.fixed` gives the smaller single-position threshold.
-/
namespace E571
open Filter Finset Chain

namespace KillTile

/-- A finite index set even for words with nonzero absolute start. -/
def intervals (W : Word) : Finset (ℕ × ℕ) :=
  (range (W.stop+1) ×ˢ range (W.stop+1)).filter fun p => W.Valid p.1 p.2

lemma mem_intervals (W : Word) {p : ℕ × ℕ} : p ∈ intervals W ↔ W.Valid p.1 p.2 := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · intro h; exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by have := h.2.1; have := h.2.2; omega),
      mem_range.mpr (by have := h.2.2; omega)⟩,h⟩

noncomputable def uniformThreshold (W : Word) (t : ℕ) :=
  (intervals W).sup fun p => threshold W p.1 p.2 t

/-- Simultaneous lightness at every interval, including the whole word. -/
theorem uniform {P B K t : ℕ} {W : Word} {b : Bool} {out : Goal}
    (el : W.Eligible P B) (ht : 0 < t)
    (finish : ∀ {n} (H : Host n), W.Occurs H b t → out H)
    (ready : ReadyBelow P B K out W b) (L : ℕ) :
    ∀ᶠ w : World K in World.large P B K, ¬out w.H → ∀ l h, W.Valid l h →
      ¬TileSignal W b l h w.H w.d (uniformThreshold W t) L := by
  classical
  have hall : ∀ᶠ w : World K in World.large P B K, ∀ p ∈ intervals W, ¬out w.H →
      ¬TileSignal W b p.1 p.2 w.H w.d (threshold W p.1 p.2 t) L :=
    (eventually_all_finset (intervals W)).mpr fun p hp =>
      fixed (l := p.1) (h := p.2) el ht finish ready ((mem_intervals W (p := p)).mp hp) L
  filter_upwards [hall] with w hw
  intro no l h ok signal
  have hp : (l,h) ∈ intervals W := (mem_intervals W).mpr ok
  have hm : threshold W l h t ≤ uniformThreshold W t := le_sup (b := (l,h)) (s := intervals W) (f := fun p => threshold W p.1 p.2 t) hp
  exact hw (l,h) hp no (TileSignal.weaken (W := W) (b := b) (l := l) (h := h) (M := uniformThreshold W t) signal hm)

end KillTile

/-- End-to-end tile elimination for a candidate whose occurrence implies `out`. -/
theorem killTile {P B K t : ℕ} {W : Word} {b : Bool} {out : Goal}
    (el : W.Eligible P B) (ht : 0 < t)
    (finish : ∀ {n} (H : Host n), W.Occurs H b t → out H)
    (ready : ReadyBelow P B K out W b) :
    ∀ L : ℕ, ∃ M : ℕ, ∀ᶠ w : World K in World.large P B K, ¬out w.H →
      ∀ l h, W.Valid l h → ¬TileSignal W b l h w.H w.d M L :=
  fun L => ⟨KillTile.uniformThreshold W t,KillTile.uniform el ht finish ready L⟩

end E571
