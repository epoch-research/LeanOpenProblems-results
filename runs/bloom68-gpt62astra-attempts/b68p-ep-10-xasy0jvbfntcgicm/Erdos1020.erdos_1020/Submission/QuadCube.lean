import Submission.CubeDefs
import Submission.QuadCubeShift
import Submission.QuadCubePacking

/-! The four-block row is the pure cube bound applied in the ordered coordinates
of a packet. The diagonal and minima tests follow from actual disjoint packings.

In `Erdos1020.Blocks`, take `d := Cube.Frame.ofPackets hl hp`. Then `d.valid hm hl hp`
certifies `d.gapCells C` and `d.linkTails L`; `d.gap_count C` and `d.link_count hl`
identify their cardinalities with the gap and link counts used by `row_four`. -/
namespace Erdos1020.Blocks
open Finset Shift

namespace Cube.Frame
variable {m : ℕ} {L C B : Family m} {W : Finset (Fin m)} (d : Frame B)

private lemma disjoint_sel {k n : ℕ} {f : Fin k ↪ Fin 4} {g : Fin n ↪ Fin 4}
    {a : Fin k → Fin 4} {b : Fin n → Fin 4} (h : ∀ t u, f t = g u → a t ≠ b u) :
    Disjoint (d.sel f a) (d.sel g b) := by
  apply disjoint_left.mpr
  intro p ha hb; obtain ⟨t,rfl⟩ := (d.mem_sel _).mp ha; obtain ⟨u,hu⟩ := (d.mem_sel _).mp hb
  obtain ⟨h₁,h₂⟩ := d.pt_eq.mp hu.symm; exact h _ _ h₁ h₂

private lemma disjoint_rows {k : ℕ} (f : Fin k ↪ Fin 4) {a b : Fin k → Fin 4}
    (h : ∀ t, a t ≠ b t) : Disjoint (d.sel f a) (d.sel f b) := by
  apply d.disjoint_sel; intro t u he; obtain rfl := f.injective he; exact h _

private lemma disjoint_defect (hp : Packets 4 4 L C B W) {k : ℕ} (f : Fin k ↪ Fin 4)
    (a : Fin k → Fin 4) : Disjoint W (d.sel f a) := by
  apply disjoint_left.mpr
  intro p hw h; obtain ⟨t,rfl⟩ := (d.mem_sel _).mp h; exact d.pt_not_defect hp _ _ hw

private lemma disjoint_omitted (i : Fin 4) (a : Tail) : Disjoint (d.block i) (d.tri i a) := by
  by_contra h; exact (d.hits_tri.mp (d.mem_hits.mpr h)) rfl

/-- Three disjoint tails of one type must cover the minimum in each of their
columns. If one minimum is free, adjoin it to `W` and use the omitted block whole. -/
private lemma minima_test (hm : 19 ≤ m) (hl : Layers 4 4 L C) (hp : Packets 4 4 L C B W)
    (i : Fin 4) (v : Fin 3 → Tail) (hv : ∀ t, v t ∈ d.linkTails L i)
    (hd : ∀ j, Function.Injective (fun t => v t j)) (j : Fin 3) : ∃ t, v t j = 0 := by
  by_contra hn
  apply block_three_links hm hl (d.old_min hl hp (i.succAbove j)) (hp.old (d.block_mem i))
    (v := fun t => d.tri i (v t))
  · exact disjoint_insert_left.mpr ⟨fun h => i.succAbove_ne j (d.pt_mem_block.mp h),hp.avoid _ (d.block_mem i)⟩
  · exact fun t => d.mem_linkTails.mp (hv t)
  · exact fun t u h => d.disjoint_rows _ (fun s => (hd s).ne h)
  · intro t; refine disjoint_insert_left.mpr ⟨?_,d.disjoint_defect hp _ _⟩
    intro he; exact hn ⟨t, ((d.pt_mem_sel_col i.succAboveEmb (t := j)).mp he).symm⟩
  · exact fun t => d.disjoint_omitted i (v t)

/-- Every cell over a link tail is one of its core completions. -/
private lemma fiber_test (hl : Layers 4 4 L C) (i : Fin 4) (a : Tail) (ha : a ∈ d.linkTails L i)
    (z : Fin 4) : i.insertNth z a ∉ d.gapCells C := by
  intro hg; apply d.mem_gapCells.mp hg
  apply hl.extend _ (d.mem_linkTails.mp ha) _ _ (d.sel_card _ _)
  intro p hm; obtain ⟨t,rfl⟩ := (d.mem_sel _).mp hm
  apply (d.mem_sel _).mpr; exact ⟨i.succAbove t,by simp⟩

/-- Off the cell obtained by inserting the omitted minimum, a complementary
diagonal would give three more disjoint old quads if it contained no gap. -/
private lemma diag_test (hl : Layers 4 4 L C) (hp : Packets 4 4 L C B W)
    (i : Fin 4) (a : Tail) (ha : a ∈ d.linkTails L i) (v : Fin 3 → Cell)
    (hd : ∀ j, Function.Injective (fun t => v t j))
    (hne : ∀ t j, v t j ≠ (i.insertNth (0 : Fin 4) a : Cell) j) : ∃ t, v t ∈ d.gapCells C := by
  by_contra hn
  apply block_diagonal hl (d.mem_linkTails.mp ha) (d.old_min hl hp i) (fun t => d.quad (v t))
  · intro t; by_contra hm; exact hn ⟨t,d.mem_gapCells.mpr hm⟩
  · exact fun t u h => d.disjoint_rows _ (fun s => (hd s).ne h)
  · exact (disjoint_insert_left.mpr ⟨disjoint_left.mp (d.disjoint_omitted i a) (d.pt_mem i 0),
      d.disjoint_defect hp _ _⟩).symm
  · intro t; apply d.disjoint_sel
    intro u j eq; change i.succAbove u = j at eq; subst j
    exact Ne.symm (by simpa using hne t (i.succAbove u))
  · intro t; refine disjoint_insert_left.mpr ⟨?_,d.disjoint_defect hp _ _⟩
    intro he
    have eq := (d.pt_mem_sel_col (.refl _) (t := i)).mp he
    exact hne t i (by simpa using eq.symm)

/-- The actual gap cells and link tails of the packet pass all the pure cube tests. -/
theorem valid (hm : 19 ≤ m) (hl : Layers 4 4 L C) (hp : Packets 4 4 L C B W) :
    Valid (d.gapCells C) (d.linkTails L) := by
  refine ⟨?_,?_,d.minima_test hm hl hp,d.fiber_test hl,d.diag_test hl hp⟩
  · intro x hx y hxy; apply d.mem_gapCells.mpr
    exact fun hy => d.mem_gapCells.mp hx (d.sel_lower hl.shiftC _ hxy hy)
  · intro i a ha b hba; apply d.mem_linkTails.mpr
    exact d.sel_lower hl.shiftL _ hba (d.mem_linkTails.mp ha)

end Cube.Frame

/-- Charge the width-three links to the width-four gaps by the pure cube bound. -/
theorem row_four (hc : Cube.Bound) : Row 4 4 0 81 148 := by
  intro L C B W hl hp
  let d := Cube.Frame.ofPackets hl hp
  have h := hc _ _ (d.valid (by decide) hl hp)
  rw [d.link_count hl,d.gap_count C] at h
  simpa only [Nat.zero_mul,Nat.zero_add] using h

end Erdos1020.Blocks
