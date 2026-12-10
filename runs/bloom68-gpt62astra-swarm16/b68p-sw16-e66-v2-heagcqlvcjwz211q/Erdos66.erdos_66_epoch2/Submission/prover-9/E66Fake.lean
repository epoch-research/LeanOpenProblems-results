import Submission.E66World

/-!
# Exact deterministic fake mass

A raw representation has a unique **ordered pair** of observed palettes, even when its two
vertices coincide. Thus independent-copy (fake) sums over palette pairs can be evaluated on
untrimmed representations. No assumption about the distribution of the palettes is needed.
-/

noncomputable section
namespace Erdos66.World
open Window Finset

variable (G : World)

/-- The two exterior coordinates and the untrimmed digit tests describe the full fiber. -/
theorem mem_fullFiber_iff_coords {v : Raw} (hv : v.low < G.L v.era) (x : ℕ) :
    x ∈ G.fullFiber v ↔ x % G.L v.era = v.low ∧ G.passes v x ∧ x / G.U v.era = v.top := by
  simpa only [fullFiber, rawSet, fullTab, passes, activeSlots, mem_Ico, and_imp] using
    ((G.fullTab v).fiber_iff _ _ v.low v.top x hv)

/-- Trimming keeps precisely the points of the full fiber having the given palette. -/
theorem mem_fiber_iff_fullFiber {v : Raw} (hv : v.low < G.L v.era) (k : G.Palette v) (x : ℕ) :
    x ∈ G.fiber v k ↔ x ∈ G.fullFiber v ∧ G.observed v x = k := by
  change x ∈ (G.tab v k).fiber _ _ _ _ ↔ _
  rw [(G.tab v k).fiber_iff _ _ _ _ x hv, G.tests_iff, G.mem_fullFiber_iff_coords hv,
    show (G.observed v x = k) ↔ k = G.observed v x from eq_comm]
  tauto

/-- Ordered representations of `n` by a specified pair of untrimmed frames. -/
def fullReps (n : ℕ) (v w : Raw) : Finset (ℕ × ℕ) :=
  (G.fullFiber v ×ˢ G.fullFiber w).filter fun p ↦ p.1 + p.2 = n

/-- A frame weight is a single fiber of the observed-palette-pair map on `fullReps`. -/
theorem frameWeight_eq_card_observed (n : ℕ) {v w : Raw}
    (hv : v.low < G.L v.era) (hw : w.low < G.L w.era) (k : G.Palette v) (l : G.Palette w) :
    G.frameWeight n v w k l = ((G.fullReps n v w).filter fun p ↦
      (G.observed v p.1, G.observed w p.2) = (k, l)).card := by
  classical
  rw [frameWeight, Carry.kernel_eq_card]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [fullReps, mem_filter, mem_product, Fin.val_zero, mul_zero, add_zero, Prod.mk.injEq,
    G.mem_fiber_iff_fullFiber hv, G.mem_fiber_iff_fullFiber hw]
  tauto

/-- Sum any palette-pair weight, with its representation multiplicity, by evaluating it once
on the observed palettes of each untrimmed representation. -/
theorem sum_frameWeight_smul {A : Type*} [AddCommMonoid A] (n : ℕ) {v w : Raw}
    (hv : v.low < G.L v.era) (hw : w.low < G.L w.era) (F : G.Palette v → G.Palette w → A) :
    (∑ k, ∑ l, G.frameWeight n v w k l • F k l) =
      ∑ p ∈ G.fullReps n v w, F (G.observed v p.1) (G.observed w p.2) := by
  classical
  simpa only [Fintype.sum_prod_type, Finset.sum_const, ← G.frameWeight_eq_card_observed n hv hw]
    using Finset.sum_fiberwise' (G.fullReps n v w) (fun p ↦ (G.observed v p.1, G.observed w p.2))
      (fun c ↦ F c.1 c.2)

/-- Filtered fake count for one ordered frame pair. Only the low-coordinate bounds are needed;
`R` can, in particular, test `1 < frameWeight` for this very pair. -/
theorem sum_frameWeight_filter_eq_card (n : ℕ) {v w : Raw}
    (hv : v.low < G.L v.era) (hw : w.low < G.L w.era) (R : G.Palette v → G.Palette w → Bool) :
    (∑ k, ∑ l, if R k l then G.frameWeight n v w k l else 0) =
      ((G.fullFiber v ×ˢ G.fullFiber w).filter fun p ↦ p.1 + p.2 = n ∧
        R (G.observed v p.1) (G.observed w p.2)).card := by
  classical
  rw [← Finset.filter_filter, Finset.card_filter]
  simpa only [Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero, fullReps] using
    G.sum_frameWeight_smul n hv hw (fun k l ↦ if R k l then (1 : ℕ) else 0)

/-- On a valid vertex, full-fiber membership recovers the actual context and excludes zero. -/
theorem mem_fullFiber_iff_ctx {v : Raw} (hv : G.layout.valid v) (x : ℕ) :
    x ∈ G.fullFiber v ↔ 0 < x ∧ G.ctx x = v ∧ G.passes v x := by
  constructor
  · intro hx
    obtain ⟨hp, he⟩ := G.layout.fiber_identifies_ctx G.fullTab hv hx
    exact ⟨hp, he, ((G.mem_fullFiber_iff_coords hv.1 x).mp hx).2.1⟩
  · rintro ⟨_, rfl, h⟩
    exact (G.mem_fullFiber_iff_coords hv.1 x).mpr ⟨rfl, h, rfl⟩

open scoped Classical in
/-- Reindex an arbitrary weighted sum of frame weights on a finite set of valid vertices.
Each eligible `x` contributes exactly once, at `y = n - x`, the actual contexts, and their
observed palettes. The weight need not be symmetric, positive, or factorizable. -/
theorem sum_frameWeight_smul_eq_sum_range {A : Type*} [AddCommMonoid A] (n : ℕ) (V : Finset Raw)
    (hV : ∀ v ∈ V, G.layout.valid v) (F : (v w : Raw) → G.Palette v → G.Palette w → A) :
    (∑ v ∈ V, ∑ w ∈ V, ∑ k, ∑ l, G.frameWeight n v w k l • F v w k l) =
      ∑ x ∈ range (n + 1),
        let y := n - x
        let v := G.ctx x
        let w := G.ctx y
        if 0 < x ∧ 0 < y ∧ v ∈ V ∧ w ∈ V ∧ G.passes v x ∧ G.passes w y then
          F v w (G.observed v x) (G.observed w y) else 0 := by
  classical
  let s := (HasAntidiagonal.antidiagonal n).filter fun p ↦
    0 < p.1 ∧ 0 < p.2 ∧ G.passes (G.ctx p.1) p.1 ∧ G.passes (G.ctx p.2) p.2
  let g (p : ℕ × ℕ) := (G.ctx p.1, G.ctx p.2)
  let f (p : ℕ × ℕ) := F (G.ctx p.1) (G.ctx p.2)
    (G.observed (G.ctx p.1) p.1) (G.observed (G.ctx p.2) p.2)
  have hs {v w : Raw} (hv : v ∈ V) (hw : w ∈ V) :
      G.fullReps n v w = s.filter (fun p ↦ g p = (v, w)) := by
    ext ⟨x, y⟩
    simp only [fullReps, s, g, mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal,
      Prod.mk.injEq, G.mem_fullFiber_iff_ctx (hV v hv), G.mem_fullFiber_iff_ctx (hV w hw)]
    constructor
    · rintro ⟨⟨⟨hx, rfl, hpx⟩, ⟨hy, rfl, hpy⟩⟩, hxy⟩
      exact ⟨⟨hxy, hx, hy, hpx, hpy⟩, rfl, rfl⟩
    · rintro ⟨⟨hxy, hx, hy, hpx, hpy⟩, rfl, rfl⟩
      exact ⟨⟨⟨hx, rfl, hpx⟩, ⟨hy, rfl, hpy⟩⟩, hxy⟩
  calc
    _ = ∑ v ∈ V, ∑ w ∈ V, ∑ p ∈ s with g p = (v, w), f p := by
      refine sum_congr rfl fun v hv ↦ sum_congr rfl fun w hw ↦ ?_
      rw [G.sum_frameWeight_smul n (hV v hv).1 (hV w hw).1, hs hv hw]
      refine sum_congr rfl fun p hp ↦ ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (mem_filter.mp hp).2
      rfl
    _ = ∑ p ∈ s with g p ∈ V ×ˢ V, f p := by
      simpa only [Finset.sum_product] using Finset.sum_fiberwise_eq_sum_filter s (V ×ˢ V) g f
    _ = _ := by
      dsimp only [s]
      rw [Finset.filter_filter, Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [g, f, mem_product, and_assoc, and_left_comm, and_comm]

open scoped Classical in
/-- Exact deterministic fake density, with a real mass per palette at each vertex and any
Boolean filter (including a heavy-edge test). Both copies are independent indices in the sum:
no distinctness assumption is made on vertices, colors, or summands. -/
theorem fake_mass_eq_sum_range (n : ℕ) (V : Finset Raw) (hV : ∀ v ∈ V, G.layout.valid v)
    (m : Raw → ℝ) (R : ℕ → (v w : Raw) → G.Palette v → G.Palette w → Bool) :
    (∑ v ∈ V, ∑ w ∈ V, m v * m w * ∑ k, ∑ l,
      if R n v w k l then (G.frameWeight n v w k l : ℝ) else 0) =
      ∑ x ∈ range (n + 1),
        let y := n - x
        let v := G.ctx x
        let w := G.ctx y
        if 0 < x ∧ 0 < y ∧ v ∈ V ∧ w ∈ V ∧ G.passes v x ∧ G.passes w y ∧
          R n v w (G.observed v x) (G.observed w y) then m v * m w else 0 := by
  classical
  simpa only [nsmul_eq_mul, Finset.mul_sum, mul_ite, ite_mul, zero_mul, mul_zero, mul_comm,
    ← ite_and, and_assoc]
    using G.sum_frameWeight_smul_eq_sum_range n V hV
      (fun v w k l ↦ if R n v w k l then m v * m w else 0)

end Erdos66.World
