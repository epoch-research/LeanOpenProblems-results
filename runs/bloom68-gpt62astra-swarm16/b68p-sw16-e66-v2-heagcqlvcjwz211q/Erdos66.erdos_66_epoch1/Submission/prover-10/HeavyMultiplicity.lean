import Submission.StreamMultiplicity
import Submission.StreamEdges

/-! # Multiplicity of actual stream graph edges

`graphKeys` orients an edge by its keys, not by its integer summands. Thus its
multiplicity counts a single ordered key fibre, with no factor of two. Only the
intersection of the two active digit intervals contributes to that fibre. -/

namespace Erdos66.Stream.Multiplicity
open Finset

/-- Carry pinning is needed only on slots shared by the given row. -/
abbrev RowPins (C : Configuration) (i j : ℕ) : Prop :=
  ∀ r ∈ shared C i j, Pinned (C.S r) (C.color r) (C.B r)

/-- Each shared slot admits at most two solutions for a fixed sum and hues. -/
abbrev RowCapTwo (C : Configuration) (i j : ℕ) : Prop :=
  ∀ r ∈ shared C i j, ∀ a ∈ C.S r ×ˢ C.S r,
    (localFiber (C.S r) (C.color r) a).card ≤ 2

variable {C : Configuration} {idx : ℕ → ℕ} {R : ℕ × ℕ → Prop} {i j n : ℕ}

/-- Two distinct accepted representations with the same ordered keys put a
mark on `x` itself, not merely on some point of its fibre. No cap is needed. -/
theorem ambiguous_of_duplicate {x y : ℕ × ℕ} (hB : ∀ r, 0 < C.B r)
    (hPins : RowPins C i j) (hx : x ∈ C.rawPairs i j n) (hy : y ∈ C.rawPairs i j n)
    (hne : x ≠ y) (he : C.pairKey i j x = C.pairKey i j y) :
    ∃ r ∈ shared C i j, Ambiguous (C.S r) (C.color r) (digs C r x) := by
  let F := fiber C i j n (C.pairKey i j x)
  have hxF : x ∈ F := mem_filter.mpr ⟨hx, rfl⟩
  have hyF : y ∈ F := mem_filter.mpr ⟨hy, he.symm⟩
  exact exists_ambiguous hB hPins hxF (one_lt_card.mpr ⟨x, hxF, y, hyF, hne⟩)

/-- The precise `hbad` argument to `Configuration.heavy_mean_bound`. In
particular, rows outside `R`, or rows with no accepted pair, need no pins. -/
theorem hbad_of_pins (hB : ∀ r, 0 < C.B r)
    (hPins : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowPins C i j) :
    ∀ i j, R (i,j) → ∀ x ∈ C.rawPairs i j n, ∀ y ∈ C.rawPairs i j n,
      x ≠ y → C.pairKey i j x = C.pairKey i j y →
        ∃ r ∈ shared C i j, Ambiguous (C.S r) (C.color r) (digs C r x) :=
  fun i j hij x hx _ hy hne he ↦
    ambiguous_of_duplicate hB (hPins i j hij ⟨x, hx⟩) hx hy hne he

open scoped Classical in
/-- The actual heavy-edge mean is charged to the ordered rows carrying a
shared ambiguous digit. This needs neither a local cap nor symmetry of `R`. -/
theorem heavy_mean_le_ambiguous (hj : C.ValidIndex idx) (p : Key → ℝ)
    (hp : ProductBernoulli.Legal p) (hB : ∀ r, 0 < C.B r)
    (hPins : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowPins C i j) :
    (∑ e ∈ C.heavyKeys idx R n, (C.keyMult idx R n e : ℝ) * ProductBernoulli.coeff p e) ≤
      ∑ z ∈ (C.rows idx n R).filter (fun z ↦ ∃ r ∈ shared C (idx z.1) (idx z.2),
        Ambiguous (C.S r) (C.color r) (digs C r z)), p (C.keyAt idx z.1) * p (C.keyAt idx z.2) := by
  refine (C.heavy_mean_bound idx R n hj p hp
    (fun i j x ↦ ∃ r ∈ shared C i j, Ambiguous (C.S r) (C.color r) (digs C r x))
    (hbad_of_pins hB hPins)).trans_eq ?_
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext z
  simp only [mem_filter]

/-- Bound on the actual support of a canonically oriented representation. -/
theorem keyMult_repSupport_le_pow {x : ℕ × ℕ} (hj : C.ValidIndex idx)
    (hx : x ∈ C.directedSmall idx R n) (hB : ∀ r, 0 < C.B r)
    (hPins : RowPins C (idx x.1) (idx x.2)) (hcap : RowCapTwo C (idx x.1) (idx x.2)) :
    C.keyMult idx R n (C.repSupport idx x) ≤
      2 ^ (min (C.hi (idx x.1)) (C.hi (idx x.2)) - max (C.lo (idx x.1)) (C.lo (idx x.2))) := by
  rw [C.mult_eq_fiber idx R n hj hx]
  calc
    _ = (fiber C (idx x.1) (idx x.2) n (C.pairKey (idx x.1) (idx x.2) x)).card :=
      congrArg Finset.card (filter_congr fun _ _ ↦ Iff.rfl)
    _ ≤ _ := by
      simpa only [shared, Ico_inter_Ico, Nat.card_Ico] using
        card_fiber_le_pow (n := n) hB hPins hcap (C.pairKey (idx x.1) (idx x.2) x)

/-- The lower bound of an edge's shared interval: the later of its two starts. -/
def edgeLo (C : Configuration) (e : Finset Key) : ℕ := e.sup fun k ↦ C.lo k.stage

/-- The upper bound of an edge's shared interval: the earlier of its two ends.
The default value on the empty support never arises for a graph edge. -/
def edgeHi (C : Configuration) (e : Finset Key) : ℕ :=
  if h : e.Nonempty then e.inf' h (fun k ↦ C.hi k.stage) else 0

@[simp] theorem edgeLo_pair (u v : Key) : edgeLo C {u,v} = max (C.lo u.stage) (C.lo v.stage) := by
  simp [edgeLo]

@[simp] theorem edgeHi_pair (u v : Key) : edgeHi C {u,v} = min (C.hi u.stage) (C.hi v.stage) := by
  simp [edgeHi]

/-- **Edge multiplicity bound.** The exponent is intrinsic to the actual
unordered edge: it is the length of the overlap of its endpoints' windows.
Disjoint/touching windows give multiplicity at most one. Pins and local caps
are requested only for live retained rows, and no symmetry of `R` is needed. -/
theorem keyMult_le_pow_edgeWidth {e : Finset Key} (hj : C.ValidIndex idx)
    (he : e ∈ C.graphKeys idx R n) (hB : ∀ r, 0 < C.B r)
    (hPins : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowPins C i j)
    (hcap : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowCapTwo C i j) :
    C.keyMult idx R n e ≤ 2 ^ (edgeHi C e - edgeLo C e) := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp he
  have hrow : x ∈ C.rows idx n R := (mem_filter.mp hx).1
  have hR : R (idx x.1, idx x.2) := ((C.mem_rows ..).mp hrow).2.2.2
  have hlive : (C.rawPairs (idx x.1) (idx x.2) n).Nonempty := ⟨x, C.raw_of_rows idx R n hrow⟩
  change C.keyMult idx R n (C.repSupport idx x) ≤
    2 ^ (edgeHi C {C.keyAt idx x.1, C.keyAt idx x.2} - edgeLo C {C.keyAt idx x.1, C.keyAt idx x.2})
  rw [edgeHi_pair, edgeLo_pair]
  exact keyMult_repSupport_le_pow hj hx hB (hPins _ _ hR hlive) (hcap _ _ hR hlive)

/-- In particular one can use the width of **either** endpoint's active window.
For a physical successor stage this is the unshifted schedule's `hi - lo`. -/
theorem keyMult_le_pow_endpoint {e : Finset Key} {k : Key} (hj : C.ValidIndex idx)
    (he : e ∈ C.graphKeys idx R n) (hk : k ∈ e) (hB : ∀ r, 0 < C.B r)
    (hPins : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowPins C i j)
    (hcap : ∀ i j, R (i,j) → (C.rawPairs i j n).Nonempty → RowCapTwo C i j) :
    C.keyMult idx R n e ≤ 2 ^ (C.hi k.stage - C.lo k.stage) := by
  have hu : edgeHi C e ≤ C.hi k.stage := by
    rw [edgeHi, dif_pos (show e.Nonempty from ⟨k, hk⟩)]
    exact inf'_le _ hk
  have hl : C.lo k.stage ≤ edgeLo C e := le_sup (f := fun a : Key ↦ C.lo a.stage) hk
  exact (keyMult_le_pow_edgeWidth hj he hB hPins hcap).trans
    (Nat.pow_le_pow_right (by decide) (tsub_le_tsub hu hl))

end Erdos66.Stream.Multiplicity
