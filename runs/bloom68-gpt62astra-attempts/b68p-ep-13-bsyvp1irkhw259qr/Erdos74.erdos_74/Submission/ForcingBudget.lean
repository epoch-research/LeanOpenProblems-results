import Submission.Transversal
import Submission.Layers

/-! # A divergent local edge-deletion budget forcing four-colorability -/

open Filter SimpleGraph

namespace Erdos74

/-- The first layer containing a vertex determines one bit of its color (the
parity of the layer index); use a bipartition within the layer for the other bit. -/
private theorem colorable_of_layers {V : Type*} (G : SimpleGraph V) (U : ℕ → Set V)
    (hzero : U 0 = ∅) (hstep : ∀ i, U i ⊆ U (i + 1))
    (hnbr : ∀ (i : ℕ) (v w : V), v ∈ U i → G.Adj v w → w ∈ U (i + 1))
    (hlayers : ∀ i, (G.induce (U (i + 1) \ U i)).Colorable 2)
    (hout : (G.induce (⋃ i, U i)ᶜ).Colorable 2) : G.Colorable 4 := by
  classical
  let A := ⋃ i, U i
  let layer (i : ℕ) := U (i + 1) \ U i
  have occurs (v : A) : ∃ i, v.val ∈ U (i + 1) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp v.property
    exact ⟨i, hstep i hi⟩
  let rank (v : A) := Nat.find (occurs v)
  have mem_layer (v : A) : v.val ∈ layer (rank v) := by
    refine ⟨Nat.find_spec (occurs v), ?_⟩
    intro hv
    cases hi : rank v with
    | zero => simp [hi, hzero] at hv
    | succ j =>
      have hj : j < rank v := by omega
      exact Nat.find_min (occurs v) hj (by simpa only [hi] using hv)
  have near {v w : A} (h : G.Adj v.val w.val) : rank w ≤ rank v + 1 :=
    Nat.find_min' (occurs w) (hnbr _ _ _ (mem_layer v).1 h)
  let c (i : ℕ) (v : V) : Fin 2 :=
    if hv : v ∈ layer i then (hlayers i).some ⟨v, hv⟩ else 0
  have proper (i : ℕ) {v w : V} (hv : v ∈ layer i) (hw : w ∈ layer i) (h : G.Adj v w) :
      c i v ≠ c i w := by
    simpa only [c, dif_pos hv, dif_pos hw] using
      (hlayers i).some.valid (show (G.induce (layer i)).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h)
  let inner (v : A) : Fin 2 × Fin 2 :=
    (⟨rank v % 2, Nat.mod_lt _ (by decide)⟩, c (rank v) v.val)
  have inner_ok {v w : A} (h : G.Adj v.val w.val) : inner v ≠ inner w := by
    intro e
    have ep : rank v % 2 = rank w % 2 := congrArg (fun t : Fin 2 × Fin 2 ↦ t.1.val) e
    have h1 := near (v := v) (w := w) h
    have h2 := near (v := w) (w := v) h.symm
    have hr : rank v = rank w := by omega
    have ec : c (rank v) v.val = c (rank w) w.val := congrArg Prod.snd e
    rw [hr] at ec
    exact proper _ (hr ▸ mem_layer v) (mem_layer w) h ec
  have stay {v w : V} (hv : v ∈ A) (h : G.Adj v w) : w ∈ A := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact Set.mem_iUnion.mpr ⟨i + 1, hnbr _ _ _ hi h⟩
  let color (v : V) : Fin 2 × Fin 2 :=
    if hv : v ∈ A then inner ⟨v, hv⟩ else (0, hout.some ⟨v, hv⟩)
  refine ⟨G.recolorOfEquiv finProdFinEquiv (Coloring.mk color ?_)⟩
  intro v w h
  by_cases hv : v ∈ A
  · have hw := stay hv h
    simpa only [color, dif_pos hv, dif_pos hw] using
      inner_ok (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) h
  · have hw : w ∉ A := fun h' ↦ hv (stay h' h.symm)
    intro e
    exact hout.some.valid (show (G.induce Aᶜ).Adj ⟨v, hv⟩ ⟨w, hw⟩ from h)
      (by simpa only [color, dif_neg hv, dif_neg hw] using congrArg Prod.snd e)

/-- Invert a sequence of thresholds. Taking `max k (N k)` guarantees that every
input has a threshold above it, and does not require the thresholds to be monotone. -/
private theorem slow_budget (N : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ k n, n ≤ N k → f n ≤ k := by
  let B (k : ℕ) := max k (N k)
  have h (n : ℕ) : ∃ k, n ≤ B k := ⟨n, le_max_left _ _⟩
  let f (n : ℕ) := Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, fun k n hn ↦ Nat.find_min' (h n) (hn.trans (le_max_right ..))⟩
  intro a
  refine ⟨(Finset.range a).sup B + 1, fun n hn ↦ ?_⟩
  by_contra! hlt
  have h1 : B (f n) ≤ (Finset.range a).sup B := Finset.le_sup (Finset.mem_range.mpr hlt)
  have h2 : n ≤ B (f n) := Nat.find_spec (h n)
  omega

universe u

/-- For a sufficiently slowly growing budget, a graph satisfying the local
bipartization bounds has chromatic number at most four. -/
theorem exists_forcing_budget : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ (V : Type u) (G : SimpleGraph V),
      (∀ S : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f S.card ∧
        ((G.deleteEdges (E : Set (Sym2 V))).induce (S : Set V)).Colorable 2) →
      G.Colorable 4 := by
  obtain ⟨f, hlim, hf⟩ := slow_budget (fun k ↦ witnessBound (lengthScale k) k)
  refine ⟨f, hlim, ?_⟩
  intro V G hloc
  have hit (k : ℕ) := short_transversal G (lengthScale k) k (by
    intro S hS
    obtain ⟨E, hc, hb⟩ := hloc S
    exact ⟨E, hc.trans (hf k S.card hS), hb⟩)
  choose F hcard hloops using hit
  obtain ⟨U, hzero, hstep, hnbr, hlayers, hout⟩ := exist_layers G F hcard hloops
  exact colorable_of_layers G U hzero hstep hnbr hlayers hout

end Erdos74
