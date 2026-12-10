import FormalConjecturesUtil

/-! # Two-colourings and connectedness under replacing edges by paths. -/

open SimpleGraph

namespace E571

/-- In a connected graph any two boolean two-colourings differ by a single global flip. -/
theorem boolColor_align {V : Type*} {G : SimpleGraph V} {c d : V → Bool}
    (hG : G.Connected)
    (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v)
    (hd : ∀ ⦃u v⦄, G.Adj u v → d u ≠ d v) :
    (∀ v, d v = c v) ∨ (∀ v, d v = !(c v)) := by
  have flip {a b : Bool} (hab : a ≠ b) : b = !a := by
    cases a <;> cases b <;> simp_all
  have he {u v} (h : G.Adj u v) : (d u = c u) ↔ (d v = c v) := by
    rw [flip (hc h), flip (hd h)]
    exact Bool.not_injective.eq_iff.symm
  obtain ⟨w⟩ := hG.nonempty
  have hreach (v : V) : (d w = c w) ↔ (d v = c v) := by
    obtain ⟨p⟩ := hG w v
    induction p with
    | nil => rfl
    | cons h _ ih => exact (he h).trans ih
  by_cases hw : d w = c w
  · exact Or.inl (fun v => (hreach v).mp hw)
  · exact Or.inr (fun v => flip (Ne.symm (mt (hreach v).mpr hw)))

/-- A boolean colouring is an ordinary Mathlib bipartition. -/
theorem bipartite_of_boolColor {V : Type*} {G : SimpleGraph V} (c : V → Bool)
    (hc : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) : G.IsBipartite := by
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Bool = 2)
  exact ⟨Coloring.mk (fun u => e (c u)) fun h => e.injective.ne (hc h)⟩

/-- Reachability is functorial for vertex maps sending edges to walks. -/
theorem reachable_map_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ ⦃u v⦄, G.Adj u v → H.Reachable (f u) (f v))
    {u v} (h : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih => exact (hf h).trans ih

/-- Preserve connectedness when replacing edges by paths and adding vertices attached
by paths to old vertices. -/
theorem connected_of_expand {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ ⦃u v⦄, G.Adj u v → H.Reachable (f u) (f v))
    (hattach : ∀ w, ∃ v, H.Reachable (f v) w) (hG : G.Connected) : H.Connected := by
  obtain ⟨u⟩ := hG.nonempty
  refine (H.connected_iff_exists_forall_reachable).mpr ⟨f u, ?_⟩
  intro w
  obtain ⟨v, hv⟩ := hattach w
  exact (reachable_map_reachable f hf (hG u v)).trans hv

/-- Along a listed path every vertex is reachable from the first vertex. -/
theorem reachable_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} (p : Fin (k+1) → V)
    (hp : ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ))
    (i : Fin (k+1)) : G.Reachable (p 0) (p i) := by
  induction i using Fin.induction with
  | zero => exact .rfl
  | succ i h => exact h.trans (hp i).reachable

/-- The original vertex colours after replacing each edge by a path of length `k`. -/
def stretchedColor (k : ℕ) (b : Bool) : Bool := if k % 2 = 0 then false else b

/-- The Boolean colour after `i` edges from colour `b`. -/
def stepColor (b : Bool) (i : ℕ) : Bool := if i % 2 = 0 then b else !b

@[simp] theorem stepColor_zero (b : Bool) : stepColor b 0 = b := by simp [stepColor]

theorem stepColor_succ (b : Bool) (i : ℕ) : stepColor b (i+1) = !(stepColor b i) := by
  by_cases h : i % 2 = 0
  · simp [stepColor, h, show (i+1)%2 ≠ 0 by omega]
  · simp [stepColor, h, show (i+1)%2 = 0 by omega]

theorem stepColor_stretched (k : ℕ) (a b : Bool) (hab : a ≠ b) :
    stepColor (stretchedColor k a) k = stretchedColor k b := by
  by_cases h : k % 2 = 0
  · simp [stretchedColor, stepColor, h]
  · simp [stretchedColor, stepColor, h]; cases a <;> cases b <;> simp_all

end E571

namespace E571

theorem preconnected_of_expand {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ ⦃u v⦄, G.Adj u v → H.Reachable (f u) (f v))
    (hattach : ∀ w, ∃ v, H.Reachable (f v) w) (hG : G.Preconnected) : H.Preconnected := by
  intro s t
  obtain ⟨u, hu⟩ := hattach s
  obtain ⟨v, hv⟩ := hattach t
  exact hu.symm.trans ((reachable_map_reachable f hf (hG u v)).trans hv)

/-- Generic connectedness criterion for subdividing a graph and adding a finite or infinite
family of satellites, each with some edge to an old vertex. `src` and `dst` are the chosen
orderings of the old unordered edges. -/
theorem preconnected_subdivision {V W E B : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} {f : V → W} {a : B → W} {src dst : E → V} {P : E → Fin (k+1) → W}
    (hE : ∀ ⦃v w⦄, G.Adj v w → ∃ e, (src e = v ∧ dst e = w) ∨ (src e = w ∧ dst e = v))
    (hp : ∀ e (i : Fin k), H.Adj (P e i.castSucc) (P e i.succ))
    (hs : ∀ e, P e 0 = f (src e)) (ht : ∀ e, P e (Fin.last k) = f (dst e))
    (ha : ∀ b, ∃ v, H.Reachable (f v) (a b))
    (hcases : ∀ w, (∃ v, w = f v) ∨ (∃ b, w = a b) ∨ ∃ e i, w = P e i)
    (hG : G.Preconnected) : H.Preconnected := by
  apply preconnected_of_expand (G := G) f _ _ hG
  · intro u v huv
    obtain ⟨e, h⟩ := hE huv
    have hh := reachable_seq (P e) (hp e) (Fin.last k)
    rw [hs e, ht e] at hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hh
    · exact hh.symm
  · intro w
    rcases hcases w with ⟨v, rfl⟩ | ⟨b, rfl⟩ | ⟨e, i, rfl⟩
    · exact ⟨v, .rfl⟩
    · exact ha b
    · exact ⟨src e, hs e ▸ reachable_seq (P e) (hp e) i⟩

end E571
