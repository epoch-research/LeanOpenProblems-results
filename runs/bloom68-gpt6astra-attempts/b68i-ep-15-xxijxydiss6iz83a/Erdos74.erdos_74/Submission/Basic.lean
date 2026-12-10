import FormalConjecturesUtil

/-!
# Local binary colorings and their exceptional edges

We use ordered pairs for finite sets of exceptional edges. This avoids any choice of
orientations; the connection to the unordered edge sets in the question is made at the end.
-/

namespace Erdos74Proof

universe u
variable {V : Type u}

/-- A binary coloring on `S` after ignoring the ordered edges in `E`. -/
def BipOn (G : SimpleGraph V) (E : Finset (V × V)) (S : Set V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → G.Adj v w →
    (v, w) ∉ E → c v ≠ c w

/-- On `S`, the exceptional edges are exactly the monochromatic edges. -/
def CompatibleOn (G : SimpleGraph V) (E : Finset (V × V)) (S : Set V) : Prop :=
  ∃ c : V → Bool, ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → G.Adj v w →
    (c v = c w ↔ (v, w) ∈ E)

/-- Local bipartiteness after deletion. -/
def LocalBip (G : SimpleGraph V) (E : Finset (V × V)) (L : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ L → BipOn G E (S : Set V)

/-- A locally realizable pattern of exceptional edges. -/
def LocalCompatible (G : SimpleGraph V) (E : Finset (V × V)) (L : ℕ) : Prop :=
  ∀ S : Finset V, S.card ≤ L → CompatibleOn G E (S : Set V)

/-- A vertex potential switching one edge pattern to another on `S`. -/
def SwitchOn (G : SimpleGraph V) (S : Set V) (E F : Finset (V × V))
    (p : V → Bool) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → G.Adj v w →
    (p v = p w ↔ ((v, w) ∈ E ↔ (v, w) ∈ F))

lemma BipOn.mono_set {G : SimpleGraph V} {E : Finset (V × V)} {S T : Set V}
    (h : BipOn G E T) (hST : S ⊆ T) : BipOn G E S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ _ hv hw ha he => hc (hST hv) (hST hw) ha he⟩

lemma BipOn.mono_edges {G : SimpleGraph V} {E F : Finset (V × V)} {S : Set V}
    (h : BipOn G E S) (hEF : E ⊆ F) : BipOn G F S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ _ hv hw ha he => hc hv hw ha (fun hm => he (hEF hm))⟩

lemma CompatibleOn.mono_set {G : SimpleGraph V} {E : Finset (V × V)} {S T : Set V}
    (h : CompatibleOn G E T) (hST : S ⊆ T) : CompatibleOn G E S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ _ hv hw ha => hc (hST hv) (hST hw) ha⟩

lemma LocalCompatible.mono {G : SimpleGraph V} {E : Finset (V × V)} {L K : ℕ}
    (h : LocalCompatible G E L) (hKL : K ≤ L) : LocalCompatible G E K :=
  fun S hS => h S (hS.trans hKL)

lemma LocalBip.mono {G : SimpleGraph V} {E : Finset (V × V)} {L K : ℕ}
    (h : LocalBip G E L) (hKL : K ≤ L) : LocalBip G E K :=
  fun S hS => h S (hS.trans hKL)

end Erdos74Proof
