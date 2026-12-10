import Submission.Graph.RichAssemblyScaffold

/-!
# Rich pairs force the complete two-hub graph

The fixed tail gadget is embedded in a complete `(s+t+1)`-ary tree of height
`i+1`, where `k=q*j+i`.  We retain the whole finite supermodel, and therefore
charge every unused tree vertex to the forbidden-set budget.  An `s`-star is
extracted even when `q` is odd (and is then unused).  This permits a uniform
three-extraction proof, without weakening the forcing conclusion.

**Selection order:** all three tree extractions and all three restrictions of
`X` are finished before `assemble` chooses any branch or connector from `X`.
Every resulting path is checked against the actual `TwoHub` edge presentation.
-/
namespace Erdos571Proof
namespace RichAssembly

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- The finite forbidden-set budget for the three extraction steps. -/
def assemblyForbidden (s t q i : ℕ) : ℕ :=
  1 + treeSize (width s t) (i+1) + treeSize s 1 +
    treeSize (Fintype.card (Connector s t q)) 1

/-- A common path threshold for all extractions and for the final greedy
realization.  Sums replace maxima to make the bookkeeping transparent. -/
noncomputable def assemblyMultiplicity (s t q i j K f : ℕ) : ℕ :=
  1 + treeThreshold j K (assemblyForbidden s t q i) (width s t) (i+1) f +
    treeThreshold j K (assemblyForbidden s t q i) s 1 f +
    treeThreshold j K (assemblyForbidden s t q i) (Fintype.card (Connector s t q)) 1 f +
    Fintype.card (Scaffold s t q i) + Fintype.card (Links s t q) * (j+1)

/-- Nested order thresholds pay for the three successive positive-proportion
restrictions, with the final target being all required `X` labels. -/
noncomputable def assemblyOrder (s t q i f : ℕ) : ℕ :=
  treeOrder (assemblyForbidden s t q i) (width s t) (i+1) f
    (treeOrder (assemblyForbidden s t q i) s 1 f
      (treeOrder (assemblyForbidden s t q i) (Fintype.card (Connector s t q)) 1 f
        (Fintype.card (Chosen s t q))))

/-- The quantified assembly theorem, with explicit constants and integral
rich-density hypotheses.  No minimum-degree hypothesis is used. -/
theorem force_twoHubComplete {s t q i j K f n d : ℕ}
    (hq : 1 ≤ q) (hj : 2 ≤ j) (hi : i < j) (hf : 2 ≤ f) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ w, G.degree w ≤ K*d)
    (v : Fin n) (X Y : Finset (Fin n))
    (hN : X ⊆ G.neighborFinset v)
    (hX : assemblyOrder s t q i f ≤ X.card)
    (hY : d^(j-1) ≤ f^2 * Y.card)
    (hrows : ∀ x ∈ X, Y.card ≤ f^2 *
      (Y.filter (Rich G j (assemblyMultiplicity s t q i j K f) x)).card) :
    (TwoHubComplete s t (q*j+i)).IsContained G := by
  classical
  let z := assemblyForbidden s t q i
  let M := assemblyMultiplicity s t q i j K f
  let B₃ := Fintype.card (Chosen s t q)
  let B₂ := treeOrder z (Fintype.card (Connector s t q)) 1 f B₃
  let B₁ := treeOrder z s 1 f B₂
  have hM₁ : treeThreshold j K z (width s t) (i+1) f ≤ M := by
    dsimp [M, z, assemblyMultiplicity]; omega
  have hM₂ : treeThreshold j K z s 1 f ≤ M := by
    dsimp [M, z, assemblyMultiplicity]; omega
  have hM₃ : treeThreshold j K z (Fintype.card (Connector s t q)) 1 f ≤ M := by
    dsimp [M, z, assemblyMultiplicity]; omega
  have hMlinks : Fintype.card (Scaffold s t q i) +
      Fintype.card (Links s t q) * (j+1) < M := by
    dsimp [M, assemblyMultiplicity]; omega
  have hZ₀ : ({v} : Finset (Fin n)).card ≤ z := by
    rw [card_singleton]
    dsimp [z, assemblyForbidden]
    omega
  -- First extraction: the second hub and the levelled tail supermodel.
  obtain ⟨T, X₁, hTZ, _hTY, hsub₁, hcard₁, hQT⟩ :=
    extract_tree (B := B₁) G X Y {v} (by omega : 1 ≤ i+1) (by omega : i+1 ≤ j)
      hf hd hdeg hM₁ hX hY hZ₀ hrows
  have hX₁ : X₁ ⊆ X := fun _ hx => (mem_sdiff.mp (hsub₁ hx)).1
  have hZ₁ : ({v} ∪ T.support).card ≤ z := by
    have hh := card_union_le ({v} : Finset (Fin n)) T.support
    simp only [card_singleton, TreeEmbedding.card_support] at hh
    change ({v} ∪ T.support).card ≤ 1 + treeSize (width s t) (i+1) +
      treeSize s 1 + treeSize (Fintype.card (Connector s t q)) 1
    omega
  -- Second extraction: an s-star, used for the first hub exactly when q is even.
  obtain ⟨A, X₂, hAZ, _hAY, hsub₂, hcard₂, hQA⟩ :=
    extract_tree (B := B₂) G X₁ Y ({v} ∪ T.support) (by omega : 1 ≤ 1)
      (by omega : 1 ≤ j) hf hd hdeg hM₂ hcard₁ hY hZ₁
      (fun x hx => hrows x (hX₁ hx))
  have hX₂ : X₂ ⊆ X₁ := fun _ hx => (mem_sdiff.mp (hsub₂ hx)).1
  have hZ₂ : (({v} ∪ T.support) ∪ A.support).card ≤ z := by
    have hh₁ := card_union_le ({v} : Finset (Fin n)) T.support
    have hh₂ := card_union_le ({v} ∪ T.support) A.support
    simp only [card_singleton, TreeEmbedding.card_support] at hh₁ hh₂
    change (({v} ∪ T.support) ∪ A.support).card ≤ 1 + treeSize (width s t) (i+1) +
      treeSize s 1 + treeSize (Fintype.card (Connector s t q)) 1
    omega
  -- Final extraction: the Y reservoir. No X labels have yet been selected.
  obtain ⟨R, X₃, hRZ, _hRY, hsub₃, hcard₃, hQR⟩ :=
    extract_tree (B := B₃) G X₂ Y (({v} ∪ T.support) ∪ A.support) (by omega : 1 ≤ 1)
      (by omega : 1 ≤ j) hf hd hdeg hM₃ hcard₂ hY hZ₂
      (fun x hx => hrows x (hX₁ (hX₂ hx)))
  have hX₃ : X₃ ⊆ X₂ := fun _ hx => (mem_sdiff.mp (hsub₃ hx)).1
  -- Only now choose all X branches and connector vertices, then the link interiors.
  exact assemble hq hj v X₃ T A R hTZ hAZ hRZ
    (fun x hx => (mem_sdiff.mp (hsub₃ hx)).2)
    (fun x hx => (G.mem_neighborFinset v x).1 (hN (hX₁ (hX₂ (hX₃ hx)))))
    hcard₃
    (fun x hx => hQT x (hX₂ (hX₃ hx)))
    (fun x hx => hQA x (hX₃ hx)) hQR hMlinks

end RichAssembly

open scoped Classical in
/-- Rich pairs force the *actual* complete two-hub construction for every
admissible subdivision length and degree-ratio parameter. -/
theorem twoHubComplete_richForcing (s t k K : ℕ)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hk : 2 ≤ k) (hK : 1 ≤ K) :
    RichForcing (TwoHubComplete s t k) k K := by
  intro j hj hjk f hf
  let q := k/j
  let i := k%j
  have hq : 1 ≤ q := Nat.div_pos hjk (by omega)
  have hi : i < j := Nat.mod_lt k (by omega)
  have heq : q*j+i = k := by
    simpa only [q, i, Nat.mul_comm] using Nat.div_add_mod k j
  refine ⟨RichAssembly.assemblyMultiplicity s t q i j K f,
    RichAssembly.assemblyOrder s t q i f, ?_, ?_⟩
  · unfold RichAssembly.assemblyMultiplicity
    omega
  · intro n d hd G hdec hdeg v X Y hN hX hY hrows
    letI := hdec
    have hh := RichAssembly.force_twoHubComplete hq hj hi hf hd G hdeg v X Y hN hX hY hrows
    change (TwoHubComplete s t (q*j+i)).IsContained G at hh
    rw [heq] at hh
    exact hh

end Erdos571Proof
