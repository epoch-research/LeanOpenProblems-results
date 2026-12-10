import Submission.Finite
import Submission.Cap

/-!
# Numerical edge-bipartization bounds for height caps

A boundary-constant cut extends over the apex without adding bad edges.
For small induced subgraphs, the clean-band gluing lemma instead extends an
optimal cut on the old vertices. Counting unordered bad edges gives the
corresponding inequalities for `tau` and `profile`.

The edge-counting argument takes place in `Sym2 (Option V)`, so it does not
require a chosen old vertex and also applies when `V` is empty.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- Extend an old binary cut by giving the apex the opposite boundary bit. -/
def capBoundaryCut (C : Set V) (b : V → Fin 2) (bit : Fin 2) : Option C → Fin 2
  | none => bit + 1
  | some v => b v.val

/-- Extending a boundary-constant cut creates no new bad edges at the apex. -/
theorem badEdges_cap_card_le [Finite V] (G : SimpleGraph V) (C B : Set V)
    (b : V → Fin 2) (bit : Fin 2) (hboundary : ∀ v ∈ B, b v = bit) :
    (badEdges (cap G C B) (capBoundaryCut C b bit)).card ≤
      (badEdges (G.induce C) (b ∘ Subtype.val)).card := by
  classical
  have hflip : bit + 1 ≠ bit := by fin_cases bit <;> decide
  calc
    (badEdges (cap G C B) (capBoundaryCut C b bit)).card ≤
        ((badEdges (G.induce C) (b ∘ Subtype.val)).image (Sym2.map some)).card := by
      apply Finset.card_le_card
      intro e he
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨hxy, hc⟩ := (mem_badEdges _ _ x y).mp he
        cases x with
        | none =>
          cases y with
          | none => exact False.elim hxy
          | some v =>
            have hv : b v.val = bit := hboundary v.val hxy
            exact False.elim (hflip (hc.trans hv))
        | some u =>
          cases y with
          | none =>
            have hu : b u.val = bit := hboundary u.val hxy
            exact False.elim (hflip (hc.symm.trans hu))
          | some v =>
            exact Finset.mem_image.mpr ⟨s(u, v),
              (mem_badEdges (G.induce C) (b ∘ Subtype.val) u v).mpr ⟨hxy, hc⟩, rfl⟩
    _ ≤ _ := Finset.card_image_le

/-- Any boundary-constant cut on the old core bounds the cap's bipartization
number. The cut need not be optimal on the original graph or on the core. -/
theorem tau_cap_le_of_cut [Finite V] (G : SimpleGraph V) (C B : Set V)
    (b : V → Fin 2) (bit : Fin 2) (hboundary : ∀ v ∈ B, b v = bit) :
    tau (cap G C B) ≤ (badEdges (G.induce C) (b ∘ Subtype.val)).card :=
  (tau_le_of_cut (cap G C B) (capBoundaryCut C b bit)).trans
    (badEdges_cap_card_le G C B b bit hboundary)

/-- The old vertices represented in a finite set of cap vertices. -/
noncomputable def capOldVertices {C : Set V} (S : Finset (Option C)) : Finset V := by
  classical
  exact S.eraseNone.image Subtype.val

@[simp] theorem mem_capOldVertices {C : Set V} (S : Finset (Option C)) (v : V) :
    v ∈ capOldVertices S ↔ ∃ u : C, some u ∈ S ∧ u.val = v := by
  classical
  simp only [capOldVertices, Finset.mem_image, Finset.mem_eraseNone]

theorem capOldVertices_card_le {C : Set V} (S : Finset (Option C)) :
    (capOldVertices S).card ≤ S.card := by
  classical
  exact Finset.card_image_le.trans (Finset.card_eraseNone_le S)

/-- Turn a pointwise bad-edge lifting statement into a numerical comparison.
Both edge sets embed into unordered pairs of `Option V`; no image for the
apex in `V` is needed. -/
theorem badEdges_cap_induce_card_le [Finite V] (G : SimpleGraph V) (C B : Set V)
    (S : Finset (Option C)) (c : V → Fin 2) (d : Option C → Fin 2)
    (hbad : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (cap G C B).Adj x y → d x = d y →
      ∃ u v : C, x = some u ∧ y = some v ∧ c u.val = c v.val) :
    (badEdges ((cap G C B).induce (↑S : Set (Option C))) (d ∘ Subtype.val)).card ≤
      (badEdges (G.induce (↑(capOldVertices S) : Set V)) (c ∘ Subtype.val)).card := by
  classical
  let T := capOldVertices S
  let f : (↑S : Set (Option C)) → Option V := fun x => x.val.map Subtype.val
  let g : (↑T : Set V) → Option V := fun v => some v.val
  have hf : Function.Injective f :=
    (Option.map_injective Subtype.val_injective).comp Subtype.val_injective
  have hmem (v : C) (hv : some v ∈ S) : v.val ∈ T :=
    (mem_capOldVertices S v.val).mpr ⟨v, hv, rfl⟩
  calc
    (badEdges ((cap G C B).induce (↑S : Set (Option C))) (d ∘ Subtype.val)).card ≤
        ((badEdges (G.induce (↑T : Set V)) (c ∘ Subtype.val)).image (Sym2.map g)).card := by
      apply Finset.card_le_card_of_injOn (Sym2.map f)
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          obtain ⟨hxy, hc⟩ := (mem_badEdges _ _ x y).mp he
          obtain ⟨u, v, hu, hv, hcuv⟩ := hbad x.property y.property hxy hc
          have huS : some u ∈ S := hu ▸ x.property
          have hvS : some v ∈ S := hv ▸ y.property
          let u' : (↑T : Set V) := ⟨u.val, hmem u huS⟩
          let v' : (↑T : Set V) := ⟨v.val, hmem v hvS⟩
          have huv : (G.induce (↑T : Set V)).Adj u' v' := by
            change (cap G C B).Adj x.val y.val at hxy
            change G.Adj u.val v.val
            simpa only [hu, hv, cap_adj_some_some] using hxy
          refine Finset.mem_image.mpr ⟨s(u', v'),
            (mem_badEdges _ _ u' v').mpr ⟨huv, hcuv⟩, ?_⟩
          simp [f, g, u', v', hu, hv]
      · exact (Sym2.map.injective hf).injOn
    _ ≤ _ := Finset.card_image_le

/-- A cap subset of size at most `N` has no larger bipartization number than
its old induced subgraph, provided the inner band of width `N` is clean. -/
theorem tau_cap_induce_le [Finite V] (G : SimpleGraph V) (h : V → ℕ) (a N : ℕ)
    (b : V → Fin 2) (bit : Fin 2) (S : Finset (Option {v : V | h v ≤ a}))
    (hNa : N ≤ a) (hS : S.card ≤ N)
    (hclean : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a → a - N ≤ h v →
      (h u + 1 = h v ∨ h v + 1 = h u) ∧ b u ≠ b v)
    (hboundary : ∀ v : V, h v = a → b v = bit) :
    tau ((cap G {v | h v ≤ a} {v | h v = a}).induce (↑S : Set _)) ≤
      tau (G.induce (↑(capOldVertices S) : Set V)) := by
  classical
  let T := capOldVertices S
  obtain ⟨c, hc⟩ := exists_cut (G.induce (↑T : Set V))
  let c' : V → Fin 2 := fun v => if hv : v ∈ T then c ⟨v, hv⟩ else 0
  have hext : c' ∘ (Subtype.val : (↑T : Set V) → V) = c := by
    funext v
    simp [c']
  obtain ⟨d, hd⟩ := exists_cap_small_cut G h a N b c' bit S hNa hS hclean hboundary
  calc
    tau ((cap G {v | h v ≤ a} {v | h v = a}).induce (↑S : Set _)) ≤
        (badEdges ((cap G {v | h v ≤ a} {v | h v = a}).induce (↑S : Set _))
          (d ∘ Subtype.val)).card := tau_le_of_cut _ _
    _ ≤ (badEdges (G.induce (↑T : Set V)) (c' ∘ Subtype.val)).card :=
      badEdges_cap_induce_card_le G _ _ S c' d hd
    _ = tau (G.induce (↑(capOldVertices S) : Set V)) := by rw [hext, hc]

/-- The induced-subgraph profile of a height cap is bounded by the original
profile at every size up to the width of its clean inner band. -/
theorem profile_cap_le [Finite V] (G : SimpleGraph V) (h : V → ℕ) (a N : ℕ)
    (b : V → Fin 2) (bit : Fin 2) (hNa : N ≤ a)
    (hclean : ∀ ⦃u v : V⦄, G.Adj u v → h u ≤ a → h v ≤ a → a - N ≤ h v →
      (h u + 1 = h v ∨ h v + 1 = h u) ∧ b u ≠ b v)
    (hboundary : ∀ v : V, h v = a → b v = bit) (n : ℕ) (hn : n ≤ N) :
    profile (cap G {v | h v ≤ a} {v | h v = a}) n ≤ profile G n := by
  classical
  apply (profile_le_iff _ n _).mpr
  intro S hS
  exact (tau_cap_induce_le G h a N b bit S hNa (hS.trans hn) hclean hboundary).trans
    (tau_induce_le_profile_of_card_le G (capOldVertices S)
      ((capOldVertices_card_le S).trans hS))

end E74
