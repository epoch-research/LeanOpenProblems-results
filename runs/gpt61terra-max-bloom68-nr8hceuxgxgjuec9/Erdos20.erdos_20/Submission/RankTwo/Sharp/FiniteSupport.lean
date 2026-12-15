import Submission.RankTwo.Sharp.SharpFinite

/-!
# Removing the finite-vertex assumption

A finite edge family has finite union.  Restrict each edge to that finite
support and use the finite-vertex theorem.  All edges, degrees, and disjoint
packings are transported by the injective subtype inclusion.
-/

namespace Erdos20SharpRankTwo

open Finset Set Erdos20FiniteLemma Erdos20RankTwoAll

/-- Lifting edges along an injection preserves each original vertex degree. -/
theorem liftFamily_degree_at {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (F : Finset (Finset α)) (x : α) :
    ((liftFamily f F).filter (fun A => f x ∈ A)).card =
      (F.filter (fun A => x ∈ A)).card := by
  classical
  have heq : (liftFamily f F).filter (fun A => f x ∈ A) =
      (F.filter (fun A => x ∈ A)).image (fun A => A.image f) := by
    ext A
    constructor
    · intro hA
      obtain ⟨hA, hx⟩ := Finset.mem_filter.mp hA
      obtain ⟨B, hBF, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨y, hyB, hy⟩ := Finset.mem_image.mp hx
      have hxy : y = x := hf hy
      refine Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBF, ?_⟩, rfl⟩
      simpa [hxy] using hyB
    · intro hA
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B, hBF, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
  rw [heq, Finset.card_image_iff.mpr (Finset.image_injective hf).injOn]

/-- An injective vertex map sends a disjoint packing to a disjoint packing. -/
theorem liftFamily_disjointPacking {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (P : Finset (Finset α))
    (hP : DisjointPacking P) : DisjointPacking (liftFamily f P) := by
  intro A hA B hB hAB
  obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
  have hne : A' ≠ B' := by
    intro h
    apply hAB
    rw [h]
  exact (Finset.disjoint_image hf).mpr (hP hA' hB' hne)

/-- Sharp Chvátal–Hanson bound for an arbitrary finite 2-set edge family,
    even when the ambient vertex type is infinite. -/
theorem graph_card_le_chvatal {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ d) :
    F.card ≤ chvatalHansonExpr d := by
  classical
  let V := F.biUnion id
  let e : V → α := Subtype.val
  let restriction : Finset α → Finset V := fun A => A.subtype (fun x => x ∈ V)
  let G : Finset (Finset V) := F.image restriction
  have hV {A : Finset α} (hA : A ∈ F) : A ⊆ V := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨A, hA, hx⟩
  have hrestrict {A : Finset α} (hA : A ∈ F) : (restriction A).image e = A := by
    ext x
    simp only [restriction, e, Finset.mem_image, Finset.mem_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hV hA hx⟩, hx, rfl⟩
  have hGimage : liftFamily e G = F := by
    ext A
    constructor
    · intro hA
      obtain ⟨B, hBG, hBA⟩ := Finset.mem_image.mp hA
      obtain ⟨D, hDF, rfl⟩ := Finset.mem_image.mp hBG
      rw [hrestrict hDF] at hBA
      exact hBA ▸ hDF
    · intro hA
      refine Finset.mem_image.mpr ⟨restriction A, ?_, hrestrict hA⟩
      exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
  have hGcard : G.card = F.card := by
    calc
      G.card = (liftFamily e G).card := (liftFamily_card e Subtype.val_injective G).symm
      _ = F.card := by rw [hGimage]
  have hGunif : ∀ A ∈ G, A.card = 2 := by
    intro A hA
    have hAimg : A.image e ∈ F := by
      rw [← hGimage]
      exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hc := hF (A.image e) hAimg
    rw [Finset.card_image_iff.mpr Subtype.val_injective.injOn] at hc
    exact hc
  have hGdeg (x : V) : (G.filter (fun A => x ∈ A)).card ≤ d := by
    have h := liftFamily_degree_at e Subtype.val_injective G x
    rw [hGimage] at h
    rw [← h]
    exact hdegree x
  have hGmatching : ∀ P ⊆ G, DisjointPacking P → P.card ≤ d := by
    intro P hPG hP
    have hPsub : liftFamily e P ⊆ F := by
      rw [← hGimage]
      apply Finset.image_subset_image
      exact hPG
    have h := hmatching (liftFamily e P) hPsub
      (liftFamily_disjointPacking e Subtype.val_injective P hP)
    simpa [liftFamily_card e Subtype.val_injective P] using h
  have h := graph_card_le_chvatal_finite G d hd hGunif hGdeg hGmatching
  rw [hGcard] at h
  exact h


/-- The same sharp upper bound with floor divisions written explicitly. -/
theorem graph_card_le_chvatal_explicit {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (d : ℕ) (hd : 1 ≤ d)
    (hF : ∀ A ∈ F, A.card = 2)
    (hdegree : ∀ x : α, (F.filter (fun A => x ∈ A)).card ≤ d)
    (hmatching : ∀ P ⊆ F, DisjointPacking P → P.card ≤ d) :
    F.card ≤ d^2 + (d / 2) * (d / ((d + 1) / 2)) := by
  simpa [chvatalHansonExpr] using graph_card_le_chvatal F d hd hF hdegree hmatching

end Erdos20SharpRankTwo
