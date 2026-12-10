import Submission.Proof.PatchRank29

/-! .                                                

                                                                                         
                                                                                              
-/

open Finset
open scoped Classical
noncomputable section
namespace Erdos1083.SceneCover29
open Strat

abbrev Pt (n : ℕ) := Fin n → ℝ

variable {n m : ℕ} {K H : Type*} [CommRing K] [CommRing H]
    {ν : K →+* ℝ} {μ : H →+* ℝ} {S : Set (Pt n)} {T : Set (Pt m)} {I J A B : Type*}

/-- .                                                                              -/
structure Cover (ν : K →+* ℝ) (S : Set (Pt n)) (I : Type*) where
  slots : Finset I
  b : I → Block (Fin n) K
  U : I → Set (Pt n)
  sub : ∀ i ∈ slots, U i ⊆ S
  regular : ∀ i ∈ slots, ∀ x ∈ U i, (b i).PatchAt ν (U i) x
  cover : ∀ x ∈ S, ∃ i ∈ slots, x ∈ U i

namespace Cover
variable (X : Cover ν S I)

/-- .                                                                     -/
def locate (x : S) : {i : I // i ∈ X.slots ∧ (x : Pt n) ∈ X.U i} :=
  ⟨(X.cover x x.2).choose, (X.cover x x.2).choose_spec⟩

theorem regLocus {i : I} (hi : i ∈ X.slots) : X.U i ⊆ ((X.b i).mapCoeff ν).regLocus :=
  fun x hx => (X.regular i hi x hx).1

/-- .                                                                  -/
theorem dim_eq {i : I} (hi : i ∈ X.slots) (hn : (X.U i).Nonempty) :
    RealRank.dim (X.U i) = n - (X.b i).k := by
  obtain ⟨x, hx⟩ := hn
  exact le_antisymm ((X.b i).dim_le_of_subset_regLocus ν (X.regLocus hi))
    (X.regular i hi x hx).projGE.dim_le

/-- .                                                                           -/
structure Bounded (M : ℕ) : Prop where
  card_le : X.slots.card ≤ M
  complexity_le : ∀ i ∈ X.slots, (X.b i).guardedComplexity ≤ M
  format : ∀ i ∈ X.slots, RQE.HasFormat ν (X.U i) M

/-- .                                                                                -/
def overReal : Cover (RingHom.id ℝ) S I where
  slots := X.slots
  b i := (X.b i).mapCoeff ν
  U := X.U
  sub := X.sub
  regular i hi x hx := by
    simpa only [Block.PatchAt, Block.mapCoeff_id] using X.regular i hi x hx
  cover := X.cover

theorem Bounded.overReal {X : Cover ν S I} {M : ℕ} (h : X.Bounded M) : X.overReal.Bounded M := by
  refine ⟨h.card_le, fun i hi => (Block.guardedComplexity_mapCoeff_le _ _).trans (h.complexity_le i hi), ?_⟩
  intro i hi
  obtain ⟨a, ha⟩ := (RQE.hasFormat_iff_exists_code ν _ _).mp (h.format i hi)
  exact (RQE.hasFormat_iff_exists_code _ _ _).mpr ⟨ν ∘ a, ha⟩

end Cover

/-- .                                                                                   -/
structure Partition (X : Cover ν S I) (Y : Cover μ T J) (p : A → Pt n) (q : B → Pt m)
    (E : Finset (A × B)) where
  name : E → I × J
  spec : ∀ e : E, name e ∈ X.slots ×ˢ Y.slots ∧
    p e.val.1 ∈ X.U (name e).1 ∧ q e.val.2 ∈ Y.U (name e).2

/-- .                                                                                   -/
def partition (X : Cover ν S I) (Y : Cover μ T J) (p : A → Pt n) (q : B → Pt m)
    (E : Finset (A × B)) (he : ∀ e ∈ E, p e.1 ∈ S ∧ q e.2 ∈ T) : Partition X Y p q E :=
  let x (e : E) := X.locate ⟨p e.val.1, (he e e.2).1⟩
  let y (e : E) := Y.locate ⟨q e.val.2, (he e e.2).2⟩
  ⟨fun e => ((x e).val, (y e).val), fun e =>
    ⟨mem_product.mpr ⟨(x e).2.1, (y e).2.1⟩, (x e).2.2, (y e).2.2⟩⟩

namespace Partition
variable {X : Cover ν S I} {Y : Cover μ T J} {p : A → Pt n} {q : B → Pt m}
    {E : Finset (A × B)} (P : Partition X Y p q E)

/-- .                                                            -/
def bin (ij : I × J) : Finset (A × B) :=
  E.filter fun e => ∃ h : e ∈ E, P.name ⟨e, h⟩ = ij

theorem mem_bin {ij : I × J} {e : A × B} :
    e ∈ P.bin ij ↔ ∃ h : e ∈ E, P.name ⟨e, h⟩ = ij :=
  ⟨fun h => (mem_filter.mp h).2, fun ⟨he,h⟩ => mem_filter.mpr ⟨he,he,h⟩⟩

theorem bin_subset (ij : I × J) : P.bin ij ⊆ E := filter_subset ..

theorem unique_bin {e : A × B} (he : e ∈ E) :
    ∃! ij, ij ∈ X.slots ×ˢ Y.slots ∧ e ∈ P.bin ij :=
  ⟨P.name ⟨e,he⟩, ⟨(P.spec ⟨e,he⟩).1, P.mem_bin.mpr ⟨he,rfl⟩⟩,
    fun _ h => ((P.mem_bin.mp h.2).choose_spec).symm⟩

theorem disjoint {ij ij' : I × J} (h : ij ≠ ij') : Disjoint (P.bin ij) (P.bin ij') := by
  apply disjoint_left.mpr
  intro e he he'
  exact h ((P.mem_bin.mp he).choose_spec.symm.trans (P.mem_bin.mp he').choose_spec)

theorem biUnion_bin : (X.slots ×ˢ Y.slots).biUnion P.bin = E := by
  ext e
  constructor
  · intro he
    obtain ⟨ij, _, h⟩ := mem_biUnion.mp he
    exact P.bin_subset ij h
  · intro he
    obtain ⟨ij, hij, _⟩ := P.unique_bin he
    exact mem_biUnion.mpr ⟨ij, hij⟩

theorem sum_card : (∑ ij ∈ X.slots ×ˢ Y.slots, (P.bin ij).card) = E.card := by
  rw [← card_biUnion (fun _ _ _ _ h => P.disjoint h), P.biUnion_bin]

theorem card_used_le : ((X.slots ×ˢ Y.slots).filter fun ij => (P.bin ij).Nonempty).card ≤
    X.slots.card * Y.slots.card := (card_filter_le ..).trans (card_product ..).le

theorem card_le_of_bin_le {M : ℕ} (h : ∀ ij ∈ X.slots ×ˢ Y.slots, (P.bin ij).card ≤ M) :
    E.card ≤ X.slots.card * Y.slots.card * M := by
  rw [← P.sum_card, ← card_product]
  exact (X.slots ×ˢ Y.slots).sum_le_card_nsmul _ _ h

/-- .                                                                                -/
theorem sites {ij : I × J} {e : A × B} (h : e ∈ P.bin ij) :
    ij ∈ X.slots ×ˢ Y.slots ∧ p e.1 ∈ X.U ij.1 ∧ q e.2 ∈ Y.U ij.2 := by
  obtain ⟨he, rfl⟩ := P.mem_bin.mp h
  exact P.spec ⟨e,he⟩

/-- .                                                                                          -/
theorem patches (ij : I × J) : ∀ e ∈ P.bin ij,
    (X.b ij.1).PatchAt ν (X.U ij.1) (p e.1) ∧ (Y.b ij.2).PatchAt μ (Y.U ij.2) (q e.2) := by
  intro e h
  obtain ⟨hs, hx, hy⟩ := P.sites h
  exact ⟨X.regular _ (mem_product.mp hs).1 _ hx, Y.regular _ (mem_product.mp hs).2 _ hy⟩

theorem raw_patches (ij : I × J) : ∀ e ∈ P.bin ij,
    (X.b ij.1).PatchAt ν S (p e.1) ∧ (Y.b ij.2).PatchAt μ T (q e.2) := by
  intro e h
  obtain ⟨hx, hy⟩ := P.patches ij e h
  have hs := mem_product.mp (P.sites h).1
  exact ⟨hx.mono (X.sub _ hs.1), hy.mono (Y.sub _ hs.2)⟩

theorem dims {ij : I × J} (h : (P.bin ij).Nonempty) :
    RealRank.dim (X.U ij.1) = n - (X.b ij.1).k ∧ RealRank.dim (Y.U ij.2) = m - (Y.b ij.2).k := by
  obtain ⟨e,he⟩ := h
  obtain ⟨hs, hx, hy⟩ := P.sites he
  exact ⟨X.dim_eq (mem_product.mp hs).1 ⟨_,hx⟩, Y.dim_eq (mem_product.mp hs).2 ⟨_,hy⟩⟩

end Partition

universe u

/-- .                                                                                   
                                                                                             
                                                                                               -/
theorem uniform_root (n D : ℕ) : ∃ M : ℕ, ∀ (K : Type u) [CommRing K] (ν : K →+* ℝ)
    (S : Set (Pt n)), RQE.HasFormat ν S D → ∃ X : Cover ν S (Block (Fin n) K),
      X.Bounded M ∧ X.b = id ∧ X.U = (fun c => c.patchSet ν S) ∧
      Block.SupportAtlas (Block.start (Fin n) K) ν S (Block.supportBound (Fin n) D) X.slots := by
  obtain ⟨F, H⟩ := Block.uniform_supportAtlas.{u} n D
  refine ⟨max (Block.supportBound (Fin n) D) F, ?_⟩
  intro K _ ν S fmt
  let b := Block.start (Fin n) K
  have hm : b.minor = 1 := Matrix.det_isEmpty (n := Fin 0)
  have hb : b.guardedComplexity ≤ D := by
    rw [Block.guardedComplexity, hm]
    simp [Block.complexity, b, Block.start]
  obtain ⟨L, a, hF⟩ := H K ν b S hb fmt
  let X : Cover ν S (Block (Fin n) K) := {
    slots := L, b := id, U := fun c => c.patchSet ν S
    sub := fun _ _ _ hx => Block.PatchAt.mem hx
    regular := fun _ _ _ hx => Block.PatchAt.patchSet hx
    cover := fun x hx => a.cover x hx (Block.start_valid ν x) }
  refine ⟨X, ⟨a.card_le.trans (le_max_left ..), fun c hc => (a.complexity_le c hc).trans (le_max_left ..), ?_⟩,
    rfl, rfl, a⟩
  intro c hc
  obtain ⟨Q, hQ⟩ := hF c hc
  exact ⟨Q, hQ.card_le.trans (le_max_right ..), fun p hp => (hQ.degree_le p hp).trans (le_max_right ..), hQ.controls⟩

end Erdos1083.SceneCover29
end
