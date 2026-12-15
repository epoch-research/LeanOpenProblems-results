import Submission.TreeCountRoot

/-!
# The finite family of overlap unions

The members are genuine graphs, not predicates asserting the desired counting
bound. Each is exactly the union of `p` distinct labelled injective copies of
`T`, with the same images on all roots and arbitrary overlap elsewhere.  We
pack them on `Fin m` for `m ≤ p * |V(T)|`.  For positive `p`, containing one of
these graphs is equivalent to the rooted-power predicate already used in
`Submission.RootedEmbedding`.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W X V : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V]

/-- The edge union of actual injective labelled copies; no extra edges or
vertices are inserted by this definition. -/
def overlapGraph (T : SimpleGraph W) {p : ℕ} (fs : Fin p → (W ↪ X)) : SimpleGraph X where
  Adj x y := ∃ i a b, T.Adj a b ∧ fs i a = x ∧ fs i b = y
  symm := ⟨by
    rintro x y ⟨i, a, b, hab, ha, hb⟩
    exact ⟨i, b, a, hab.symm, hb, ha⟩⟩
  loopless := ⟨by
    intro x
    rintro ⟨i, a, b, hab, ha, hb⟩
    exact hab.ne ((fs i).injective (ha.trans hb.symm))⟩

/-- An actual union of distinct labelled copies. Every vertex is used, the
roots coincide, and the edge set is exactly the union of the copied edges. -/
def IsOverlapUnion (T : SimpleGraph W) (R : Finset W) (p : ℕ)
    (H : SimpleGraph X) : Prop :=
  ∃ fs : Fin p → (W ↪ X), Function.Injective fs ∧
    (∀ i j w, w ∈ R → fs i w = fs j w) ∧
    (∀ x : X, ∃ i w, fs i w = x) ∧ H = overlapGraph T fs

/-- A graph together with a size at most `N`, all graphs having canonical
finite vertex labels. -/
abbrev PackedGraphs (N : ℕ) := Σ m : Fin (N+1), SimpleGraph (Fin m.val)

/-- The finite family of all possible `p`-copy overlap unions. -/
def overlapUnionFamily (T : SimpleGraph W) (R : Finset W) (p : ℕ) :
    Set (PackedGraphs (p * Fintype.card W)) :=
  {K | IsOverlapUnion T R p K.2}

/-- Finiteness is a theorem about the actual graph family, not an assumption. -/
theorem overlapUnionFamily_finite (T : SimpleGraph W) (R : Finset W) (p : ℕ) :
    (overlapUnionFamily T R p).Finite := by
  classical
  exact Set.toFinite _

/-- A rooted power in a host determines a member of the finite overlap-union
family that the host contains. -/
theorem family_copy_of_hasPower (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hpower : E571Rooted.HasRootedPower T G Rᶜ p) :
    ∃ K : PackedGraphs (p * Fintype.card W),
      K ∈ overlapUnionFamily T R p ∧ K.2.IsContained G := by
  classical
  obtain ⟨root, fs, hfsinj, hfs⟩ := hpower
  have hprops (i : Fin p) := (E571Rooted.mem_rootedCopies T G Rᶜ root (fs i)).mp (hfs i)
  let S : Finset V := univ.image (fun iw : Fin p × W => fs iw.1 iw.2)
  have hS : S.card ≤ p * Fintype.card W := by
    calc
      S.card ≤ (univ : Finset (Fin p × W)).card := Finset.card_image_le
      _ = p * Fintype.card W := by simp [Fintype.card_prod]
  let lift (i : Fin p) (w : W) : ↥S :=
    ⟨fs i w, Finset.mem_image.mpr ⟨(i, w), Finset.mem_univ _, rfl⟩⟩
  let e : ↥S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let F (i : Fin p) : W ↪ Fin S.card :=
    ⟨fun w => e (lift i w), by
      intro a b hab
      apply (hprops i).1
      exact congrArg Subtype.val (e.injective hab)⟩
  have hFinj : Function.Injective F := by
    intro i j hij
    apply hfsinj
    funext w
    have h := congrArg (fun f : W ↪ Fin S.card => f w) hij
    exact congrArg Subtype.val (e.injective h)
  have hroots : ∀ i j w, w ∈ R → F i w = F j w := by
    intro i j w hw
    apply congrArg e
    apply Subtype.ext
    have hw' : w ∉ Rᶜ := by simpa using hw
    exact ((hprops i).2.2 w hw').trans ((hprops j).2.2 w hw').symm
  have hcover : ∀ x : Fin S.card, ∃ i w, F i w = x := by
    intro x
    obtain ⟨⟨i, w⟩, _, he⟩ := Finset.mem_image.mp (e.symm x).2
    refine ⟨i, w, ?_⟩
    change e (lift i w) = x
    rw [← e.apply_symm_apply x]
    apply congrArg e
    exact Subtype.ext he
  let K : PackedGraphs (p * Fintype.card W) :=
    ⟨⟨S.card, by omega⟩, overlapGraph T F⟩
  refine ⟨K, ⟨F, hFinj, hroots, hcover, rfl⟩, ?_⟩
  let j : Fin S.card → V := fun x => (e.symm x).1
  have hj : Function.Injective j := Subtype.val_injective.comp e.symm.injective
  refine ⟨⟨⟨j, ?_⟩, hj⟩⟩
  rintro x y ⟨i, a, b, hab, rfl, rfl⟩
  change G.Adj (e.symm (e (lift i a))).1 (e.symm (e (lift i b))).1
  simpa [lift] using (hprops i).2.1 a b hab

/-- A copy of a family member yields the `p` actual labelled rooted copies.
Positivity supplies a first copy to use as the root assignment. -/
theorem hasPower_of_family_copy (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hp : 0 < p)
    (K : PackedGraphs (p * Fintype.card W)) (hK : K ∈ overlapUnionFamily T R p)
    (hc : K.2.IsContained G) : E571Rooted.HasRootedPower T G Rᶜ p := by
  classical
  obtain ⟨fs, hfsinj, hroots, _, heq⟩ := hK
  obtain ⟨j⟩ := hc
  let i₀ : Fin p := ⟨0, hp⟩
  let copies : Fin p → (W → V) := fun i w => j (fs i w)
  let root : W → V := copies i₀
  refine ⟨root, copies, ?_, ?_⟩
  · intro i k hik
    apply hfsinj
    apply Function.Embedding.ext
    intro w
    exact j.injective (congrFun hik w)
  · intro i
    apply (E571Rooted.mem_rootedCopies T G Rᶜ root (copies i)).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      exact (fs i).injective (j.injective hab)
    · intro a b hab
      apply j.toHom.map_adj
      rw [heq]
      exact ⟨i, a, b, hab, rfl, rfl⟩
    · intro w hw
      have hwR : w ∈ R := by simpa using hw
      exact congrArg j (hroots i i₀ w hwR)

/-- Exact semantic bridge between the existing rooted-power predicate and
ordinary (non-induced) containment of the explicitly finite graph family. -/
theorem hasPower_iff_contains_family (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hp : 0 < p) :
    E571Rooted.HasRootedPower T G Rᶜ p ↔
      ∃ K : PackedGraphs (p * Fintype.card W),
        K ∈ overlapUnionFamily T R p ∧ K.2.IsContained G :=
  ⟨family_copy_of_hasPower T G R p,
    fun ⟨K, hK, hc⟩ => hasPower_of_family_copy T G R p hp K hK hc⟩

/-- Family-freeness is exactly rooted-power-freeness for positive powers. -/
theorem family_free_iff_no_power (T : SimpleGraph W) (G : SimpleGraph V)
    (R : Finset W) (p : ℕ) (hp : 0 < p) :
    (∀ K ∈ overlapUnionFamily T R p, K.2.Free G) ↔
      ¬ E571Rooted.HasRootedPower T G Rᶜ p := by
  constructor
  · intro hfree hpower
    obtain ⟨K, hK, hc⟩ := family_copy_of_hasPower T G R p hpower
    exact hfree K hK hc
  · intro hfree K hK hc
    exact hfree (hasPower_of_family_copy T G R p hp K hK hc)

end E571TreeCount

#print axioms E571TreeCount.overlapUnionFamily_finite
#print axioms E571TreeCount.hasPower_iff_contains_family
#print axioms E571TreeCount.family_free_iff_no_power
