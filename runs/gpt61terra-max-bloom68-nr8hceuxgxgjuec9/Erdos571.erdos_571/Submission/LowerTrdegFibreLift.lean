import Submission.LowerTrdegFibre

/-!
# Lifting an infinite rooted-copy fibre

An infinite family of actual injective rooted copies gives, in a common field
extension, arbitrarily many injective copies whose values at one nonroot role
and scalar coordinate are independent over the original field. This handles
the noncollision and bipartition-orientation bookkeeping explicitly.
-/

open Set Finset MvPolynomial
open scoped BigOperators

namespace E571LowerTrdeg

universe u v w

/-- Generic-coordinate lifting for actual tagged rooted graph copies. It uses
no balance, no interpolation, no algebraic closure, and no characteristic
assumption. Distinct lifted copies may overlap arbitrarily. -/
theorem exists_lifted_rooted_copies_of_infinite
    (K : Type u) [Field K] (W : Type v) [Fintype W] [DecidableEq W] (I : Type w)
    (G : SimpleGraph W) (U : Finset W) (b d : ℕ)
    (c : (↥U × Monomial (Fin b ⊕ Fin b) d) → K) (root : W → Tagged b K)
    (hinf : (rootedCopySet G U b d c root).Infinite) :
    ∃ (role : ↥U) (k : Fin b) (L : Type (max u v w)) (hL : Field L),
      letI := hL
      ∃ (hAlg : Algebra K L),
        letI := hAlg
        ∃ copies : I → (W ↪ Tagged b L),
          (∀ i a, a ∉ U → copies i a = mapTagged (algebraMap K L) (root a)) ∧
          (∀ i a b', G.Adj a b' →
            (genericHost b d ((algebraMap K L) ∘ c)).Adj (copies i a) (copies i b')) ∧
          AlgebraicIndependent K (fun i => taggedCoord (copies i role) k) := by
  classical
  let S₀ := rootedCopySet G U b d c root
  obtain ⟨color, hcell⟩ := exists_infinite_finite_fibre S₀ copyColor hinf
  let cell : Set (W ↪ Tagged b K) := {f | f ∈ S₀ ∧ copyColor f = color}
  let S : Set (W × Fin b → K) := copyCoord '' cell
  have hS : S.Infinite := hcell.image (copyCoord_injOn_color S₀ color)
  have hn : ∀ x ∈ S, ∀ uv : SameSidePair color,
      ∃ k, MvPolynomial.eval x (differencePolynomial (K := K) uv k) ≠ 0 := by
    rintro x ⟨f, hf, rfl⟩ uv
    exact copyCoord_noncollision color f hf.2 uv
  obtain ⟨⟨role, k⟩, L, hL, hAlg, x, hproj, hx, hrel, hnonzero⟩ :=
    exists_independent_points_preserving_open_relations K I (SameSidePair color) (Fin b)
      S differencePolynomial hS hn
  let : Field L := hL
  let : Algebra K L := hAlg
  have hrole : role ∈ U := by
    by_contra hnot
    apply hproj
    apply (Set.finite_singleton (taggedCoord (root role) k)).subset
    rintro _ ⟨z, ⟨f, hf, rfl⟩, rfl⟩
    change taggedCoord (f role) k = taggedCoord (root role) k
    rw [hf.1.1 role hnot]
  obtain ⟨f₀, hf₀⟩ := hcell.nonempty
  have hcolor : ∀ a b', G.Adj a b' → color a ≠ color b' := by
    intro a b' hab heq
    have hside := genericHost_adj_side_ne b d c (f₀ a) (f₀ b') (hf₀.1.2 a b' hab)
    apply hside
    rw [show taggedSide (f₀ a) = color a from congrFun hf₀.2 _,
      show taggedSide (f₀ b') = color b' from congrFun hf₀.2 _]
    exact heq
  have hinj (i : I) : Function.Injective
      (fun a : W => taggedMk (color a) (fun k => x i (a, k))) := by
    intro a b' heq
    by_contra hne
    have hs : color a = color b' := by
      have h := congrArg taggedSide heq
      simpa only [taggedSide_mk] using h
    let ab : SameSidePair color := ⟨(a, b'), hne, hs⟩
    obtain ⟨k', hk'⟩ := hnonzero i ab
    have hc : x i (a, k') = x i (b', k') := by
      have h := congrArg (fun z => taggedCoord z k') heq
      simpa only [taggedCoord_mk] using h
    apply hk'
    simp [differencePolynomial, ab, hc]
  let copies : I → (W ↪ Tagged b L) := fun i =>
    ⟨fun a => taggedMk (color a) (fun k => x i (a, k)), hinj i⟩
  have hroots : ∀ i a, a ∉ U →
      copies i a = mapTagged (algebraMap K L) (root a) := by
    intro i a ha
    have hcside : color a = taggedSide (root a) := by
      have h := congrFun hf₀.2 a
      change taggedSide (f₀ a) = color a at h
      rw [hf₀.1.1 a ha] at h
      exact h.symm
    have hc (k' : Fin b) : x i (a, k') =
        algebraMap K L (taggedCoord (root a) k') := by
      let p : MvPolynomial (W × Fin b) K :=
        MvPolynomial.X (a, k') - MvPolynomial.C (taggedCoord (root a) k')
      have hp : ∀ z ∈ S, MvPolynomial.eval z p = 0 := by
        rintro z ⟨f, hf, rfl⟩
        simp [p, copyCoord, hf.1.1 a ha]
      have h := hrel i p hp
      simpa [p, sub_eq_zero] using h
    rw [← taggedMk_eta (mapTagged (algebraMap K L) (root a))]
    simp only [taggedSide_map, taggedCoord_map]
    change taggedMk (color a) (fun k => x i (a, k)) =
      taggedMk (taggedSide (root a)) ((algebraMap K L) ∘ taggedCoord (root a))
    rw [hcside]
    congr 1
    funext k'
    exact hc k'
  have hcopy : ∀ i a b', G.Adj a b' →
      (genericHost b d ((algebraMap K L) ∘ c)).Adj (copies i a) (copies i b') := by
    intro i a b' hab
    have heval (j : ↥U) :
        MvPolynomial.eval (x i ∘ edgeIndex color a b')
          (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0 := by
      have hp : ∀ z ∈ S, MvPolynomial.eval z
          (MvPolynomial.rename (edgeIndex color a b') (genericPolynomial d c j)) = 0 := by
        rintro z ⟨f, hf, rfl⟩
        exact copy_edge_polynomial_vanishes U b d c f color hf.2 a b' (hf.1.2 a b' hab) j
      have h := hrel i _ hp
      rw [MvPolynomial.aeval_rename] at h
      rw [← genericPolynomial_map]
      rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
      exact h
    have hs := hcolor a b' hab
    change genericAdj b d ((algebraMap K L) ∘ c)
      (taggedMk (color a) (fun k => x i (a, k)))
      (taggedMk (color b') (fun k => x i (b', k)))
    cases ha : color a <;> cases hb : color b'
    · simp [ha, hb] at hs
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x i (a, k)) (fun k => x i (b', k)))
          (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0
      intro j
      have heq : x i ∘ edgeIndex color a b' =
          Sum.elim (fun k => x i (a, k)) (fun k => x i (b', k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · change ∀ j, MvPolynomial.eval
          (Sum.elim (fun k => x i (b', k)) (fun k => x i (a, k)))
          (genericPolynomial d ((algebraMap K L) ∘ c) j) = 0
      intro j
      have heq : x i ∘ edgeIndex color a b' =
          Sum.elim (fun k => x i (b', k)) (fun k => x i (a, k)) := by
        funext z
        cases z <;> simp [edgeIndex, ha]
      rw [← heq]
      exact heval j
    · simp [ha, hb] at hs
  refine ⟨⟨role, hrole⟩, k, L, hL, hAlg, copies, hroots, hcopy, ?_⟩
  simpa [copies] using hx

#print axioms exists_lifted_rooted_copies_of_infinite

end E571LowerTrdeg
