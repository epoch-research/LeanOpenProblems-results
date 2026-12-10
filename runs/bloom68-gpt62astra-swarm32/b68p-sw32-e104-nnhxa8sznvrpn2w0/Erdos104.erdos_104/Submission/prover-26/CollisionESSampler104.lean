import Submission.CollisionESJoin104
import Submission.CollisionRelation104

/-!
# First-pass adapter for a sampler of true collisions

The product-index ultrafilter needed by `CollisionRelation` is the pushforward of
the *given* sampler on `Σ i, ↥(hits i)`. Its density follows from the identical counts
on the two representations. An injective algebra hom back to the original germ field
transports the pair and joint tests, so the output equation and hit event are about
the original sampler. No inverse on empty stages, or independent choice of sampler,
is involved.
-/

namespace Erdos104.CollisionESJoin

open Filter Finset ESCapture CollisionRelation MvPolynomial

noncomputable section

namespace FirstPass

variable {I W : Type*} {U : Ultrafilter I} {N : I → ℕ} {t : I → Finset W}

/-- Forget only the proof of membership in the stage's true witness set. -/
def forget (t : I → Finset W) (r : Sigma (fun i => ↥(t i))) : I × W := (r.1,r.2.val)

variable (S : Sampler U N (fun i => ↥(t i)))

abbrev prodV : Ultrafilter (I × W) := S.V.map (forget t)

theorem toProd : Tendsto (forget t) (S.V : Filter _) (prodV S : Filter _) := le_rfl

theorem project : Tendsto Prod.fst (prodV S : Filter (I × W)) (U : Filter I) := by
  rw [Tendsto, prodV, Ultrafilter.coe_map, Filter.map_map]
  exact S.toStage

/-- Every large product event contains a uniformly cubic mass of the original hits. -/
theorem dense {s : Set (I × W)} (hs : s ∈ prodV S) :
    DenseSampling.Dense U (fun i => N i ^ 3) t s := by
  obtain ⟨m, hm⟩ := S.positive (Ultrafilter.mem_map.mp hs)
  refine ⟨m, hm.mono fun i hi => ?_⟩
  have he : mass (forget t ⁻¹' s) i = (DenseSampling.fiber t s i).card :=
    card_subtype_filter (t i) (fun w => (i,w) ∈ s)
  exact he ▸ hi.le

variable (K : Type*) [Field K]

/-- Pullback of product-index germs to the original sigma-index germs. This commutes
with the two *specific* stage algebras used in `CollisionRelation` and `ESCapture`. -/
def pull :
    letI := PacketGerm.pullAlgebra (C := K) Prod.fst (project S)
    letI := S.baseTop K
    FieldAt (prodV S) K →ₐ[FieldAt U K] FieldAt S.V K := by
  letI := PacketGerm.pullAlgebra (C := K) Prod.fst (project S)
  letI := S.baseTop K
  exact { PacketGerm.pullHom (forget t) (toProd S) with
    commutes' := fun c => Germ.inductionOn c fun _ => rfl }

variable {K}

/-- Coordinates of an arbitrary product wire packet are preserved literally. -/
theorem pull_coords {ι : Type*} (p : I × W → ι → K) :
    letI := PacketGerm.pullAlgebra (C := K) Prod.fst (project S)
    letI := S.baseTop K
    pull S K ∘ coords (prodV S) p = coords S.V (p ∘ forget t) := rfl

/-- The original `_of_sampler` theorem at `prodV`, transported back to the sigma
sampler. Both the polynomial evaluation and the retained-hit event use `S.V`. -/
theorem exists_dense_sections [Infinite K] (p q : I × W → Plane K) :
    letI := S.baseTop K
    let x := coords S.V (p ∘ forget t)
    let y := coords S.V (q ∘ forget t)
    ¬ AlgebraicIndependent (FieldAt U K) (Fin.append x y) →
    AlgebraicIndependent (FieldAt U K) x → AlgebraicIndependent (FieldAt U K) y →
      ∃ T : DenseSections U (fun i => N i ^ 3) t p q,
        aeval (Fin.append x y) T.R = 0 ∧ ∀ᶠ r : Sigma (fun i => ↥(t i)) in S.V, r.2.val ∈ T.hits r.1 := by
  let := S.baseTop K
  let := PacketGerm.pullAlgebra (C := K) Prod.fst (project S)
  dsimp only
  intro hdep hx hy
  let φ := pull S K
  let z := Fin.append (coords (prodV S) p) (coords (prodV S) q)
  have hh : φ ∘ z = Fin.append (coords S.V (p ∘ forget t)) (coords S.V (q ∘ forget t)) := by
    funext i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
      simp only [z, Function.comp_apply, Fin.append_left, Fin.append_right] <;> rfl
  have hd : ¬ AlgebraicIndependent (FieldAt U K) z := fun h => hdep (hh ▸ h.map' φ.injective)
  obtain ⟨T,hz,he⟩ := exists_dense_sections_of_sampler (project S) (dense S) p q hd
    (AlgebraicIndependent.of_comp φ hx) (AlgebraicIndependent.of_comp φ hy)
  refine ⟨T, ?_, ((toProd S).eventually he).mono fun r hr => mem_goodHits.mpr ⟨r.2.property,hr⟩⟩
  rw [← hh, Function.comp_def, ← comp_aeval]
  exact (congrArg φ hz).trans (map_zero φ)

end FirstPass

section Raw

variable {I W K : Type*} [Field K] [Infinite K] {U : Ultrafilter I} {N : I → ℕ}
    {L : I → Type*} (B : ∀ i, ClassTrim.Batch W K (L i))
    (S : Sampler U N (fun i => ↥(B i).hits))

/-- No choice of other coordinates changes the order of either marked pair. -/
theorem side_of_triples {k T : Type*} [Field k] [Field T] [Algebra k T] {z : Slot → T}
    (h : ∀ e : Fin 3 ↪ Slot, AlgebraicIndependent k (z ∘ e)) (s : Fin 2) :
    AlgebraicIndependent k (fun j => z (s,j)) := by
  let e : Fin 3 ↪ Slot := ⟨![(s,0), (s,1), (s.rev,0)], by fin_cases s <;> decide⟩
  have he := (h e).comp Fin.castSucc (Fin.castSucc_injective (n := 2))
  convert he using 1
  funext j
  fin_cases j <;> rfl

/-- First-pass entry point at all true collisions. Pair independence is supplied by
the existing triple sampler theorem; only joint dependence remains a field input.
The two `Fin 2` packets and all four sampled scalars are the very same wires as in
`array B`, with no algebraic-closedness hypothesis. -/
theorem firstPass {M : ℕ} (hg : Tendsto N U atTop)
    (ha : ∀ᶠ i in U, Axes (B i) (N i)) (hc : ∀ᶠ i in U, (B i).TriCap M) :
    letI := S.baseTop K
    let x := fun j => (array B).z S (0,j)
    let y := fun j => (array B).z S (1,j)
    ¬ AlgebraicIndependent (FieldAt U K) (Fin.append x y) →
      ∃ T : DenseSections U (fun i => N i ^ 3) (fun i => (B i).hits)
          (fun v => (B v.1).point v.2) (fun v => (B v.1).query v.2),
        aeval (Fin.append x y) T.R = 0 ∧ ∀ᶠ r : Sigma (fun i => ↥(B i).hits) in S.V, r.2.val ∈ T.hits r.1 := by
  let := S.baseTop K
  dsimp only
  intro hd
  have ht := (array B).triple_independent S hg ((ha.and hc).mono fun i h => tripleBounds B i h.1 h.2)
  exact FirstPass.exists_dense_sections S (fun v => (B v.1).point v.2) (fun v => (B v.1).query v.2)
    hd (side_of_triples ht 0) (side_of_triples ht 1)

end Raw
end
end Erdos104.CollisionESJoin
