import Submission.AssembleBands
import Submission.LowClients
import Submission.MaxcutRetire

/-!
# Global assembly of the packet and band steps

On a locally maximal cut side, retire all low clients together with the disjoint
packets of high clients. Paying for the low clients and the packet peel uses only
internal edges, leaving all spokes to the opposite side available for the band step.
-/

namespace Erdos184

universe u

open Filter SimpleGraph

private theorem outside_neighbors_sdiff {V : Type u} [Fintype V] [DecidableEq V]
    {G U : SimpleGraph V} {X : Finset V} (hU : U ≤ onVerts G X) (x : V)
    [Fintype ((G \ U).neighborSet x)] [Fintype (G.neighborSet x)] :
    (G \ U).neighborFinset x ∩ Xᶜ = G.neighborFinset x \ X := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff, mem_neighborFinset, sdiff_adj]
  exact ⟨fun ⟨⟨e, _⟩, hy⟩ ↦ ⟨e, hy⟩,
    fun ⟨e, hy⟩ ↦ ⟨⟨e, fun h ↦ hy (onVerts_adj.mp (hU h)).2.2⟩, hy⟩⟩

/-- The low-client payment, the packet peel and the band cover together pay for
all edges internal to a retired subset of size at least `X.card / r`. -/
theorem partialReservoirBound_of_steps {c r D a b : ℕ} (hr : 0 < r)
    (hpack : PacketStep.{u} c r D) (hband : BandStep.{u} D a b) :
    PartialReservoirBound.{u} (16 + c + a + 12 * b) r := by
  classical
  intro V _ G X hlocal
  let d := fun x : V ↦ (G.neighborFinset x \ X).card
  let A := X.filter fun x ↦ 16 ≤ d x
  let L := X \ A
  let F := onVerts G A
  let lowPart := onVerts G X \ F
  have hAX : A ⊆ X := Finset.filter_subset ..
  obtain ⟨hlow, hsupp, hdeg⟩ : CostLE lowPart (16 * X.card) ∧
      F.support ⊆ (A : Set V) ∧ ∀ x ∈ A, F.degree x ≤ d x := pay_low_clients G X hlocal
  obtain ⟨P, T, j, hPF, hcostP, hQA, hdis, hsep, hmass, hopt⟩ :=
    hpack F A d hsupp hdeg (fun _ hx ↦ (Finset.mem_filter.mp hx).2)

  -- The first two payments have disjoint edges, all internal to X.
  let U := lowPart ⊔ P
  have hFX : F ≤ onVerts G X := by
    intro x y e
    obtain ⟨he, hx, hy⟩ := onVerts_adj.mp e
    exact onVerts_adj.mpr ⟨he, hAX hx, hAX hy⟩
  have hUX : U ≤ onVerts G X := sup_le sdiff_le (hPF.trans hFX)
  have hcostU : CostLE U (16 * X.card + c * A.card) :=
    hlow.sup hcostP (disjoint_sdiff_self_left.mono_right hPF)
  obtain ⟨P₂, hP₂, hcost₂, hcover⟩ := hband.cover_family (G \ U) T Xᶜ j hdis (by
    intro Q hQ
    refine ⟨disjoint_compl_right.mono_left ((hQA Q hQ).trans hAX), (hopt Q hQ).1, ?_⟩
    intro x hx
    rw [outside_neighbors_sdiff hUX]
    exact (hopt Q hQ).2 x hx)

  let B := T.biUnion id
  have hBA : B ⊆ A := Finset.biUnion_subset.mpr hQA
  have hcard : B.card = ∑ Q ∈ T, Q.card := Finset.card_biUnion hdis
  have hLB : Disjoint L B := disjoint_sdiff_self_left.mono_right hBA
  have hret : L ∪ B ⊆ X := Finset.union_subset Finset.sdiff_subset (hBA.trans hAX)
  refine ⟨L ∪ B, hret, ?_, U ⊔ P₂,
    sup_le (hUX.trans (onVerts_le G X)) (hP₂.trans sdiff_le), ?_, ?_⟩
  · rw [← hcard] at hmass
    calc
      X.card = L.card + A.card := (Finset.card_sdiff_add_card_eq_card hAX).symm
      _ ≤ r * L.card + r * B.card := Nat.add_le_add (Nat.le_mul_of_pos_left _ hr) hmass
      _ = r * (L ∪ B).card := by rw [Finset.card_union_of_disjoint hLB, Nat.mul_add]
  · apply (hcostU.sup hcost₂ (disjoint_sdiff_self_right.mono_right hP₂)).mono
    rw [← hcard]
    simp only [Nat.add_mul, Nat.add_assoc]
    gcongr <;> exact Finset.card_le_univ _
  · intro x hx y hy e
    by_cases paid : U.Adj x y
    · exact Or.inl paid
    -- Any internal edge not yet paid lies in F, so neither endpoint is in L.
    have eX : (onVerts G X).Adj x y := onVerts_adj.mpr ⟨e, hret hx, hret hy⟩
    have eF : F.Adj x y := by
      by_contra h
      exact paid (Or.inl ⟨eX, h⟩)
    have inB {v : V} (hv : v ∈ L ∪ B) (hvA : v ∈ A) : v ∈ B :=
      (Finset.mem_union.mp hv).resolve_left fun hl ↦ (Finset.mem_sdiff.mp hl).2 hvA
    obtain ⟨Q, hQ, hxQ⟩ := Finset.mem_biUnion.mp (inB hx (onVerts_adj.mp eF).2.1)
    obtain ⟨R, hR, hyR⟩ := Finset.mem_biUnion.mp (inB hy (onVerts_adj.mp eF).2.2)
    have hQR : Q = R := by
      by_contra hne
      exact hsep Q hQ R hR hne x hxQ y hyR ⟨eF, fun h ↦ paid (Or.inr h)⟩
    subst R
    exact Or.inr (hcover Q hQ x hxQ y hyR ⟨e, paid⟩)

open scoped Classical in
/-- For each fixed vertex universe, the three step bounds imply the big-O decomposition
statement. The maximum cut doubles the size factor; the linear cost coefficient before
passing to big-O is `(16 + c + a + 12 * b + cCross) * (2 * r)`. -/
theorem exists_bigO_of_steps {cCross c r D a b : ℕ} (hbip : BipartiteBound.{u} cCross)
    (hr : 0 < r) (hpack : PacketStep.{u} c r D) (hband : BandStep.{u} D a b) :
    ∃ f : ℕ → ℝ, (f =O[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
        ∃ D : Finset G.Subgraph, (∀ H ∈ D, Good H.coe) ∧
          IsDecomposition G D ∧ (D.card : ℝ) ≤ f (Fintype.card V) := by
  have stage : RetirementStep.{u} (16 + c + a + 12 * b) (2 * r) :=
    PartialReservoirBound.retirementStep (partialReservoirBound_of_steps hr hpack hband)
  exact exists_bigO_of_linear_costLE fun {V} [Fintype V] G ↦
    costLE_of_retirement (Nat.mul_pos (by decide : 0 < 2) hr) hbip stage G

end Erdos184
