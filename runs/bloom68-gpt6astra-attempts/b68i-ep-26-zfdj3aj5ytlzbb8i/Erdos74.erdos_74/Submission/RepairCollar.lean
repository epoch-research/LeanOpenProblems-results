import Submission.RepairCore

/-!
# The buffered component repair

An empty block for the endpoints of a new signature contains a buffer of
`4 * c` levels followed by the four collar layers. A recursive repair on the
inner induced graph agrees with the new binary background throughout the
collar: the level-gap lemma measures the distance inside that induced graph.
-/

namespace Erdos74Repair

open SimpleGraph

variable {V : Type*}

/-- The local, metric-independent buffered step. The recursive hypothesis is
required for every induced subgraph and every background/signature of budget
at most `c`, not merely for a minimum bipartizing signature. -/
theorem buffered_component_repair (H : SimpleGraph V) (h : V → ℕ)
    (β γ : V → Fin 2) (Z : Finset (Sym2 V)) (c R : ℕ)
    (hstep : ∀ ⦃u v⦄, H.Adj u v → h u ≤ h v + 1)
    (hβ : ∀ ⦃u v⦄, H.Adj u v → (0 < h u ∨ 0 < h v) → β u ≠ β v)
    (hγ : BinaryBackground H Z γ) (hZ : Z.card ≤ c)
    (hR : (2 * c + 1) * (4 * c + 4) ≤ R)
    (hrec : ∀ (A : Set V) (F : Finset (Sym2 A)), F.card ≤ c →
      ∀ η : A → Fin 2, BinaryBackground (H.induce A) F η → Repair (H.induce A) F η) :
    ∃ δ : H.Coloring (Fin 3), ∀ v, R ≤ h v → δ v = lift (β v) := by
  classical
  obtain ⟨j, hj, hgap⟩ := exists_empty_level_block (edgeSeeds Z) h c (4 * c + 4)
    ((card_edgeSeeds_le Z).trans (Nat.mul_le_mul_left 2 hZ)) (by omega)
  let a := 1 + j * (4 * c + 4)
  let z := a + 4 * c
  have ha : 0 < a := by dsimp [a]; omega
  have hz : 0 < z := by dsimp [z]; omega
  have hzlast : z + 3 = (j + 1) * (4 * c + 4) := by dsimp [z, a]; ring
  have hlast : z + 3 ≤ R := by
    rw [hzlast]
    exact (Nat.mul_le_mul_right (4 * c + 4) (show j + 1 ≤ 2 * c + 1 by omega)).trans hR
  have hgap' : ∀ v ∈ edgeSeeds Z, ¬ (a ≤ h v ∧ h v ≤ z + 3) := by
    intro v hv
    simpa only [hzlast] using hgap v hv
  let A : Set V := {v | h v ≤ z + 3}
  let F : Finset (Sym2 A) := pullbackEdges (Subtype.val : A → V) Subtype.val_injective Z
  have hF : F.card ≤ c := (card_pullbackEdges_le _ _ Z).trans hZ
  have hγ' : BinaryBackground (H.induce A) F (fun v => γ v.val) :=
    hγ.pullback (Embedding.induce A).toHom (Embedding.induce (G := H) A).injective
  obtain ⟨α, hα⟩ := hrec A F hF (fun v => γ v.val) hγ'
  have hseed : ∀ s ∈ edgeSeeds F, h s.val < a := by
    intro s hs
    have hsZ := mem_edgeSeeds_of_pullback (Subtype.val : A → V) Subtype.val_injective Z hs
    have hupper : h s.val ≤ z + 3 := s.property
    have hnot := hgap' s.val hsZ
    omega
  have hagree : ∀ v : A, z ≤ h v.val → α v = lift (γ v.val) := by
    intro v hv
    apply hα
    have hd : ((4 * c + 1 : ℕ) : ℕ∞) ≤ seedEDist (H.induce A) (edgeSeeds F) v := by
      apply le_seedEDist_of_level_gap (H.induce A) (edgeSeeds F) (fun v : A => h v.val)
        (fun {u v} huv => hstep huv) v (4 * c + 1)
      intro s hs
      have hlow := hseed s hs
      dsimp [z] at hv
      omega
    apply lt_of_lt_of_le ?_ hd
    exact_mod_cast (show 4 * F.card < 4 * c + 1 by omega)
  let αext : V → Fin 3 := fun v => if hv : h v ≤ z + 3 then α ⟨v, hv⟩ else 0
  have hαext : ∀ ⦃u v⦄, H.Adj u v → h u ≤ z + 3 → h v ≤ z + 3 →
      αext u ≠ αext v := by
    intro u v huv hu hv
    simpa only [αext, dif_pos hu, dif_pos hv] using
      α.valid (show (H.induce A).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  have hγcollar : ∀ ⦃u v⦄, H.Adj u v → z ≤ h u → h u ≤ z + 3 →
      z ≤ h v → h v ≤ z + 3 → γ u ≠ γ v := by
    intro u v huv hu₀ hu₁ _ _
    apply hγ
    apply deleteEdges_adj.mpr
    refine ⟨huv, ?_⟩
    intro he
    apply hgap' u (left_mem_edgeSeeds Z he)
    exact ⟨by dsimp [z] at hu₀; omega, hu₁⟩
  have hαγ : ∀ v, z ≤ h v → h v ≤ z + 3 → αext v = lift (γ v) := by
    intro v hv₀ hv₁
    simpa only [αext, dif_pos hv₁] using hagree ⟨v, hv₁⟩ hv₀
  obtain ⟨δ, _, hout⟩ := glue H h z β γ αext hz
    (fun {u v} huv => hstep huv) (fun {u v} huv hh => hβ huv hh)
    (fun {u v} huv hu hv => hαext huv hu hv)
    (fun {u v} huv hu₀ hu₁ hv₀ hv₁ => hγcollar huv hu₀ hu₁ hv₀ hv₁) hαγ
  exact ⟨δ, fun v hv => hout v (hlast.trans hv)⟩

end Erdos74Repair
