import Submission.Collar
import Submission.Neighborhood
import Submission.RadiusFaults

/-!
# Buffered repair: signatures, obstructions, and numerical parameters

The obstruction is a proposition in every vertex universe and uses an actual
finite graph with an injective graph homomorphism into the ambient graph.
Signatures are arbitrary finite families of unordered pairs: they need not be
minimum, and may contain pairs which are not edges.
-/

namespace Erdos74Repair

open SimpleGraph

universe u

/-- The next-budget threshold. -/
def obstructionBudget (t : ℕ) : ℕ := (2 * t + 1) * (t + 1)

/-- An explicit universal radius bound; no order bound is needed for repair. -/
def obstructionRadius (t : ℕ) : ℕ :=
  2 * obstructionBudget t * (8 * obstructionBudget t + 1)

/-- A finite connected, edge-robust, bounded-radius actual subgraph, presented
by an injective homomorphism. The witness lives in the ambient vertex universe. -/
def RadiusObstruction {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (W : Type u) (_ : Fintype W) (H : SimpleGraph W) (φ : H →g G),
    Function.Injective φ ∧ H.Connected ∧
      ∃ t : ℕ, 0 < t ∧ Erdos74Radius.EdgeRobust H t ∧
        H.radius ≤ (obstructionRadius t : ℕ∞)

/-- Obstructions compose with injective homomorphisms. In particular they
pass from an induced subgraph to the original graph. -/
theorem RadiusObstruction.map {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (h : RadiusObstruction H) (φ : H →g G)
    (hφ : Function.Injective φ) : RadiusObstruction G := by
  obtain ⟨X, inst, J, ψ, hψ, hJ, t, ht, hrob, hrad⟩ := h
  exact ⟨X, inst, J, φ.comp ψ, hφ.comp hψ, hJ, t, ht, hrob, hrad⟩

/-- An induced-subgraph version of obstruction transport. -/
theorem RadiusObstruction.of_induce {V : Type u} {G : SimpleGraph V}
    (A : Set V) (h : RadiusObstruction (G.induce A)) : RadiusObstruction G :=
  h.map (Embedding.induce A).toHom (Embedding.induce (G := G) A).injective

/-- The auxiliary budget used in the strong induction. -/
def repairBudget (k : ℕ) : ℕ :=
  Nat.findGreatest (fun j => obstructionBudget j ≤ k) k

lemma repairBudget_spec {k : ℕ} (hk : 1 ≤ k) :
    obstructionBudget (repairBudget k) ≤ k := by
  exact Nat.findGreatest_spec (P := fun j => obstructionBudget j ≤ k) (Nat.zero_le k)
    (show obstructionBudget 0 ≤ k by simpa [obstructionBudget] using hk)

lemma repairBudget_lt {k : ℕ} (hk : 1 ≤ k) : repairBudget k < k := by
  have h := repairBudget_spec hk
  unfold obstructionBudget at h
  nlinarith

lemma repairBudget_blocks {k : ℕ} (hk : 1 ≤ k) :
    (2 * repairBudget k + 1) * (4 * repairBudget k + 4) ≤ 4 * k := by
  have h := repairBudget_spec hk
  unfold obstructionBudget at h
  nlinarith

lemma lt_obstructionBudget_succ {k : ℕ} (hk : 1 ≤ k) :
    k < obstructionBudget (repairBudget k + 1) := by
  have hc := repairBudget_lt hk
  have hnot := Nat.findGreatest_is_greatest (P := fun j => obstructionBudget j ≤ k)
    (show Nat.findGreatest (fun j => obstructionBudget j ≤ k) k < repairBudget k + 1
      by change repairBudget k < repairBudget k + 1; omega)
    (show repairBudget k + 1 ≤ k by omega)
  exact Nat.lt_of_not_ge hnot

lemma radiusBound_le_obstructionRadius {k t : ℕ} (hkt : k ≤ obstructionBudget t) :
    2 * k * (8 * k + 1) ≤ obstructionRadius t := by
  unfold obstructionRadius
  gcongr

variable {V W : Type*}

/-- A prescribed binary background, proper after deletion of the signature. -/
def BinaryBackground (G : SimpleGraph V) (F : Finset (Sym2 V))
    (β : V → Fin 2) : Prop :=
  ∀ ⦃u v⦄, (G.deleteEdges F).Adj u v → β u ≠ β v

/-- A three-color repair keeps the prescribed binary background strictly
outside the closed radius-`4 * F.card` seed neighborhood. -/
def Repair (G : SimpleGraph V) (F : Finset (Sym2 V)) (β : V → Fin 2) : Prop :=
  ∃ δ : G.Coloring (Fin 3), ∀ v,
    ((4 * F.card : ℕ) : ℕ∞) < seedEDist G (edgeSeeds F) v → δ v = lift (β v)

/-- Pull a signature back through an injective vertex map. -/
noncomputable def pullbackEdges (f : W → V) (hf : Function.Injective f)
    (F : Finset (Sym2 V)) : Finset (Sym2 W) :=
  F.preimage (Sym2.map f) (Sym2.map.injective hf).injOn

@[simp] lemma mem_pullbackEdges (f : W → V) (hf : Function.Injective f)
    (F : Finset (Sym2 V)) (e : Sym2 W) :
    e ∈ pullbackEdges f hf F ↔ Sym2.map f e ∈ F :=
  Finset.mem_preimage

lemma card_pullbackEdges_le (f : W → V) (hf : Function.Injective f)
    (F : Finset (Sym2 V)) : (pullbackEdges f hf F).card ≤ F.card := by
  apply Finset.card_le_card_of_injOn (Sym2.map f)
  · intro e he
    exact (mem_pullbackEdges f hf F e).mp he
  · exact (Sym2.map.injective hf).injOn

lemma mem_edgeSeeds_of_pullback (f : W → V) (hf : Function.Injective f)
    (F : Finset (Sym2 V)) {s : W} (hs : s ∈ edgeSeeds (pullbackEdges f hf F)) :
    f s ∈ edgeSeeds F := by
  obtain ⟨e, he, hs⟩ := (mem_edgeSeeds _ _).mp hs
  exact (mem_edgeSeeds _ _).mpr ⟨Sym2.map f e,
    (mem_pullbackEdges f hf F e).mp he, Sym2.mem_map.mpr ⟨s, hs, rfl⟩⟩

lemma BinaryBackground.pullback {G : SimpleGraph V} {H : SimpleGraph W}
    {F : Finset (Sym2 V)} {β : V → Fin 2} (hβ : BinaryBackground G F β)
    (f : H →g G) (hf : Function.Injective f) :
    BinaryBackground H (pullbackEdges f hf F) (fun v => β (f v)) := by
  intro u v huv
  obtain ⟨huv, he⟩ := deleteEdges_adj.mp huv
  apply hβ
  apply deleteEdges_adj.mpr
  refine ⟨f.map_rel huv, ?_⟩
  simpa only [Finset.mem_coe, mem_pullbackEdges, Sym2.map_mk] using he

lemma lift_ne_two (b : Fin 2) : lift b ≠ 2 := by
  intro h
  have hv := congrArg Fin.val h
  change b.val = 2 at hv
  omega

/-- The zero- and one-pair base cases; junk pairs and diagonal pairs are
allowed. At most one signature endpoint is recolored with color `2`. -/
theorem repair_of_card_le_one (G : SimpleGraph V) (F : Finset (Sym2 V))
    (β : V → Fin 2) (hβ : BinaryBackground G F β) (hF : F.card ≤ 1) :
    Repair G F β := by
  classical
  by_cases hzero : F.card = 0
  · have he : F = ∅ := Finset.card_eq_zero.mp hzero
    subst F
    refine ⟨Coloring.mk (fun v => lift (β v)) ?_, fun _ _ => rfl⟩
    intro u v huv
    apply lift_injective.ne
    apply hβ
    simpa using huv
  have hone : F.card = 1 := by omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hone
  induction e using Sym2.inductionOn with
  | hf a b =>
      let δ : V → Fin 3 := fun v => if v = a then 2 else lift (β v)
      have hδ : ∀ ⦃u v⦄, G.Adj u v → δ u ≠ δ v := by
        intro u v huv
        by_cases hu : u = a
        · have hv : v ≠ a := fun hv => huv.ne (hu.trans hv.symm)
          simpa only [δ, if_pos hu, if_neg hv] using (lift_ne_two (β v)).symm
        · by_cases hv : v = a
          · simpa only [δ, if_neg hu, if_pos hv] using lift_ne_two (β u)
          · simp only [δ, if_neg hu, if_neg hv]
            apply lift_injective.ne
            apply hβ
            apply deleteEdges_adj.mpr
            refine ⟨huv, ?_⟩
            intro he
            have heq : s(u, v) = s(a, b) := Finset.mem_singleton.mp he
            have ha : a ∈ s(u, v) := heq.symm ▸ Sym2.mem_mk_left a b
            rcases Sym2.mem_iff.mp ha with ha | ha
            · exact hu ha.symm
            · exact hv ha.symm
      refine ⟨Coloring.mk δ (fun {u v} huv => hδ huv), ?_⟩
      intro v hv
      have hne : v ≠ a := by
        intro heq
        subst v
        have hs : a ∈ edgeSeeds ({s(a, b)} : Finset (Sym2 V)) :=
          left_mem_edgeSeeds _ (Finset.mem_singleton_self _)
        rw [(seedEDist_eq_zero_iff G _ a).mpr hs] at hv
        simp at hv
      exact if_neg hne

/-- Assemble the component repairs on the signature neighborhood, keeping the
background outside it. Edges leaving the neighborhood have their inside
endpoint on the last level, where the component coloring is already binary. -/
theorem repair_of_component_colorings (G : SimpleGraph V) (F : Finset (Sym2 V))
    (β : V → Fin 2) (hβ : BinaryBackground G F β)
    (hC : ∀ C : (G.induce (near G (edgeSeeds F) (4 * F.card))).ConnectedComponent,
      ∃ δ : C.toSimpleGraph.Coloring (Fin 3), ∀ v : C,
        4 * F.card ≤ componentLevel G (edgeSeeds F) (4 * F.card) C v →
          δ v = lift (β v.val.val)) : Repair G F β := by
  classical
  let S := edgeSeeds F
  let R := 4 * F.card
  let U := near G S R
  choose δ hδ using hC
  let B : (G.induce U).Coloring (Fin 3) := (G.induce U).homOfConnectedComponents δ
  have hboundary (v : U) (hv : R ≤ seedLevel G S v.val) : B v = lift (β v.val) :=
    hδ ((G.induce U).connectedComponentMk v) ⟨v, rfl⟩ hv
  have hout : ∀ ⦃u v⦄, G.Adj u v → (u ∉ U ∨ v ∉ U) → β u ≠ β v := by
    intro u v huv huvout
    apply hβ
    apply deleteEdges_adj.mpr
    refine ⟨huv, ?_⟩
    intro he
    rcases huvout with hu | hv
    · exact hu (mem_near_of_mem_seed G S R (left_mem_edgeSeeds F he))
    · exact hv (mem_near_of_mem_seed G S R (right_mem_edgeSeeds F he))
  let color : V → Fin 3 := fun v => if hv : v ∈ U then B ⟨v, hv⟩ else lift (β v)
  have hcolor : ∀ ⦃u v⦄, G.Adj u v → color u ≠ color v := by
    intro u v huv
    by_cases hu : u ∈ U
    · by_cases hv : v ∈ U
      · simpa only [color, dif_pos hu, dif_pos hv] using
          B.valid (show (G.induce U).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      · have hlevel := seedLevel_eq_radius_of_adj_outside G S hu hv huv
        have hb := hboundary ⟨u, hu⟩ hlevel.ge
        simp only [color, dif_pos hu, dif_neg hv, hb]
        exact lift_injective.ne (hout huv (Or.inr hv))
    · by_cases hv : v ∈ U
      · have hlevel := seedLevel_eq_radius_of_adj_outside G S hv hu huv.symm
        have hb := hboundary ⟨v, hv⟩ hlevel.ge
        simp only [color, dif_neg hu, dif_pos hv, hb]
        exact lift_injective.ne (hout huv (Or.inl hu))
      · simp only [color, dif_neg hu, dif_neg hv]
        exact lift_injective.ne (hout huv (Or.inl hu))
  refine ⟨Coloring.mk color (fun {u v} huv => hcolor huv), ?_⟩
  intro v hv
  have hvout : v ∉ U := not_le_of_gt hv
  exact dif_neg hvout

end Erdos74Repair
