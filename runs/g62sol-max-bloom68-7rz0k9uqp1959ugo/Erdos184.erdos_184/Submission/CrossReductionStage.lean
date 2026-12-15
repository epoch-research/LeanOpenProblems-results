import Submission.CrossReductionRouting

/-! A single cluster reduction, including reversal in the presence of later routes. -/

namespace Erdos184.CrossReduction

open SimpleGraph CutDense
open scoped BigOperators

universe u
variable {V : Type u} [DecidableEq V] {F H X : SimpleGraph V} {s W B : Finset V} {w v : V}

/-- The new support keeps all vertices other than non-ports of `W`, plus the chosen center. -/
def kept (s W B : Finset V) (w : V) : Finset V := insert w (s \ (W \ B))

theorem kept_subset (hW : W ⊆ s) (hw : w ∈ W \ B) : kept s W B w ⊆ s := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact hW (Finset.sdiff_subset hw)
  · exact Finset.sdiff_subset hx

theorem mem_kept_of_notMem (hv : v ∈ s) (hvW : v ∉ W) : v ∈ kept s W B w :=
  Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hv, fun h ↦ hvW (Finset.sdiff_subset h)⟩)

private theorem collapse_mem_kept (hv : v ∈ s) :
    Lift.collapse (W \ B) w v ∈ kept s W B w := by
  by_cases h : v ∈ W \ B <;> simp [kept, h, hv]

/-- Assumptions on a cluster in the current working graph. -/
structure ClusterInput (F H : SimpleGraph V) (s B W : Finset V) (α Λ : ℝ) (D M : ℕ) : Prop where
  subset : W ⊆ s
  independent : ∀ ⦃v z⦄, v ∈ W → z ∈ W → ¬ F.Adj v z
  nonempty : (W \ B).Nonempty
  capacity : D ≤ W.card / 4
  dense : IsCutDense H α W
  margin : Λ ≤ α * (W.card : ℝ)
  cross : crossEdges F W (s \ W) ≤ M
  degree : ∀ v ∈ W \ B, degreeIn F s v ≤ D

/-- The forward guarantees at a cluster, and the reverse lifting guarantee.

`X` is any graph outside `W`. It need not be supported on the reduced support: later
stages can add routes on vertices that those stages themselves removed. -/
structure Stage [Fintype V] (F H : SimpleGraph V) (s W B : Finset V)
    (D T b M : ℕ) (w : V) (R : SimpleGraph V) : Prop where
  center_mem : w ∈ W \ B
  on : On R (kept s W B w)
  edgeCount_le : edgeCount R ≤ edgeCount F
  outside_adj : ∀ ⦃v z⦄, v ∉ W → z ∉ W → (R.Adj v z ↔ F.Adj v z)
  outside_degree : ∀ ⦃v⦄, v ∉ W → degreeIn R (kept s W B w) v ≤ degreeIn F s v
  outside_cross : ∀ J, Disjoint W J →
    (∀ ⦃v z⦄, v ∈ J → z ∈ J → ¬ F.Adj v z) →
    crossEdges R J (kept s W B w \ J) ≤ crossEdges F J (s \ J)
  lift : ∀ (X : SimpleGraph V), On X (Finset.univ \ W) → ∀ k : ℝ, Packed (R ⊔ X) k →
    ∃ U ≤ H, On U (W \ B) ∧ (∀ t v, degreeIn U t v ≤ D + 2 * T) ∧
      Packed ((F ⊔ X) ⊔ U) (k + ((W.card : ℝ) + (M : ℝ) / b))

/-- At a fixed outside vertex, the contraction bijects its incident residual edges
with the incident edges of the contracted graph. -/
private theorem degreeIn_contract_eq (c : Lift.Contraction F (W \ B) w)
    (hF : On F s) (hv : v ∉ W \ B) :
    degreeIn (Lift.contract F (W \ B) w) (kept s W B w) v = degreeIn F s v := by
  classical
  have hs : (kept s W B w).filter ((Lift.contract F (W \ B) w).Adj v) =
      (s.filter (F.Adj v)).image (Lift.collapse (W \ B) w) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, _, a, y, hay, ha, hy⟩
      have hav := c.eq_of_collapse_eq_of_notMem hv ha
      subst a
      exact ⟨y, ⟨(hF hay).2, hay⟩, hy⟩
    · rintro ⟨y, ⟨hy, hvy⟩, rfl⟩
      refine ⟨collapse_mem_kept hy, ?_⟩
      simpa only [Lift.Contraction.hom_apply, Lift.collapse_of_notMem hv] using c.hom.map_adj hvy
  unfold degreeIn
  rw [hs, Finset.card_image_of_injOn]
  intro y hy z hz h
  apply Sym2.congr_right.mp
  apply c.edge_injOn (x₁ := s(v, y)) (x₂ := s(v, z))
    (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
  rw [Sym2.map_mk, Sym2.map_mk, h]

private theorem degreeIn_sdiff_eq {J : Finset V}
    (hind : ∀ ⦃v z⦄, v ∈ J → z ∈ J → ¬ F.Adj v z) (hv : v ∈ J) :
    degreeIn F (s \ J) v = degreeIn F s v := by
  classical
  unfold degreeIn
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hz ↦ hind hv hz h.2⟩, h.2⟩⟩

omit [DecidableEq V] in
private theorem contraction_sup {A : Finset V} (c : Lift.Contraction F A w)
    (hx : ∀ ⦃v z⦄, X.Adj v z → v ∉ A ∧ z ∉ A) : Lift.Contraction (F ⊔ X) A w := by
  refine ⟨c.center_mem, ?_, ?_⟩
  · intro v z hv hz h
    exact h.elim (c.independent hv hz) (fun h ↦ (hx h).1 hv)
  · intro z a b hz ha hb h₁ h₂
    rcases h₁ with h₁ | h₁
    · rcases h₂ with h₂ | h₂
      · exact c.unique_neighbor hz ha hb h₁ h₂
      · exact ((hx h₂).1 hb).elim
    · exact ((hx h₁).1 ha).elim

omit [DecidableEq V] in
private theorem contract_sup {A : Finset V}
    (hx : ∀ ⦃v z⦄, X.Adj v z → v ∉ A ∧ z ∉ A) :
    Lift.contract (F ⊔ X) A w = Lift.contract F A w ⊔ X := by
  ext v z
  constructor
  · rintro ⟨hne, a, b, h | h, ha, hb⟩
    · exact Or.inl ⟨hne, a, b, h, ha, hb⟩
    · rw [Lift.collapse_of_notMem (hx h).1] at ha
      rw [Lift.collapse_of_notMem (hx h).2] at hb
      exact Or.inr (ha ▸ hb ▸ h)
  · rintro (⟨hne, a, b, h, ha, hb⟩ | h)
    · exact ⟨hne, a, b, Or.inl h, ha, hb⟩
    · exact ⟨h.ne, v, z, Or.inr h, Lift.collapse_of_notMem (hx h).1,
        Lift.collapse_of_notMem (hx h).2⟩

/-- Remove the paired edges and contract the unpaired residual, leaving one center.
Reverse this operation by lifting the packing of the whole augmented contraction and
packing the paired edges using the jointly routed connectors. -/
theorem one_cluster [Fintype V] {α Λ : ℝ} {L D T b M : ℕ}
    (hF : On F s) (hW : ClusterInput F H s B W α Λ D M)
    (budget : Budget B.card α Λ L D T b M) :
    ∃ (w : V) (R : SimpleGraph V), Stage F H s W B D T b M w R := by
  classical
  obtain ⟨w, hw⟩ := hW.nonempty
  obtain ⟨p⟩ := CrossBatch.exists_plan hF Finset.sdiff_subset hW.independent hW.degree
    hW.capacity budget.batch_pos
  have hc : Lift.Contraction p.residual (W \ B) w := Lift.Contraction.of_sdiff hw
    (fun {_ _} hv hz ↦ p.pairing.residual_independent hv hz)
    (fun {_ _ _} _ ha hb ha' hb' ↦ p.pairing.residual_unique ha hb ha' hb')
  let R := Lift.contract p.residual (W \ B) w
  have hR : On R (kept s W B w) := by
    rintro v z ⟨_, a, b, hab, rfl, rfl⟩
    exact ⟨collapse_mem_kept (hF (p.pairing.residual_le hab)).1,
      collapse_mem_kept (hF (p.pairing.residual_le hab)).2⟩
  have hcount : edgeCount R ≤ edgeCount F := by
    have he : edgeCount R = edgeCount p.residual := by
      simp only [edgeCount, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr hc.edgeEquiv).symm
    rw [he]
    exact Set.ncard_le_ncard (edgeSet_subset_edgeSet.mpr p.pairing.residual_le) (Set.toFinite _)
  have hdeg ⦃v⦄ (hv : v ∉ W) : degreeIn R (kept s W B w) v ≤ degreeIn F s v := by
    rw [degreeIn_contract_eq hc (p.pairing.residual_on hF) (fun h ↦ hv (Finset.sdiff_subset h))]
    unfold degreeIn
    apply Finset.card_le_card
    intro z hz
    obtain ⟨hzs, ha⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hzs, p.pairing.residual_le ha⟩
  refine ⟨w, R, hw, hR, hcount, ?_, hdeg, ?_, ?_⟩
  · intro v z hv hz
    rw [hc.outside_adj (fun h ↦ hv (Finset.sdiff_subset h)) (fun h ↦ hz (Finset.sdiff_subset h))]
    refine ⟨fun h ↦ p.pairing.residual_le h, fun h ↦ p.pairing.noncross_adj_residual h ?_⟩
    exact fun h' ↦ h'.2.elim (fun h ↦ hv (Finset.sdiff_subset h.1))
      (fun h ↦ hz (Finset.sdiff_subset h.1))
  · intro J hWJ hind
    apply Finset.sum_le_sum
    intro v hv
    have hvW : v ∉ W := fun hvW ↦ Finset.disjoint_left.mp hWJ hvW hv
    rw [degreeIn_sdiff_eq hind hv]
    exact (degreeIn_mono R Finset.sdiff_subset v).trans (hdeg hvW)
  · intro X hX k hpack
    have hXA ⦃v z⦄ (h : X.Adj v z) : v ∉ W \ B ∧ z ∉ W \ B :=
      ⟨fun hv ↦ (Finset.mem_sdiff.mp (hX h).1).2 (Finset.sdiff_subset hv),
        fun hz ↦ (Finset.mem_sdiff.mp (hX h).2).2 (Finset.sdiff_subset hz)⟩
    have hpack' : Packed (Lift.contract (p.residual ⊔ X) (W \ B) w) k := by
      rw [contract_sup hXA]
      exact hpack
    let q := (contraction_sup hc hXA).plan hpack'
    exact route_and_pack p q hF hX hW.degree hW.dense hW.margin hW.cross budget

end Erdos184.CrossReduction
