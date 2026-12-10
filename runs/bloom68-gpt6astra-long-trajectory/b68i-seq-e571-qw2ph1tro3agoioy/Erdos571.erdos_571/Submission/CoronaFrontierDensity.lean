import Submission.CoronaFrontierDAG

/-!
# Literal connected-subcorona density and critical cut exponents

The maximum is over ALL actual connected core subsets, not just intervals,
not the whole average, and not only proper states. Every complete pendant
cut separately has nonpositive exponent at the critical gamma. Partial
selected components are never normalized by this argument.
-/

noncomputable section
open scoped Classical NNReal
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.CoronaFrontier.Core
open SimpleGraph Finset
variable {A B : Type*} [Fintype A] [Fintype B] (C : Core A B)

/-- The literal ratio m_T(X)/|X|. The empty set has ratio zero by convention. -/
def literalDensity (X : Finset (A ⊕ B)) : ℝ≥0 := (C.mass X : ℝ≥0) / (X.card : ℝ≥0)

/-- A finite symbolic maximum, with disconnected sets assigned zero. -/
def densityMaximum : ℝ≥0 := Finset.univ.sup (fun X : Finset (A ⊕ B) =>
  if (C.graph.induce (X : Set (A ⊕ B))).Connected then C.literalDensity X else 0)

/-- The real-valued density mu(T) from the universal written statement. -/
def mu : ℝ := C.densityMaximum

lemma literalDensity_le {X : Finset (A ⊕ B)}
    (hX : (C.graph.induce (X : Set (A ⊕ B))).Connected) : C.literalDensity X ≤ C.densityMaximum := by
  unfold densityMaximum
  apply Finset.le_sup_of_le (mem_univ X)
  simp only [if_pos hX]
  exact le_rfl

/-- The maximum controls each literal connected subset individually. -/
theorem mass_le_mu_mul_card {X : Finset (A ⊕ B)}
    (hX : (C.graph.induce (X : Set (A ⊕ B))).Connected) :
    (C.mass X : ℝ) ≤ C.mu * X.card := by
  obtain ⟨x⟩ := hX.nonempty
  have hp : 0 < X.card := Finset.card_pos.mpr ⟨x.val,x.property⟩
  have hh := C.literalDensity_le hX
  have hh' : (C.mass X : ℝ) / X.card ≤ C.mu := by
    exact_mod_cast hh
  exact (div_le_iff₀ (by exact_mod_cast hp)).mp hh'

/-- A single A vertex is a connected literal subcorona of density one. -/
theorem one_le_mu (a : A) : 1 ≤ C.mu := by
  let X : Finset (A ⊕ B) := {Sum.inl a}
  let : Unique (X : Set (A ⊕ B)) := {
    default := ⟨.inl a,by simp [X]⟩
    uniq := by intro v; apply Subtype.ext; simpa [X] using v.property }
  have hc : (C.graph.induce (X : Set (A ⊕ B))).Connected :=
    (SimpleGraph.IsTree.of_subsingleton (G := C.graph.induce (X : Set (A ⊕ B)))).connected
  have he : (C.graph.induce (X : Set (A ⊕ B))).edgeFinset.card = 0 := by
    have hh := (SimpleGraph.IsTree.of_subsingleton (G := C.graph.induce (X : Set (A ⊕ B)))).card_edgeFinset
    simp only [Fintype.card_unique] at hh
    omega
  let : Unique (C.InsideA X) := {
    default := ⟨a,by simp [X]⟩
    uniq := by intro v; apply Subtype.ext; simpa [X] using v.property }
  have hm : C.mass X = 1 := by simp only [mass,he,Fintype.card_unique,zero_add]
  have hcard : X.card = 1 := Finset.card_singleton _
  have hh := C.mass_le_mu_mul_card hc
  simpa only [hm,hcard,Nat.cast_one,mul_one] using hh

lemma mu_pos [Nonempty A] : 0 < C.mu :=
  lt_of_lt_of_le (by norm_num) (C.one_le_mu (Classical.choice (inferInstance : Nonempty A)))

/-- A complete pendant cut has at least as many incident edges as moving
vertices; thus the natural-number power in TreeCut is the intended exponent. -/
theorem pendant_card_le_mass {N : Finset (A ⊕ B)} (p : C.Port N) : (C.pendant p).card ≤ C.mass (C.pendant p) := by
  have ht : (C.graph.induce (C.pendant p : Set (A ⊕ B))).IsTree :=
    ⟨C.pendant_connected p,C.tree.isAcyclic.induce _⟩
  have he := ht.card_edgeFinset
  have hdc : Fintype.card (C.pendant p : Set (A ⊕ B)) = (C.pendant p).card := by
    exact Fintype.card_ofFinset _ (fun _ => Iff.rfl)
  have hp : 0 < Fintype.card (C.InsideA (C.pendant p)) :=
    Fintype.card_pos_iff.mpr ⟨⟨p.val,C.pendant_self p⟩⟩
  unfold mass
  omega

/-- The exact individual critical exponent inequality from the literal density
maximum, not an inference from whole-target balance. -/
theorem pendant_critical_exponent [Nonempty A] {N : Finset (A ⊕ B)} (p : C.Port N)
    (γ : ℝ) (hγ : 1 - 1/C.mu ≤ γ) :
    ((C.mass (C.pendant p) : ℝ) - (C.pendant p).card) - γ * C.mass (C.pendant p) ≤
      (C.mass (C.pendant p) : ℝ)/C.mu - (C.pendant p).card ∧
    (C.mass (C.pendant p) : ℝ)/C.mu - (C.pendant p).card ≤ 0 := by
  have hμ := C.mu_pos
  have hd := C.mass_le_mu_mul_card (C.pendant_connected p)
  have hm : 0 ≤ (C.mass (C.pendant p) : ℝ) := Nat.cast_nonneg _
  constructor
  · have hh := mul_le_mul_of_nonneg_right hγ hm
    have he : (1 - 1/C.mu) * C.mass (C.pendant p) =
        (C.mass (C.pendant p) : ℝ) - C.mass (C.pendant p)/C.mu := by ring
    rw [he] at hh
    linarith
  · have hh : (C.mass (C.pendant p) : ℝ)/C.mu ≤ (C.pendant p).card :=
      (div_le_iff₀ hμ).mpr (by simpa only [mul_comm] using hd)
    linarith

/-- The whole-target edge ledger, also controlled by the same literal maximum. -/
theorem target_edge_mass : C.target.edgeFinset.card = C.mass Finset.univ := by
  have ht := C.target_tree.card_edgeFinset
  have hc := C.tree.card_edgeFinset
  have hi : C.graph ≃g C.graph.induce (↑(univ : Finset (A ⊕ B)) : Set (A ⊕ B)) := {
    toEquiv := {
      toFun := fun v => ⟨v,mem_univ _⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }
  have he := Fintype.card_congr hi.mapEdgeSet
  rw [← edgeFinset_card,← edgeFinset_card] at he
  have ha : Fintype.card (C.InsideA (univ : Finset (A ⊕ B))) = Fintype.card A := by
    exact Fintype.card_congr {
      toFun := Subtype.val
      invFun := fun a => ⟨a,mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold mass
  rw [ha,← he]
  simp only [TargetVertex,Fintype.card_sum] at ht hc
  omega

end Erdos571.CoronaFrontier.Core
