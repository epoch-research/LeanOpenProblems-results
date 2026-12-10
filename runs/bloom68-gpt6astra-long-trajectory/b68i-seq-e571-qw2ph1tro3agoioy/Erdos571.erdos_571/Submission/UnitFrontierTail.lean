import Submission.UnitFrontierPacking

/-!
# Sharp finite unit source-leaf inequality

The full source is never extended. The light sector is summed using the
actual leaf transition, and the heavy sector first drops its payload and
weakens injectivity, then takes the exact connected-subtree marginal. There
is consequently no collision allowance. Singleton pruned sources are valid.
-/

noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W M N V : Type*} [Fintype W] [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adding homomorphism support costs no mass. -/
theorem orientedProb_supported (S : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) :
    orientedProb G S side σ (fun φ => IsHom G S φ ∧ E φ) = orientedProb G S side σ E := by
  rw [orientedProb_eq_two, orientedProb_eq_two]
  congr 1
  apply prob_congr_on_hom
  intro φ hh
  simp only [hh, true_and]

/-- Exact leaf disintegration in the individually prescribed orientation. -/
theorem orientedWeight_extend (hG : ∀ z, 0 < G.degree z)
    {S : SimpleGraph W} (hS : S.IsTree) {v h : W} (hl : Leaf S v h)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    (y : V) (ψ : Without v → V) :
    orientedWeight G S side σ (extend v y ψ) =
      orientedWeight G (prune S v) side (σ ∘ Subtype.val) ψ *
        transition G (ψ ⟨h, hl.ne.symm⟩) y := by
  rw [orientedWeight_eq_anchor G hS.connected side σ hside hσ h,
    orientedWeight_eq_anchor G (hl.isTree_prune hS).connected side (σ ∘ Subtype.val)
      hside (fun _ _ he => hσ he) ⟨h, hl.ne.symm⟩]
  exact anchorWeight_extend G hG hl ⟨h, hl.ne.symm⟩ (fun z => side z = σ h) y ψ

/-- Sharp normalized singleton cut, `(L,m)=(1,1)`. There is no factor two and
no nontrivial-source atom estimate is applied to the remaining tree. -/
theorem oriented_leaf_count_le [Nonempty V] (hG : ∀ z, 0 < G.degree z)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {S : SimpleGraph W} (hS : S.IsTree) {v h : W} (hl : Leaf S v h)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    (E : (W → V) → Prop) (B : ℕ)
    (hB : ∀ ψ : Without v → V, (univ.filter fun y => E (extend v y ψ)).card ≤ B) :
    orientedProb G S side σ E ≤ (B : ℝ) / d := by
  unfold orientedProb eventMass
  rw [sum_assignments v]
  have hinner (ψ : Without v → V) :
      (∑ y : V, if E (extend v y ψ) then
        transition G (ψ ⟨h, hl.ne.symm⟩) y else 0) ≤ (B : ℝ) / d := by
    rw [← Finset.sum_filter]
    calc
      _ ≤ ∑ _y ∈ univ.filter (fun y => E (extend v y ψ)), d⁻¹ :=
        sum_le_sum fun y _ => transition_le_inv G hd hmin _ _
      _ = ((univ.filter (fun y => E (extend v y ψ))).card : ℝ) / d := by
        simp [div_eq_mul_inv]
      _ ≤ (B : ℝ) / d := div_le_div_of_nonneg_right (by exact_mod_cast hB ψ) hd.le
  calc
    _ = ∑ ψ : Without v → V, orientedWeight G (prune S v) side (σ ∘ Subtype.val) ψ *
        (∑ y : V, if E (extend v y ψ) then transition G (ψ ⟨h, hl.ne.symm⟩) y else 0) := by
      apply sum_congr rfl
      intro ψ _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      rw [orientedWeight_extend G hG hS hl side σ hside hσ]
      split_ifs <;> simp
    _ ≤ ∑ ψ : Without v → V, orientedWeight G (prune S v) side (σ ∘ Subtype.val) ψ *
        ((B : ℝ) / d) := sum_le_sum fun ψ _ =>
      mul_le_mul_of_nonneg_left (hinner ψ) (orientedWeight_nonneg G _ _ _ _)
    _ = (B : ℝ) / d := by
      rw [← Finset.sum_mul]
      have hsum : (∑ ψ : Without v → V,
          orientedWeight G (prune S v) side (σ ∘ Subtype.val) ψ) = 1 := by
        convert sum_orientedWeight G hG (hl.isTree_prune hS) side (σ ∘ Subtype.val)
          hside (fun _ _ he => hσ he) using 1
        congr 1
        ext; simp
      rw [hsum, one_mul]

/-- General heavy/light domination on an actual leaf fibre. Only the light
fibre count is a combinatorial premise; the subtree marginal is derived. -/
theorem leaf_tail_of_fibre [Nonempty V] (hG : ∀ z, 0 < G.degree z)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {S : SimpleGraph W} (hS : S.IsTree) {v h : W} (hl : Leaf S v h)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    (E : (W → V) → Prop) (P : (Without v → V) → Prop) (B : ℕ)
    (hinj : ∀ φ, E φ → Function.Injective φ)
    (hB : ∀ ψ : Without v → V, ¬P ψ → (univ.filter fun y => E (extend v y ψ)).card ≤ B) :
    orientedProb G S side σ E ≤
      orientedProb G (prune S v) side (σ ∘ Subtype.val) (fun ψ => Function.Injective ψ ∧ P ψ) +
        (B : ℝ) / d := by
  let e : Copy (prune S v) S := ⟨⟨Subtype.val, fun {_ _} h => h⟩, Subtype.val_injective⟩
  have hheavy := oriented_injective_subtree_event_le G hG hS (hl.isTree_prune hS).connected
    e side σ hside hσ P
  have hlight := oriented_leaf_count_le G hG hd hmin hS hl side σ hside hσ
    (fun φ => E φ ∧ ¬P (fun w => φ w.val)) B (by
      intro ψ
      by_cases hp : P ψ
      · simp only [extend_restrict, hp, not_true_eq_false, and_false, filter_false, card_empty]
        exact Nat.zero_le _
      · simpa only [extend_restrict, hp, not_false_eq_true, and_true] using hB ψ hp)
  calc
    _ ≤ orientedProb G S side σ (fun φ =>
        (Function.Injective φ ∧ P (φ ∘ e)) ∨ (E φ ∧ ¬P (fun w => φ w.val))) := by
      apply orientedProb_mono
      intro φ he
      by_cases hp : P (φ ∘ e)
      · exact Or.inl ⟨hinj φ he, hp⟩
      · exact Or.inr ⟨he, hp⟩
    _ ≤ orientedProb G S side σ (fun φ => Function.Injective φ ∧ P (φ ∘ e)) +
        orientedProb G S side σ (fun φ => E φ ∧ ¬P (fun w => φ w.val)) :=
      eventMass_or_le (orientedWeight_nonneg G S side σ) _ _
    _ ≤ _ := add_le_add hheavy hlight

variable {G}
namespace LeafSource
variable {S : SimpleGraph W} {out : Option M → W} (L : LeafSource S out)
    (F : SimpleGraph (Option M ⊕ N))

/-- Supported, fully injective old experiments in this exact leaf fibre. -/
def goodChoices (G : SimpleGraph V) [DecidableRel G.Adj]
    (ψ : L.SourceVertex → V) (q : ℕ) : Finset V :=
  univ.filter fun y => IsHom G S (extend (out none) y ψ) ∧
    Function.Injective (extend (out none) y ψ) ∧
      Ample F G (extend (out none) y ψ ∘ out) q

/-- `u` distinct good source-leaf values restore the actual new pattern power,
with the new root at the source anchor. All other outputs remain literal. -/
theorem fibre_restore [Fintype M] [Fintype N] {u q : ℕ}
    (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q)
    (ψ : L.SourceVertex → V) (hc : u ≤ (L.goodChoices F G ψ q).card) :
    Ample (unitPattern F) G (ψ ∘ L.output) u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin u) ≤ Fintype.card (L.goodChoices F G ψ q) by simpa using hc)
  let y (j : Fin u) : V := (e j).val
  let φ (j : Fin u) := extend (out none) (y j) ψ
  have hgood (j : Fin u) : IsHom G S (φ j) ∧ Function.Injective (φ j) ∧
      Ample F G (φ j ∘ out) q := (mem_filter.mp (e j).property).2
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have hval (j : Fin u) (w : L.SourceVertex) : φ j w.val = ψ w := extend_other _ _ _ w
  have hport (j : Fin u) : φ j (out none) = y j := extend_at _ _ _
  have hψ : Function.Injective ψ := by
    intro x x' he
    apply Subtype.ext
    apply (hgood ⟨0, by omega⟩).2.1
    simpa only [hval] using he
  have hframe : Function.Injective (Sum.elim (ψ ∘ L.output) y : Option M ⊕ Fin u → V) := by
    rintro (r | j) (s | k) he
    · exact congrArg Sum.inl (L.output_injective (hψ he))
    · have hz : (L.output r).val = out none :=
        (hgood k).2.1 ((hval k (L.output r)).trans (he.trans (hport k).symm))
      exact ((L.output r).property hz).elim
    · have hz : (L.output s).val = out none :=
        (hgood j).2.1 ((hval j (L.output s)).trans (he.symm.trans (hport j).symm))
      exact ((L.output s).property hz).elim
    · exact congrArg Sum.inr (hy he)
  apply unit_restore hu hq (ψ ∘ L.output) y hframe
  · intro j
    have hh := (hgood j).1 L.leaf.adj.symm
    change G.Adj (φ j L.anchor) (φ j (out none)) at hh
    simpa only [Function.comp_apply, hport, show L.anchor = (L.output none).val from rfl, hval] using hh
  · intro j
    have he : φ j ∘ out = rootsAt (y j) (fun r => (ψ ∘ L.output) (some r)) := by
      funext r
      cases r with
      | none => exact hport j
      | some r => exact hval j (L.output (some r))
    rw [← he]
    exact (hgood j).2.2

/-- The sharp `u-1` count is derived from physical restoration, not assumed. -/
theorem light_fibre_card_le [Fintype M] [Fintype N] {u q : ℕ}
    (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q)
    (ψ : L.SourceVertex → V) (hlight : ¬Ample (unitPattern F) G (ψ ∘ L.output) u) :
    (L.goodChoices F G ψ q).card ≤ u - 1 := by
  have hh : ¬u ≤ (L.goodChoices F G ψ q).card := fun hc =>
    hlight (L.fibre_restore F hu hq ψ hc)
  omega

end LeafSource

/-- **UNIT source-leaf consumption**, in either inherited orientation.

`u≥1`, `d>0`, positive minimum degree and source-leaf/protected-output geometry
are explicit. The pattern can have no other roots and even no input interiors.
The remainder may be a singleton. No independence, light-tail assumption,
forbidden target, source reset, or collision term occurs in the statement.
-/
theorem unit_source_leaf [Fintype M] [Fintype N] [Nonempty V]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (L : LeafSource S out)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {u q : ℕ} (hu : 1 ≤ u) (hq : unitThreshold (Fintype.card N) u ≤ q) :
    tail F S out G side σ q ≤
      tail (unitPattern F) L.source L.output G side (σ ∘ L.inclusion) u + (u - 1 : ℕ) / (d : ℝ) := by
  have hG (z : V) : 0 < G.degree z := by
    have hh : (0 : ℝ) < (G.degree z : ℝ) := hd.trans_le (hmin z)
    exact_mod_cast hh
  unfold tail
  rw [← orientedProb_supported G S side σ]
  exact leaf_tail_of_fibre G hG hd hmin hS L.leaf side σ hside hσ
    (fun φ => IsHom G S φ ∧ Function.Injective φ ∧ Ample F G (φ ∘ out) q)
    (fun ψ => Ample (unitPattern F) G (ψ ∘ L.output) u) (u-1)
    (fun _ h => h.2.1) (fun ψ hp => by
      convert L.light_fibre_card_le F hu hq ψ hp using 1
      unfold LeafSource.goodChoices
      congr 1
      ext; simp)

/-- The displayed cutoff `(a+1)u-a+1`, with no slack. -/
theorem unit_source_leaf_exact [Fintype M] [Fintype N] [Nonempty V]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (L : LeafSource S out)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {u : ℕ} (hu : 1 ≤ u) :
    tail F S out G side σ ((Fintype.card N + 1) * u - Fintype.card N + 1) ≤
      tail (unitPattern F) L.source L.output G side (σ ∘ L.inclusion) u + (u - 1 : ℕ) / (d : ℝ) :=
  unit_source_leaf F hS L hd hmin side σ hside hσ hu le_rfl

end Erdos571.UnitFrontier
