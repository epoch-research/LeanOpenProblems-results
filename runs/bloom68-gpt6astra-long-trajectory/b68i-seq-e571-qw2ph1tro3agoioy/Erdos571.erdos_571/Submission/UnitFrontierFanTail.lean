import Submission.UnitFrontierFanSource

/-!
# Complete direct homogeneous finite source inequality (canonical prefix)

The prefix is the literal `o--h--x` with all remaining source coordinates in
Q. Conditional sharing is derived in `homogeneous_stem_moment`. Full-source
collisions are charged once, then a physical singleton restoration gives the
sharp `(u-1)/d` remainder. No extremal or low-beta conclusion is asserted.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking BlockEntropy

variable {W I M N V : Type*} [Fintype W] [Fintype V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem orientedProb_indicator (Q : SimpleGraph W) (side : V → Bool) (σ : W → Bool)
    (E : (W → V) → Prop) : orientedProb G Q side σ E =
      ∑ φ, orientedWeight G Q side σ φ * if E φ then 1 else 0 := by
  simp only [orientedProb, eventMass, mul_ite, mul_one, mul_zero]

/-- Discard only stem-middle restrictions; keep Q injectivity and avoidance
of the actual endpoint Y, and the current-host physical F-capacity. -/
def KilledBlock (F : SimpleGraph (Option M ⊕ N)) (out : M → W) (q : ℕ)
    (ψ : W → V) (y : V) : Prop :=
  Function.Injective ψ ∧ (∀ w, ψ w ≠ y) ∧ Ample F G (rootsAt y (ψ ∘ out)) q

/-- The fully injective supported source event used for physical restoration. -/
def FanGood [Fintype I] (F : SimpleGraph (Option M ⊕ N)) (Q : SimpleGraph W)
    (x : W) (out : M → W) (q : ℕ) (φ : Option (Option (BouquetVertex I x)) → V) : Prop :=
  IsHom G (fanFullSource Q x I) φ ∧ Function.Injective φ ∧
    ∀ i : I, Ample F G (rootsAt (φ none)
      (fun r => φ (some (some (bouquetVertex x i (out r)))))) q

/-- The old injective input is dominated by its killed-block mean in the
actual conditional stationary two-step law. -/
theorem input_le_conditional_mean (hG : ∀ z, 0 < G.degree z)
    (F : SimpleGraph (Option M ⊕ N)) {Q : SimpleGraph W} (hQ : Q.IsTree)
    (x : W) (out : M → W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ) (q : ℕ) :
    tail F (stem Q x) (stemOutput out) G side (stemColor σ x) q ≤
      (twoStepLaw G hG side hside (σ x)).expect (fun z =>
        branchMean G Q x (fun ψ => if KilledBlock G F out q ψ z.2 then 1 else 0) z.1) := by
  calc
    _ ≤ orientedProb G (stem Q x) side (stemColor σ x)
        (fun φ => KilledBlock G F out q (fun w => φ (some (some w))) (φ none)) := by
      apply orientedProb_mono
      intro φ hφ
      refine ⟨?_, ?_, ?_⟩
      · exact hφ.1.comp ((Option.some_injective _).comp (Option.some_injective _))
      · intro w he
        have hh := hφ.1 he
        cases hh
      · convert hφ.2 using 1
        funext r
        cases r <;> rfl
    _ = _ := by
      rw [orientedProb_indicator]
      exact stem_profile_mean G hG hQ x side σ hside hσ
        (fun ψ y => if KilledBlock G F out q ψ y then 1 else 0)

/-- Homogeneous promotion before the single full-source collision charge. -/
theorem input_power_le_killed [Fintype I] (hG : ∀ z, 0 < G.degree z)
    (F : SimpleGraph (Option M ⊕ N)) {Q : SimpleGraph W} (hQ : Q.IsTree)
    (x : W) (out : M → W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ) (q : ℕ) :
    (tail F (stem Q x) (stemOutput out) G side (stemColor σ x) q) ^ Fintype.card I ≤
      orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I)
        (fun φ => ∀ i : I, KilledBlock G F out q
          (fun w => φ (some (some (bouquetVertex x i w)))) (φ none)) := by
  let P (ψ : W → V) (y : V) : ℝ := if KilledBlock G F out q ψ y then 1 else 0
  let μ := twoStepLaw G hG side hside (σ x)
  let f (z : V × V) := branchMean G Q x (fun ψ => P ψ z.2) z.1
  have hf : ∀ z, 0 ≤ f z := fun z => branchMean_nonneg G Q x _
    (fun ψ => by dsimp [P]; split_ifs <;> norm_num) z.1
  have hi := input_le_conditional_mean G hG F hQ x out side σ hside hσ q
  have hj := pow_mean_le_mean_pow μ f hf (Fintype.card I)
  have hm := homogeneous_stem_moment (I := I) G hG hQ x side σ hside hσ P
  have he : μ.expect (fun z => (f z)^Fintype.card I) =
      orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I)
        (fun φ => ∀ i : I, KilledBlock G F out q
          (fun w => φ (some (some (bouquetVertex x i w)))) (φ none)) := by
    rw [← hm, orientedProb_indicator]
    apply sum_congr (by ext; simp)
    intro φ _
    congr 1
    simp [P, Finset.prod_ite_zero]
  calc
    _ ≤ (μ.expect f)^Fintype.card I :=
      pow_le_pow_left₀ (tail_nonneg F _ _ G side _ q) hi _
    _ ≤ _ := hj.trans he.le

/-- Charge full-source collisions once, after deriving the homogeneous moment. -/
theorem input_power_le_good [Fintype I] (hG : ∀ z, 0 < G.degree z)
    (F : SimpleGraph (Option M ⊕ N)) {Q : SimpleGraph W} (hQ : Q.IsTree)
    (x : W) (out : M → W) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor Q σ)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ)) (q : ℕ) :
    (tail F (stem Q x) (stemOutput out) G side (stemColor σ x) q) ^ Fintype.card I ≤
      orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I) (FanGood G F Q x out q) +
        (Nat.choose (Fintype.card (Option (Option (BouquetVertex I x)))) 2 : ℝ) / d := by
  have hcoll := oriented_collision_le_choose G hG hd hmin (fanFullSource_tree (I := I) hQ x)
    side (fanFullColor σ x I) hside (fanFullColor_proper hσ x)
  have hs := input_power_le_killed (I := I) G hG F hQ x out side σ hside hσ q
  let E (φ : Option (Option (BouquetVertex I x)) → V) := Function.Injective φ ∧
    ∀ i : I, Ample F G (rootsAt (φ none)
      (fun r => φ (some (some (bouquetVertex x i (out r)))))) q
  have hplain : orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I) E =
      orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I) (FanGood G F Q x out q) :=
    (orientedProb_supported G _ _ _ E).symm
  apply hs.trans
  calc
    _ ≤ orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I)
        (fun φ => E φ ∨ ¬Function.Injective φ) := by
      apply orientedProb_mono
      intro φ hφ
      by_cases hi : Function.Injective φ
      · exact Or.inl ⟨hi, fun i => (hφ i).2.2⟩
      · exact Or.inr hi
    _ ≤ orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I) E +
        orientedProb G (fanFullSource Q x I) side (fanFullColor σ x I) (fun φ => ¬Function.Injective φ) :=
      eventMass_or_le (orientedWeight_nonneg G _ _ _) _ _
    _ ≤ _ := by rw [hplain]; exact add_le_add le_rfl hcoll

/-- Sharp heavy/light inequality when the actual source was built by one leaf
extension. The heavy sector uses its exact old-subtree marginal. -/
theorem addLeaf_tail_of_fibre (hG : ∀ z, 0 < G.degree z)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {T : SimpleGraph W} (hT : T.IsTree) (p : W)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor T σ)
    (E : (Option W → V) → Prop) (P : (W → V) → Prop) (B : ℕ)
    (hinj : ∀ φ, E φ → Function.Injective φ)
    (hB : ∀ ψ : W → V, ¬P ψ → (univ.filter fun y => E (Option.elim' y ψ)).card ≤ B) :
    orientedProb G (addLeaf T p) side (addLeafColor σ p) E ≤
      orientedProb G T side σ (fun ψ => Function.Injective ψ ∧ P ψ) + (B : ℝ) / d := by
  have hheavy := oriented_injective_subtree_event_le G hG (addLeaf_tree hT p) hT.connected
    (addLeafOld T p) side (addLeafColor σ p) hside (addLeafColor_proper hσ p) P
  have hlight := oriented_leaf_count_le G hG hd hmin (addLeaf_tree hT p) (addLeaf_leaf T p)
    side (addLeafColor σ p) hside (addLeafColor_proper hσ p)
    (fun φ => E φ ∧ ¬P (φ ∘ some)) B (by
      intro χ
      let ψ (w : W) := χ ⟨some w, by simp⟩
      have he (y : V) : extend none y χ = Option.elim' y ψ := by
        funext z
        cases z with
        | none => exact extend_at _ _ _
        | some w => exact extend_other none y χ ⟨some w, by simp⟩
      simp only [he, Function.comp_def, Option.elim']
      by_cases hp : P ψ
      · simp [hp]
      · simpa only [hp, not_false_eq_true, and_true] using hB ψ hp)
  calc
    _ ≤ orientedProb G (addLeaf T p) side (addLeafColor σ p) (fun φ =>
        (Function.Injective φ ∧ P (φ ∘ some)) ∨ (E φ ∧ ¬P (φ ∘ some))) := by
      apply orientedProb_mono
      intro φ he
      by_cases hp : P (φ ∘ some)
      · exact Or.inl ⟨hinj φ he,hp⟩
      · exact Or.inr ⟨he,hp⟩
    _ ≤ orientedProb G (addLeaf T p) side (addLeafColor σ p)
        (fun φ => Function.Injective φ ∧ P (φ ∘ some)) +
      orientedProb G (addLeaf T p) side (addLeafColor σ p) (fun φ => E φ ∧ ¬P (φ ∘ some)) :=
      eventMass_or_le (orientedWeight_nonneg G _ _ _) _ _
    _ ≤ _ := add_le_add hheavy hlight

/-- The good-neighbor count is derived from whole-copy physical selection. -/
theorem fan_fibre_restore [Fintype I] [Fintype M] [Fintype N]
    (F : SimpleGraph (Option M ⊕ N)) (Q : SimpleGraph W) (x : W) (out : M → W)
    (ho : Function.Injective out) (hx : ∀ r, x ≠ out r)
    {u q : ℕ} (hb : 1 ≤ Fintype.card I) (hu : 1 ≤ u)
    (hq : fanThreshold (Fintype.card I) (Fintype.card N) (Fintype.card M) u ≤ q)
    (ψ : Option (BouquetVertex I x) → V)
    (hc : u ≤ (univ.filter fun y => FanGood G F Q x out q (Option.elim' y ψ)).card) :
    Ample (fanPattern F I) G (ψ ∘ fanOutput x out) u := by
  let C := univ.filter fun y => FanGood G F Q x out q (Option.elim' y ψ)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin u) ≤ Fintype.card C by simpa using hc)
  let y (j : Fin u) : V := (e j).val
  let φ (j : Fin u) : Option (Option (BouquetVertex I x)) → V := Option.elim' (y j) ψ
  have hg (j : Fin u) : FanGood G F Q x out q (φ j) := (mem_filter.mp (e j).property).2
  have hy : Function.Injective y := Subtype.val_injective.comp e.injective
  have hψ : Function.Injective ψ := by
    intro a b he
    exact Option.some.inj ((hg ⟨0,by omega⟩).2.1 (show φ ⟨0,by omega⟩ (some a) = φ ⟨0,by omega⟩ (some b) from he))
  have hw := hψ.comp (fanOutput_injective (I := I) x ho hx)
  have hframe : Function.Injective (Sum.elim (ψ ∘ fanOutput x out) y : FanRoot I M ⊕ Fin u → V) := by
    rintro (r | j) (s | k) he
    · exact congrArg Sum.inl (hw he)
    · have hh : some (fanOutput x out r) = (none : Option (Option (BouquetVertex I x))) := (hg k).2.1 he
      cases hh
    · have hh : (none : Option (Option (BouquetVertex I x))) = some (fanOutput x out s) := (hg j).2.1 he
      cases hh
    · exact congrArg Sum.inr (hy he)
  apply fan_restore hb hu hq (ψ ∘ fanOutput x out) y hframe
  · intro j
    exact (hg j).1 (addLeaf_leaf (fanSource Q x I) none).adj.symm
  · intro j i
    exact (hg j).2.2 i

/-- **Direct homogeneous b-input prefix promotion**, for the canonical actual
prefix. Other outputs need only be injective Q positions distinct from x;
they need not be source leaves. `u≥1`, `b≥1`, and `d>0` are explicit.
-/
theorem homogeneous_fan [Fintype I] [Fintype M] [Fintype N]
    (F : SimpleGraph (Option M ⊕ N)) {Q : SimpleGraph W} (hQ : Q.IsTree)
    (x : W) (out : M → W) (ho : Function.Injective out) (hx : ∀ r, x ≠ out r)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor Q σ)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {u q : ℕ} (hb : 1 ≤ Fintype.card I) (hu : 1 ≤ u)
    (hq : fanThreshold (Fintype.card I) (Fintype.card N) (Fintype.card M) u ≤ q) :
    (tail F (stem Q x) (stemOutput out) G side (stemColor σ x) q) ^ Fintype.card I ≤
      tail (fanPattern F I) (fanSource Q x I) (fanOutput x out) G side (fanSourceColor σ x I) u +
        ((Nat.choose (Fintype.card I * (Fintype.card W - 1) + 3) 2 + (u-1) : ℕ) : ℝ) / d := by
  have hG (z : V) : 0 < G.degree z := by
    exact_mod_cast hd.trans_le (hmin z)
  have hi := input_power_le_good (I := I) G hG F hQ x out side σ hside hσ hd hmin q
  have ht := addLeaf_tail_of_fibre G hG hd hmin (fanSource_tree (I := I) hQ x) none side
    (fanSourceColor σ x I) hside (fanSourceColor_proper hσ x)
    (FanGood G F Q x out q)
    (fun ψ => Ample (fanPattern F I) G (ψ ∘ fanOutput x out) u) (u-1)
    (fun _ h => h.2.1) (by
      intro ψ hp
      have hn : ¬u ≤ (univ.filter fun y => FanGood G F Q x out q (Option.elim' y ψ)).card :=
        fun hc => hp (fan_fibre_restore G F Q x out ho hx hb hu hq ψ hc)
      omega)
  rw [fanFullSource_order] at hi
  change _ ≤ tail (fanPattern F I) (fanSource Q x I) (fanOutput x out) G side (fanSourceColor σ x I) u +
    (u-1 : ℕ) / (d : ℝ) at ht
  push_cast
  rw [add_div]
  linarith

end Erdos571.UnitFrontier
