import Submission.AvoidCharts
import Submission.LowerCharts

/-! # Generic avoidance of disjoint rooted powers

Select one nonroot role. In a copy of the power its images are distinct
*tagged* vectors. For each scalar coordinate, every injective tuple of marked
values selects a sample disjoint off the roots. Its incidence chart bounds the
coordinate set, and the product bound on the tagged vectors bounds the power.
There is no balance, connectivity, or finiteness-of-the-field hypothesis.
-/

namespace Power571
open Function SimpleGraph MvPolynomial AlgebraicLower571 BicliqueLower571 Avoid

variable {r a b w t : ℕ}

/-- Relabel just the copy indices, keeping the common roots fixed. -/
private def selectV (s : Fin w → Fin t) : PowerV r a w → PowerV r a t :=
  Sum.map id (Prod.map s id)

private lemma selectV_injective {s : Fin w → Fin t} (hs : Injective s) :
    Injective (selectV (r := r) (a := a) s) := injective_id.sumMap (hs.prodMap injective_id)

private lemma selectV_liftV (s : Fin w → Fin t) (j : Fin w) (v : BaseV r a) :
    selectV s (liftV j v) = liftV (s j) v := by cases v <;> rfl

private lemma tagged_ext {T : Type} {x y : T ⊕ T} (htag : x.isRight = y.isRight)
    (hv : label x = label y) : x = y := by cases x <;> cases y <;> simp_all [label]

/-- Distinct tagged vectors with at most `D` values in each coordinate. -/
private lemma card_tagged {K : Type} {D : ℕ} (m : Fin t → (Fin b → K) ⊕ (Fin b → K))
    (hm : Injective m) (S : Fin b → Finset K) (hmem : ∀ i k, label (m i) k ∈ S k)
    (hD : ∀ k, (S k).card ≤ D) : t ≤ 2 * D ^ b := by
  classical
  let code (i : Fin t) : Bool × ((k : Fin b) → ↥(S k)) :=
    ((m i).isRight, fun k => ⟨_, hmem i k⟩)
  have hinj : Injective code := by
    intro i j h
    apply hm
    apply tagged_ext (congrArg Prod.fst h)
    exact funext fun k => congrArg (fun p : Bool × ((k : Fin b) → ↥(S k)) => (p.2 k).val) h
  have hprod : ∏ k, (S k).card ≤ D ^ b := calc
    ∏ k, (S k).card ≤ ∏ _k : Fin b, D := Finset.prod_le_prod' fun k _ => hD k
    _ = D ^ b := by simp
  calc
    t = Fintype.card (Fin t) := (Fintype.card_fin t).symm
    _ ≤ Fintype.card (Bool × ((k : Fin b) → ↥(S k))) := Fintype.card_le_of_injective code hinj
    _ = 2 * ∏ k, (S k).card := by simp [Fintype.card_pi]
    _ ≤ _ := Nat.mul_le_mul_left _ hprod

/-- One nonzero exceptional polynomial and one threshold work for **all** larger
powers over **all** field extensions of `ZMod 2`. Only the disjoint power is
forbidden; the theorem does not count overlapping extensions. -/
theorem Pattern.generic_avoidance_all (P : Pattern r a b) (ha : 0 < a) :
    ∃ t₀ ≥ 1, ∃ B : MvPolynomial (CoeffIdx a b (b * (b * r + 1))) (ZMod 2), B ≠ 0 ∧
      ∀ t ≥ t₀, ∀ (K : Type) [Field K] [Algebra (ZMod 2) K]
        (c : CoeffIdx a b (b * (b * r + 1)) → K), aeval c B ≠ 0 →
        (P.power t).Free (host (tests c)) := by
  classical
  let w := b * r + 1
  let d := b * w
  let i₀ : Fin a := ⟨0, ha⟩
  let M (g : (Edge b w → Bool) × Fin b) := chart P d g.1
  let mark (g : (Edge b w → Bool) × Fin b) (j : Fin w) : Slot r a b w := (.inr (j,i₀), g.2)
  have hdim : Fintype.card (Slot r a b w) < Fintype.card (Row a b w) + w := by
    simp only [Slot, PowerV, Row, Edge, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    calc
      (r + w * a) * b = w * b * a + b * r := by ring
      _ < w * b * a + w := Nat.add_lt_add_left (Nat.lt_succ_self _) _
  have hdeg : Fintype.card (Edge b w) - 1 ≤ d := by simp [Edge, d, Nat.mul_comm]
  obtain ⟨B,D,hB,hgrid⟩ := incidence_grid M mark hdim
  refine ⟨2 * D ^ b + 1, by omega, B, hB, ?_⟩
  intro t ht K _ _ c hgood
  rintro ⟨f⟩
  let m (i : Fin t) := f (.inr (i,i₀))
  have hm : Injective m := fun _ _ h => congrArg Prod.fst (Sum.inr.inj (f.injective h))
  let S (k : Fin b) := Finset.univ.image (fun i => label (m i) k)
  have hD (k : Fin b) : (S k).card ≤ D := by
    apply hgrid K c hgood (S k)
    intro z hz hi
    choose s _ hmark using fun j => Finset.mem_image.mp (hz j)
    have hs : Injective s := by
      intro i j hij
      exact hi ((hmark i).symm.trans ((congrArg (fun l => label (m l) k) hij).trans (hmark j)))
    let F (v : PowerV r a w) := f (selectV s v)
    have hF : Injective F := f.injective.comp (selectV_injective hs)
    have hadj (e : Edge b w) :
        (host (tests c)).Adj (F (liftV e.1 (P.u e.2))) (F (liftV e.1 (P.v e.2))) := by
      simpa only [F, selectV_liftV, Copy.toHom_apply] using f.toHom.map_adj (P.power_adj (s e.1) e.2)
    obtain ⟨o, hrank, hkernel⟩ := sample_incidence P c F hF hadj hdeg
    exact ⟨(o,k), coords F, fun j => (hmark j).symm, hrank, hkernel⟩
  have hbound := card_tagged m hm S (fun i k => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hD
  omega

/-- Single-power form for the parameters `0 < a < b` of the tree-power program. -/
theorem Pattern.generic_avoidance (P : Pattern r a b) (ha : 0 < a) (_hab : a < b) :
    ∃ t ≥ 1, ∃ B : MvPolynomial (CoeffIdx a b (b * (b * r + 1))) (ZMod 2), B ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K]
        (c : CoeffIdx a b (b * (b * r + 1)) → K), aeval c B ≠ 0 →
        (P.power t).Free (host (tests c)) := by
  obtain ⟨t, ht, B, hB, hall⟩ := P.generic_avoidance_all ha
  exact ⟨t, ht, B, hB, hall t le_rfl⟩

end Power571
