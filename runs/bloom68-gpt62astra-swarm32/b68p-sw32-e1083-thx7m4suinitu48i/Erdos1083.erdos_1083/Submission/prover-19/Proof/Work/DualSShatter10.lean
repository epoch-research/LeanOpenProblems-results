import FormalConjecturesUtil

/-!
# Polynomial trace growth for strict simplex straddlers

Each sampled index carries two affine forms. A tuple straddles an index if **one and the
same** form has both a strictly positive and a strictly negative vertex evaluation.
We count the distinct subsets of the original sample, not subsets of the doubled forms.

The linear sign bound uses Sauer–Shelah: coefficient rows shattered by the positive
halfspaces must be linearly independent. We test both a row and its negative, so no
genericity, nonvanishing, or affine independence of the vertices is needed.
-/

namespace Erdos1083.DualSimplex10.Upstream.Cut20

open Finset
open scoped BigOperators

section Linear

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]


noncomputable def linearPosMask (a : ι → V) (S : Finset ι) (L : V →ₗ[ℝ] ℝ) : Finset ι := by
  classical exact S.filter fun i => 0 < L (a i)

@[simp] theorem mem_linearPosMask {a : ι → V} {S : Finset ι} {L : V →ₗ[ℝ] ℝ} {i : ι} :
    i ∈ linearPosMask a S L ↔ i ∈ S ∧ 0 < L (a i) := by
  classical simp [linearPosMask]


noncomputable def linearPosTraces (a : ι → V) (S : Finset ι) : Finset (Finset ι) := by
  classical exact S.powerset.filter fun T => ∃ L : V →ₗ[ℝ] ℝ, linearPosMask a S L = T

@[simp] theorem mem_linearPosTraces {a : ι → V} {S T : Finset ι} :
    T ∈ linearPosTraces a S ↔ ∃ L : V →ₗ[ℝ] ℝ, linearPosMask a S L = T := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨L, rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), L, rfl⟩

private theorem subset_sample_of_shatters [DecidableEq ι] {a : ι → V} {S s : Finset ι}
    (hs : (linearPosTraces a S).Shatters s) : s ⊆ S := by
  classical
  obtain ⟨u, hu, hsu⟩ := hs.exists_superset
  exact hsu.trans (mem_powerset.mp (mem_filter.mp hu).1)




private theorem independent_of_shatters [DecidableEq ι] {a : ι → V} {S s : Finset ι}
    (hs : (linearPosTraces a S).Shatters s) : LinearIndependent ℝ (fun i : s => a i) := by
  classical
  have hsS := subset_sample_of_shatters hs
  have nonpos (c : s → ℝ) (hc : ∑ i : s, c i • a i = 0) (j : s) : c j ≤ 0 := by
    let t := s.filter fun i => ∃ h : i ∈ s, 0 < c ⟨i, h⟩
    obtain ⟨u, hu, he⟩ := hs (t := t) (filter_subset ..)
    obtain ⟨L, rfl⟩ := mem_linearPosTraces.mp hu
    have sign (i : s) : 0 < L (a i) ↔ 0 < c i := by
      have hm := Finset.ext_iff.mp he i.val
      simpa [t, i.property, hsS i.property] using hm
    have hterm (i : s) : 0 ≤ c i * L (a i) := by
      by_cases hi : 0 < c i
      · exact (mul_pos hi ((sign i).2 hi)).le
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hi) (le_of_not_gt (mt (sign i).1 hi))
    have hsum := congrArg L hc
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hsum
    have hle := single_le_sum (fun i _ => hterm i) (mem_univ j)
    exact le_of_not_gt fun hj => (mul_pos hj ((sign j).2 hj)).not_ge (hle.trans_eq hsum)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  apply le_antisymm (nonpos c hc j)
  have hn := nonpos (fun i => -c i) (by simp only [neg_smul, sum_neg_distrib, hc, neg_zero]) j
  exact neg_nonpos.mp hn



theorem card_linearPosTraces_le [Module.Finite ℝ V] (a : ι → V) (S : Finset ι) :
    (linearPosTraces a S).card ≤ (1 + S.card) ^ Module.finrank ℝ V := by
  classical
  let r := Module.finrank ℝ V
  let A := linearPosTraces a S
  have hsub : A.shatterer ⊆ (range (r + 1)).biUnion (fun k => S.powersetCard k) := by
    intro s hs
    have h := mem_shatterer.mp hs
    have hcard : s.card ≤ r := by simpa [r] using (independent_of_shatters h).fintype_card_le_finrank
    exact mem_biUnion.mpr ⟨s.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_sample_of_shatters h, rfl⟩⟩
  calc
    A.card ≤ A.shatterer.card := card_le_card_shatterer A
    _ ≤ _ := (card_le_card hsub).trans card_biUnion_le
    _ = ∑ k ∈ range (r + 1), S.card.choose k := by simp only [card_powersetCard]
    _ ≤ (S.card + 1) ^ r := by
      rw [add_pow]
      apply sum_le_sum
      intro k hk
      have hk' : 1 ≤ r.choose k := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))
      simpa only [one_pow, mul_one, Nat.cast_id] using
        (Nat.choose_le_pow S.card k).trans (Nat.le_mul_of_pos_right _ hk')
    _ = _ := by rw [add_comm]

end Linear



abbrev AffineRow (d : ℕ) := (Fin d → ℝ) × ℝ

variable {d : ℕ} {ι κ : Type*}


def straddleEval (f : AffineRow d) (x : Fin d → ℝ) : ℝ := dotProduct f.1 x + f.2





private def evalAtVertex (x : Fin d → ℝ) : AffineRow d →ₗ[ℝ] ℝ where
  toFun f := straddleEval f x
  map_add' f g := by simp [straddleEval, add_dotProduct]; ring
  map_smul' c f := by simp [straddleEval, smul_dotProduct, smul_eq_mul, mul_add]

@[simp] theorem straddleEval_neg (f : AffineRow d) (x : Fin d → ℝ) :
    straddleEval (-f) x = -straddleEval f x := map_neg (evalAtVertex x) f


def FormStraddles (f : AffineRow d) (v : κ → Fin d → ℝ) : Prop :=
  (∃ k, 0 < straddleEval f (v k)) ∧ ∃ l, straddleEval f (v l) < 0



def straddlerRange (F : ι × Bool → AffineRow d) (v : κ → Fin d → ℝ) : Set ι :=
  {i | ∃ b : Bool, FormStraddles (F (i, b)) v}

@[simp] theorem mem_straddlerRange {F : ι × Bool → AffineRow d} {v : κ → Fin d → ℝ} {i : ι} :
    i ∈ straddlerRange F v ↔ ∃ b : Bool,
      (∃ k, 0 < straddleEval (F (i, b)) (v k)) ∧ ∃ l, straddleEval (F (i, b)) (v l) < 0 := Iff.rfl


noncomputable def straddlerMask (F : ι × Bool → AffineRow d) (S : Finset ι)
    (v : κ → Fin d → ℝ) : Finset ι := by
  classical exact S.filter (· ∈ straddlerRange F v)

@[simp] theorem mem_straddlerMask {F : ι × Bool → AffineRow d} {S : Finset ι}
    {v : κ → Fin d → ℝ} {i : ι} : i ∈ straddlerMask F S v ↔ i ∈ S ∧ i ∈ straddlerRange F v := by
  classical simp only [straddlerMask, mem_filter]



noncomputable def straddlerTraces (q : ℕ) (F : ι × Bool → AffineRow d) (S : Finset ι) :
    Finset (Finset ι) := by
  classical exact S.powerset.filter fun T => ∃ v : Fin q → Fin d → ℝ, straddlerMask F S v = T

@[simp] theorem mem_straddlerTraces {q : ℕ} {F : ι × Bool → AffineRow d} {S T : Finset ι} :
    T ∈ straddlerTraces q F S ↔ ∃ v : Fin q → Fin d → ℝ, straddlerMask F S v = T := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2, ?_⟩
  rintro ⟨v, rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), v, rfl⟩



theorem card_straddlerTraces_le (q : ℕ) (F : ι × Bool → AffineRow d) (S : Finset ι) :
    (straddlerTraces q F S).card ≤ (1 + 4 * S.card) ^ ((d + 1) * q) := by
  classical
  let rows := (S ×ˢ (univ : Finset Bool)) ×ˢ (univ : Finset Bool)
  let a (j : (ι × Bool) × Bool) : AffineRow d := if j.2 then F j.1 else -(F j.1)
  let A := linearPosTraces a rows
  let codes := Fintype.piFinset fun _ : Fin q => A
  let decode (c : Fin q → Finset ((ι × Bool) × Bool)) := S.filter fun i => ∃ b : Bool,
    (∃ k, ((i, b), true) ∈ c k) ∧ ∃ l, ((i, b), false) ∈ c l
  have hcover : (straddlerTraces q F S).card ≤ codes.card := by
    apply card_le_card_of_surjOn decode
    intro T hT
    obtain ⟨v, rfl⟩ := mem_straddlerTraces.mp hT
    let c (k : Fin q) := linearPosMask a rows (evalAtVertex (v k))
    refine ⟨c, Fintype.mem_piFinset.mpr (fun k => mem_linearPosTraces.mpr ⟨evalAtVertex (v k), rfl⟩), ?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [decode, c, rows, a, evalAtVertex, hi]
  have hrows : rows.card = 4 * S.card := by simp [rows]; omega
  have hA : A.card ≤ (1 + 4 * S.card) ^ (d + 1) := by
    simpa only [A, hrows, AffineRow, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_self] using card_linearPosTraces_le a rows
  calc
    (straddlerTraces q F S).card ≤ codes.card := hcover
    _ = A.card ^ q := Fintype.card_piFinset_const A q
    _ ≤ ((1 + 4 * S.card) ^ (d + 1)) ^ q := Nat.pow_le_pow_left hA q
    _ = _ := (pow_mul ..).symm



theorem card_simplexStraddlerTraces_le (F : ι × Bool → AffineRow d) (S : Finset ι) :
    (straddlerTraces (d + 1) F S).card ≤ 4 ^ ((d + 1) ^ 2) * (1 + S.card) ^ ((d + 1) ^ 2) := by
  apply (card_straddlerTraces_le (d + 1) F S).trans
  rw [← sq, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _










end Erdos1083.DualSimplex10.Upstream.Cut20
