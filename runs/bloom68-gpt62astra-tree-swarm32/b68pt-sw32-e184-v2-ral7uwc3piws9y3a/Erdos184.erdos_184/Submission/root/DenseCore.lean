import FormalConjecturesUtil

/-! ## Relative-degree core extraction -/

open Finset SimpleGraph
open scoped Classical

namespace EGReduction

variable {V : Type*}

/-- Number of neighbors in the finite set `P`; the ambient vertex type need not be finite. -/
noncomputable def degWithin (G : SimpleGraph V) (P : Finset V) (v : V) : ℕ :=
  (P.filter (G.Adj v)).card

private noncomputable def coreMass (G : SimpleGraph V) (P : Finset V) := ∑ v ∈ P, degWithin G P v

private lemma coreMassErase (G : SimpleGraph V) (P : Finset V) {v : V} (hv : v ∈ P) :
    coreMass G P = coreMass G (P.erase v) + 2 * degWithin G P v := by
  classical
  let Q := P.erase v
  have hins : insert v Q = P := Finset.insert_erase hv
  have hvQ : v ∉ Q := by simp [Q]
  have step x : degWithin G P x = degWithin G Q x + if G.Adj v x then 1 else 0 := by
    rw [← hins]
    by_cases hh : G.Adj v x <;> simp [degWithin, Finset.filter_insert, G.adj_comm x, hh, hvQ]
  have hself : degWithin G Q v = degWithin G P v := by simpa using (step v).symm
  change coreMass G P = coreMass G Q + 2 * degWithin G P v
  calc
    coreMass G P = degWithin G P v + ∑ w ∈ Q, degWithin G P w := by
      unfold coreMass
      rw [← Finset.add_sum_erase P _ hv]
    _ = degWithin G P v + ((∑ w ∈ Q, degWithin G Q w) + ∑ w ∈ Q, if G.Adj v w then 1 else 0) := by
      conv_lhs => rhs; rw [Finset.sum_congr rfl (fun w _ ↦ step w)]
      rw [Finset.sum_add_distrib]
    _ = coreMass G Q + 2 * degWithin G P v := by
      rw [← Finset.card_filter]
      change _ + (coreMass G Q + degWithin G Q v) = _
      rw [hself]
      omega

private lemma peelAux (G : SimpleGraph V) (l : ℕ) (P : Finset V) :
    ∃ K ⊆ P, (∀ v ∈ K, l ≤ degWithin G K v) ∧ coreMass G P ≤ coreMass G K + 2*l*P.card := by
  classical
  induction P using Finset.strongInduction with
  | H P ih =>
    by_cases hall : ∀ v ∈ P, l ≤ degWithin G P v
    · exact ⟨P, Finset.Subset.rfl, hall, Nat.le_add_right ..⟩
    push Not at hall
    obtain ⟨v, hv, hsmall⟩ := hall
    obtain ⟨K, hK, hmin, hb⟩ := ih (P.erase v) (Finset.erase_ssubset hv)
    refine ⟨K, hK.trans (Finset.erase_subset ..), hmin, ?_⟩
    rw [coreMassErase G P hv, ← Finset.card_erase_add_one hv, Nat.mul_add, Nat.mul_one]
    omega

/-- If many vertices of `P` have large relative degree, some induced core of min degree `l`
retains at least half of those vertices. -/
theorem denseCore (G : SimpleGraph V) (P S : Finset V) (hS : S ⊆ P) (d l : ℕ)
    (hd : 0 < d) (hhigh : ∀ v ∈ S, d ≤ degWithin G P v) (hscale : 4 * l * P.card ≤ d * S.card) :
    ∃ K ⊆ P, (∀ v ∈ K, l ≤ degWithin G K v) ∧ S.card ≤ 2 * (S ∩ K).card := by
  classical
  obtain ⟨K, hKP, hmin, hm⟩ := peelAux G l P
  refine ⟨K, hKP, hmin, ?_⟩
  have hmono x : degWithin G K x ≤ degWithin G P x :=
    Finset.card_le_card (Finset.filter_subset_filter (G.Adj x) hKP)
  have hsum1 : (S \ K).card * d ≤ ∑ v ∈ S \ K, degWithin G P v := by
    simpa using Finset.sum_le_sum (s := S \ K) (f := fun _ ↦ d) (g := degWithin G P)
      (fun i hi ↦ hhigh i (Finset.mem_sdiff.mp hi).1)
  have hsum2 : coreMass G K ≤ ∑ v ∈ K, degWithin G P v := Finset.sum_le_sum (fun x _ ↦ hmono x)
  have hunion : (S \ K) ∪ K ⊆ P := Finset.union_subset (Finset.sdiff_subset.trans hS) hKP
  have hle := add_le_add hsum1 hsum2
  have dis : Disjoint (S \ K) K := Finset.disjoint_left.mpr (fun _ h ↦ (Finset.mem_sdiff.mp h).2)
  rw [← Finset.sum_union dis] at hle
  have hdiff : (S \ K).card * d ≤ 2*l*P.card := by
    have hh := hle.trans (Finset.sum_le_sum_of_subset hunion)
    change _ ≤ coreMass G P at hh
    omega
  have hdiff' : (2 * (S \ K).card) * d ≤ S.card * d := by nlinarith
  have hle := Nat.le_of_mul_le_mul_right hdiff' hd
  have hplus := Finset.card_sdiff_add_card_inter S K
  omega

end EGReduction
