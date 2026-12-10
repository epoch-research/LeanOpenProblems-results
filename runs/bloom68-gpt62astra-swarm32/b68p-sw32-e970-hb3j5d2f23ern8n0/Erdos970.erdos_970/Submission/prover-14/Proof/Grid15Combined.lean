import Submission.Proof.Grid15Catalog
import Submission.Proof.Grid15Collisions
import Submission.Proof.Grid15Rank
import Submission.Proof.Grid15Sample
import Submission.Proof.Grid15Shift

/-! # Correlation decoding on true Cartesian cofactor rows

Finite version, with explicit constants and completely honest descriptor dependence.
The complete catalog constructor will range over the tags and use `gridWord`.
The cofactor-grid sample uses different primes on a single axis but not necessarily
between axes. Tuples may be discarded by any deterministic signed numerical mask.
-/

namespace Grid15

open Finset
noncomputable section
variable {ι : Type*}

def honestGraph (G : ι → Finset ℕ) (x : ℤ) (i : ι) : Finset (ℕ × ℕ) :=
  sampleGraph (G i) fun p ↦ (x : ZMod p.val).val

@[simp] theorem axes_honest (G : ι → Finset ℕ) (x : ℤ) :
    residueAxes (honestGraph G x) = G := by
  funext i
  ext p
  simp [honestGraph, mem_sampleGraph]

theorem honestGraph_stored {j : ℕ} (hj : 0 < j) (G : ι → Finset ℕ) (x : ℤ)
    (hp : ∀ i p, p ∈ G i → 0 < p) : Stored j (x : ZMod j).val (honestGraph G x) x := by
  apply stored_of_vals hj rfl
  rintro i ⟨p,a⟩ ha
  obtain ⟨hm,eq⟩ := mem_sampleGraph.mp ha
  exact ⟨hp i p hm, eq.symm⟩

variable [Fintype ι] [DecidableEq ι]

/-- One word in the label-independent catalog. Numeric inputs (`j`,`M`,`w`) come
from the dyadic box/tag; `u` and `D` are stored residues. No access to the actual shift. -/
def gridWord (j M u rank : ℕ) (w : ℕ → (ι → ℕ) → ℝ) (D : ι → Finset (ℕ × ℕ))
    (s : ℕ) : ZMod s := if h : s = 0 then 0 else
  haveI : NeZero s := ⟨h⟩
  labelAtRank (shiftScore (residueAxes D) j M s (w s) (Grid15.repr j u D)) rank

theorem gridWord_eq {s : ℕ} [NeZero s] (j M u rank : ℕ) (w : ℕ → (ι → ℕ) → ℝ)
    (D : ι → Finset (ℕ × ℕ)) : gridWord j M u rank w D s =
      labelAtRank (shiftScore (residueAxes D) j M s (w s) (Grid15.repr j u D)) rank := by
  rw [gridWord, dif_neg (NeZero.ne s)]

/-- Obtain a sample preserving centered signed discrepancy in the true columns.
No simultaneous approximation at the (possibly tiny) bias `b` is used. -/
theorem sample_signal (S : Finset ℕ) (A : ι → Finset ℕ) (j M K : ℕ) (x : ℤ)
    (w : ℕ → (ι → ℕ) → ℝ) {b : ℝ} (hK : 0 < K) (hK' : ∀ i, K ≤ (A i).card)
    (hb : b * S.card * (∏ i, ((A i).card : ℝ)) ≤
      ∑ s ∈ S, ∑ t ∈ Fintype.piFinset A, w s t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ) / s)) :
    ∃ G : ι → Finset ℕ, (∀ i, G i ⊆ A i) ∧ (∀ i, (G i).card = K) ∧
      b * S.card * (K : ℝ)^Fintype.card ι ≤ ∑ s ∈ S, ∑ t ∈ Fintype.piFinset G, w s t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ) / s) := by
  classical
  let e (s : ℕ) (t : ι → ℕ) := w s t * ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s)
  obtain ⟨G,hsub,hcard,hgain⟩ := exists_grid_sample A K hK hK' (fun t ↦ ∑ s ∈ S, e s t)
  refine ⟨G, hsub, hcard, ?_⟩
  rw [sum_comm] at hb ⊢
  have hA : 0 < (∏ i, ((A i).card : ℝ)) := prod_pos fun i _ ↦ Nat.cast_pos.mpr (hK.trans_le (hK' i))
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hK) _)).mp (((le_div_iff₀ hA).mpr hb).trans hgain)

/- Bound the sum of all direction collisions across the sampled cofactor rows. -/
theorem sample_collisions (S : Finset ℕ) (hS : ∀ s∈S, s.Prime) (G : ι → Finset ℕ)
    (hp : ∀ i p, p∈G i → p.Prime) {j N : ℕ} (hj : 0 < j)
    (hN : ∀ t ∈ Fintype.piFinset G, shiftStep j t ≤ N) :
    let I := Fintype.piFinset G
    let H : ℝ := Nat.log 2 (2 * N)
    (∑ s∈S, ∑ t : I, ∑ t' : I,
        if shiftStep j t.val % s = shiftStep j t'.val % s then (1:ℝ) else 0) ≤
      (I.card : ℝ)^2 * H + S.card * (I.card : ℝ) * H^Fintype.card ι := by
  dsimp only
  classical
  let I := Fintype.piFinset G
  have hh (n : ℕ) : (univ.filter (fun t : I => shiftStep j t.val = n)).card ≤ Nat.log 2 (2*N) ^ Fintype.card ι := by
    have h := prime_finset_grid_multiplicity G hp hj hN n
    refine le_trans (card_le_card_of_injOn Subtype.val (fun t ht ↦ mem_filter.mpr ⟨t.prop, (mem_filter.mp ht).2⟩) (fun _ _ _ _ he ↦ Subtype.ext he)) h
  simpa only [Fintype.card_coe, Nat.cast_pow] using grid_collision_bound_real S hS
    (fun t : I ↦ shiftStep j t.val) (fun t ↦ hN t t.2) hh

/-- Explicit second-moment bound for a sample box. The unbiased trial-score
function can be formed from ANY shift (subsequently, the descriptor's lift).
Prime coprimality is only required on nonzero-weight cells. -/
theorem box_score_energy (S : Finset ℕ) (G : ι → Finset ℕ) {j N M Q : ℕ} (y : ℤ)
    (hS : ∀ s∈S, s.Prime) (hsQ : ∀ s∈S, s ≤ Q) (hj : 0 < j)
    (hG : ∀ i p, p ∈ G i → p.Prime) (hN : ∀ t∈Fintype.piFinset G, shiftStep j t ≤ N)
    (w : ℕ → (ι → ℕ) → ℝ) (hw : ∀ s∈S, ∀ t∈Fintype.piFinset G, |w s t| ≤ 1)
    (hcop : ∀ s∈S, ∀ t∈Fintype.piFinset G, w s t ≠ 0 → s.Coprime (shiftStep j t)) :
    letI : (s : S) → NeZero s.val := fun s => ⟨(hS s s.prop).ne_zero⟩
    let I := Fintype.piFinset G
    let H : ℝ := Nat.log 2 (2 * N)
    (∑ s : S, ∑ a : ZMod s.val, shiftScore G j M s.val (w s.val) y a ^ 2) ≤
      Q * (1 + Real.log Q)^2 * ((I.card : ℝ)^2 * H + S.card * (I.card : ℝ) * H^Fintype.card ι) := by
  let : (s : S) → NeZero s.val := fun s ↦ ⟨(hS s s.prop).ne_zero⟩
  let I := Fintype.piFinset G
  let c (s : ℕ) := ∑ t : I, ∑ t' : I, if shiftStep j t.val % s = shiftStep j t'.val % s then (1:ℝ) else 0
  change (∑ s : S, ∑ a : ZMod s.val, shiftScore G j M s.val (w s.val) y a ^ 2) ≤ _
  calc
    _ ≤ ∑ s : S, ((Q : ℝ) * (1 + Real.log Q)^2) * c s := by
      apply sum_le_sum; intro s _
      have : Fact s.val.Prime := ⟨hS s s.prop⟩
      have hh := grid_score_energy s.val (fun t : I ↦ shiftStep j t.val)
        (fun t : I ↦ (rowStart (shiftStep j t.val) y : ZMod s.val))
        (fun t : I ↦ rowLength (shiftStep j t.val) y M) (fun t : I ↦ w s.val t.val)
        (fun t ↦ hw _ s.prop t.val t.prop) (fun t ht ↦ by
          by_contra hn
          exact (hS _ s.prop).coprime_iff_not_dvd.mp (hcop _ s.prop t.val t.prop hn) ht)
      apply hh.trans
      change ((s.val : ℝ) * (1+Real.log s.val)^2) * c s.val ≤ _
      have hsq : (s.val:ℝ) ≤ Q := Nat.cast_le.mpr (hsQ _ s.prop)
      have hc : 0 ≤ c s.val := by dsimp [c]; positivity
      gcongr
      exact Nat.cast_pos.mpr (hS _ s.prop).pos
    _ = ((Q:ℝ)*(1+Real.log Q)^2) * ∑ s∈S, c s := by rw [←mul_sum, sum_coe_sort]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sample_collisions S hS G hG hj hN) (by positivity)

/-- `w` and `G` frozen. Extract one rank with a certified number of agreements
using a word computed only from stored cofactor residue and sampled prime residues. -/
theorem frozen_agreement (S : Finset ℕ) (G : ι → Finset ℕ) {j u N M Q : ℕ}
    (D : ι → Finset (ℕ × ℕ)) (hDG : residueAxes D = G) (x : ℤ) (hx : Stored j u D x)
    (hS : ∀ s∈S, s.Prime) (hsQ : ∀ s∈S, s ≤ Q) (hQ : 1 ≤ Q) (hj : 0 < j)
    (hG : ∀ i p, p ∈ G i → p.Prime) (hN : ∀ t∈Fintype.piFinset G, shiftStep j t ≤ N)
    (w : ℕ → (ι → ℕ) → ℝ) (hw : ∀ s∈S, ∀ t∈Fintype.piFinset G, |w s t| ≤ 1)
    (hv : ∀ s∈S, ∀ t∈Fintype.piFinset G, w s t ≠ 0 → ValidTuple j t ∧ s.Coprime (shiftStep j t))
    {b : ℝ} (hpos : 0 ≤ b)
    (hsig : (b * S.card * (Fintype.piFinset G).card) ≤
      ∑ s ∈ S, ∑ t ∈ Fintype.piFinset G, w s t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ) / s)) :
    let I := Fintype.piFinset G
    let H : ℝ := Nat.log 2 (2*N)
    ∃ rank ∈ Icc 1 Q,
     (b * S.card * I.card)^2 ≤
        (Q * (1 + Real.log Q)^2 * ((I.card : ℝ)^2 * H + S.card * (I.card : ℝ) * H^Fintype.card ι)) *
        (((S.filter fun s ↦ gridWord j M u rank w D s = -(x : ZMod s)).card : ℝ) * (1 + Real.log Q)) := by
  subst G
  dsimp only
  let : (s : S) → NeZero s.val := fun s ↦ ⟨(hS s s.prop).ne_zero⟩
  let G := residueAxes D
  let Z (s : S) := shiftScore G j M s.val (w s.val) (Grid15.repr j u D)
  let label (s : S) := -(x : ZMod s.val)
  obtain ⟨j₀, hj₀, hj₀'⟩ := exists_correlated_rank (A := fun s : S ↦ ZMod s.val) univ Z label hQ (fun s _ ↦ by
      simpa only [ZMod.card] using hsQ s.val s.prop)
  refine ⟨j₀,hj₀,?_⟩
  have hag : agreements univ Z label j₀ = (S.filter fun s ↦ gridWord j M u j₀ w D s = -(x : ZMod s)).card := by
    classical
    rw [agreements, card_filter, card_filter]
    calc
      _ = ∑ s : S, if gridWord j M u j₀ w D s.val = -(x : ZMod s.val) then 1 else 0 := by
        apply sum_congr rfl; intro s _; rw [gridWord_eq]; dsimp only [Z, label, G]; congr 1
      _ = _ := by
        convert (sum_coe_sort S (fun i ↦ if gridWord j M u j₀ w D i = -(x : ZMod i) then 1 else (0:ℕ))) using 1
  have he := box_score_energy (M := M) S G (Grid15.repr j u D) hS hsQ hj hG hN w hw
    (fun s hs t ht hn ↦ (hv s hs t ht hn).2)
  have hsum : (b * S.card * (Fintype.piFinset G).card) ≤ ∑ s : S, Z s (label s) := by
    apply hsig.trans_eq
    rw [← sum_coe_sort S]
    apply sum_congr rfl; intro s _
    exact (shiftScore_repr_true M s.val (w s.val) hj hx (hv s.val s.prop)).symm
  rw [hag] at hj₀'
  exact (pow_le_pow_left₀ (by positivity) hsum 2).trans (hj₀'.trans
    (mul_le_mul_of_nonneg_right he (by positivity)))

/-- Full finite centered-box decoder. Each output word is determined by j mod-data,
a common rank, K sampled pairs on each axis, and the numeric (label-free) mask.
This conclusion is uniform in signed weights including arbitrary numeric cutoffs. -/
theorem select_word (S : Finset ℕ) (A : ι → Finset ℕ) (j M K Q N : ℕ) (x : ℤ)
    (hS : ∀ s∈S, s.Prime) (hsQ : ∀ s∈S, s ≤ Q) (hQ : 1 ≤ Q) (hj : 0 < j)
    (hp : ∀ i p, p ∈ A i → p.Prime) (hN : ∀ t∈Fintype.piFinset A, shiftStep j t ≤ N)
    (w : ℕ → (ι → ℕ) → ℝ) (hw : ∀ s∈S, ∀ t∈Fintype.piFinset A, |w s t| ≤ 1)
    (hv : ∀ s∈S, ∀ t∈Fintype.piFinset A, w s t ≠ 0 → ValidTuple j t ∧ s.Coprime (shiftStep j t))
    (hK : 0 < K) (hK' : ∀ i, K ≤ (A i).card) (hsize : S.card ≤ K^Fintype.card ι)
    {b : ℝ} (hb : 0 ≤ b) (hsig : b * S.card * (∏ i, ((A i).card : ℝ)) ≤
      ∑ s ∈ S, ∑ t ∈ Fintype.piFinset A, w s t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ) / s)) :
    ∃ G : ι → Finset ℕ, (∀ i, G i ⊆ A i) ∧ (∀ i, (G i).card = K) ∧ ∃ rank ∈ Icc 1 Q,
      let H : ℝ := Nat.log 2 (2*N)
      let D := honestGraph G x
      (b * S.card)^2 ≤ ↑(S.filter fun s ↦ gridWord j M (x : ZMod j).val rank w D s = -(x : ZMod s)).card *
         (Q * (1 + Real.log Q)^3 * (H+H^Fintype.card ι)) := by
  obtain ⟨G,hG,hc,hs⟩ := sample_signal S A j M K x w hK hK' hsig
  let I := Fintype.piFinset G
  have hI : I.card = K^Fintype.card ι := by simp [I, hc]
  have hsub : I ⊆ Fintype.piFinset A := fun t ht ↦ Fintype.mem_piFinset.mpr (fun i ↦ hG i (Fintype.mem_piFinset.mp ht i))
  let D := honestGraph G x
  have hp' i p (hq : p ∈ G i) := hp i p (hG i hq)
  have hD : Stored j (x : ZMod j).val D x := honestGraph_stored hj G x fun i p hq ↦ (hp' i p hq).pos
  have hsig' : b * S.card * ↑I.card ≤ _ := (show (I.card:ℝ) = (K:ℝ)^Fintype.card ι by exact_mod_cast hI) ▸ hs
  obtain ⟨j₀,hj₀,he⟩ := frozen_agreement (M := M) S G D (axes_honest G x) x hD hS hsQ hQ hj hp'
      (fun t ht ↦ hN t (hsub ht)) w (fun s h t ht ↦ hw s h t (hsub ht)) (fun s h t ht ↦ hv s h t (hsub ht)) hb hsig'
  refine ⟨G,hG,hc,j₀,hj₀,?_⟩
  let H : ℝ := Nat.log 2 (2*N)
  let good : ℝ := (S.filter fun s ↦ gridWord j M (x : ZMod j).val j₀ w D s = -(x : ZMod s)).card
  have hIpos : 0 < (I.card:ℝ) := Nat.cast_pos.mpr (hI ▸ pow_pos hK _)
  have hsI : (S.card:ℝ) ≤ I.card := Nat.cast_le.mpr (hI ▸ hsize)
  change (b * S.card)^2 ≤ good * (Q * (1+Real.log Q)^3 * (H+H^Fintype.card ι))
  apply le_of_mul_le_mul_right (a := (I.card:ℝ)^2) _ (sq_pos_of_pos hIpos)
  calc
    _ = (b * S.card * (I.card:ℝ))^2 := (mul_pow ..).symm
    _ ≤ _ := he
    _ ≤ (Q * (1 + Real.log Q)^2 * ((I.card : ℝ)^2 * H + (I.card : ℝ) * (I.card : ℝ) * H^Fintype.card ι)) *
        (good * (1 + Real.log Q)) := by
          gcongr
    _ = _ := by ring

end
end Grid15
