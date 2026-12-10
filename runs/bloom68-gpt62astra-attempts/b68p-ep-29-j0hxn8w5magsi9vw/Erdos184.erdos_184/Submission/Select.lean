import Submission.Rich
import Submission.SelectParams
import Submission.SelectGrowth

/-!
# A two-scale dense selector

`exists_dense_selection` extracts one seed-growth step, selected by its size ratio.
`DenseSelection` uses ambient finsets and the unoriented crossing count `EG184Rich.cut`
on disjoint shores. All thresholds, including those after depletion, are natural numbers.
-/

namespace EG184
open Finset EG184Rich
universe u
variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The two hosts and the interface to the sparse boundary split. The two cut
certificates are on the original graph, before any router edges have been used. -/
structure DenseSelection (G : SimpleGraph V) (A P : Finset V) (R : ℕ) : Prop where
  subset : A ⊆ P
  size : Fintype.card V ≤ A.card * (selectorEll (Fintype.card V))^32
  growth : P.card ≤ selectorK * A.card
  scale_min : (selectorEll (Fintype.card V))^64 ≤ R
  scale_ge_64 : 64 ≤ R
  scale_budget : R^10000 ≤ Fintype.card V
  inner : CutExpands G A (Fintype.card V / (16*R^2))
  outer : CutExpands G P (Fintype.card V / (16*R^64))
  boundary : ∀ [DecidableEq V], cut G A Pᶜ ≤ (Fintype.card V)^2 / R^32

/-- A general form of the layer estimate: use an arbitrary nondecreasing positive
scale sequence `r`. No expansion is compounded from one layer to the next. -/
theorem selectorLayer_expands (G : SimpleGraph V) (S : Finset V) (r : ℕ → ℕ)
    (hr : Monotone r) (hp : 0 < r 0) (hs : CutExpands G S (Fintype.card V / (2*r 0)))
    (hc : Fintype.card V / (2*r 0) ≤ S.card) (j : ℕ) (hj : 2*r j ≤ Fintype.card V) :
    CutExpands G (selectorLayer G S (fun i => Fintype.card V / r i) j)
      (Fintype.card V / (16*(r j)^2)) := by
  classical
  let n := Fintype.card V
  let h (i : ℕ) := n / r i
  let d := n / (2*r j)
  let L := selectorLayer G S h
  have hd : d ≤ n / (2*r 0) := Nat.div_le_div_left (Nat.mul_le_mul_left 2 (hr (Nat.zero_le j)))
    (by positivity)
  have hSL : S ⊆ L j := selectorLayer_mono G S h (Nat.zero_le j)
  have hth (i : ℕ) (hi : i+1 ≤ j) : 2*d ≤ h (i+1) := by
    apply (Nat.le_div_iff_mul_le (hp.trans_le (hr (Nat.zero_le _)))).mpr
    calc
      _ ≤ 2*d*r j := Nat.mul_le_mul_left _ (hr hi)
      _ = d*(2*r j) := by ring
      _ ≤ n := Nat.div_mul_le_self ..
  intro X Y hxy hU
  have hh := selectorLayer_cut G S h j d ((hd.trans hc).trans (card_le_card hSL)) (hs.mono hd)
    hth X Y hxy hU
  exact selector_round_cut (hp.trans_le (hr (Nat.zero_le _))) hj
    (hh.trans (Nat.mul_le_mul_right _ (card_le_univ (L j))))

/-- The score penalty of the initial integer cut scale fits the seed budget. -/
theorem selector_seed_penalty (n : ℕ) :
    2 * (n / (2 * selectorScale n 0)) * n.log2 * (selectorEll n)^32 ≤ n := by
  let E := selectorEll n
  have hE : 0 < E := Nat.succ_pos _
  have hden : n.log2 * E^32 ≤ selectorScale n 0 := calc
    _ ≤ E * E^32 := Nat.mul_le_mul_right _ (Nat.le_succ _)
    _ = E^33 := (pow_succ' ..).symm
    _ ≤ E^64 := Nat.pow_le_pow_right hE (by decide)
    _ = _ := (selectorScale_zero n).symm
  let d := n / (2 * selectorScale n 0)
  calc
    _ = d * (2 * (n.log2 * E^32)) := by change 2*d*n.log2*E^32 = _; ring
    _ ≤ d * (2 * selectorScale n 0) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hden)
    _ ≤ _ := Nat.div_mul_le_self ..

open scoped Classical in
/-- The missed admission test gives the boundary estimate with the exact divisor,
including its floor. -/
theorem selectorGrow_boundary_div [DecidableEq V] (G : SimpleGraph V) (A : Finset V) {r : ℕ} (hr : 0 < r) :
    cut G A (selectorGrow G A (Fintype.card V / r))ᶜ ≤ (Fintype.card V)^2 / r := by
  let n := Fintype.card V
  apply (Nat.le_div_iff_mul_le hr).mpr
  calc
    _ ≤ n * (n/r) * r := Nat.mul_le_mul_right _ (selectorGrow_boundary G A _)
    _ = n * (n/r*r) := Nat.mul_assoc ..
    _ ≤ n*n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ = n^2 := (pow_two _).symm

set_option exponentiation.threshold 10000 in
open scoped Classical in
/-- The dense selector. `2^64 ≤ ℓ` is an explicit sufficient large-order test;
in particular it holds for `n ≥ 2^(2^64)` by `selector_large_of_le`. -/
theorem exists_dense_selection (G : SimpleGraph V) [Fintype G.edgeSet]
    (hlarge : 2^64 ≤ selectorEll (Fintype.card V))
    (hdense : (Fintype.card V)^2 < G.edgeFinset.card * (selectorEll (Fintype.card V))^32) :
    ∃ (A P : Finset V) (R : ℕ), DenseSelection G A P R := by
  classical
  let n := Fintype.card V
  let E := selectorEll n
  let r := selectorScale n
  let h (i : ℕ) := n / r i
  have hn : 0 < n := by
    by_contra! hz
    have h0 : n = 0 := Nat.eq_zero_of_le_zero hz
    change 2^64 ≤ selectorEll n at hlarge
    norm_num [h0, selectorEll] at hlarge
  have he : 0 < E := Nat.succ_pos _
  obtain ⟨S,hS,hsize,hseed⟩ := exists_dense_scored_seed G hn hdense (selector_seed_penalty n)
  let L := selectorLayer G S h
  have hSL (j : ℕ) : S ⊆ L j := selectorLayer_mono G S h (Nat.zero_le j)
  have hden : E^32 ≤ 2*r 0 := calc
    _ ≤ E^64 := Nat.pow_le_pow_right he (by decide)
    _ = r 0 := (selectorScale_zero n).symm
    _ ≤ _ := by omega
  have hcard : n / (2*r 0) ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right (c := E^32) _ (by positivity)
    exact (Nat.mul_le_mul_left (n / (2*r 0)) hden).trans ((Nat.div_mul_le_self ..).trans hsize)
  obtain ⟨j,hgap,hcharge⟩ := exists_growth_gap (K := selectorK) (n := n) (by decide)
    (fun k => (L k).card) (fun k => card_le_univ (L k))
  have hpaid : selectorK^j * S.card ≤ n := hcharge.trans (card_le_univ _)
  have hj : selectorK^j ≤ E^32 := Nat.le_of_mul_le_mul_right
    ((hpaid.trans hsize).trans_eq (Nat.mul_comm ..)) (card_pos.mpr hS)
  have hbudget : (r j)^10000 ≤ n := selectorScale_budget hlarge hj
  have hmin : E^64 ≤ r j := (selectorScale_zero n).symm.le.trans (selectorScale_mono n (Nat.zero_le _))
  have h64 : 64 ≤ r j := calc
    _ ≤ 2^64 := by decide
    _ ≤ E := hlarge
    _ ≤ E^64 := Nat.le_pow (by decide)
    _ ≤ _ := hmin
  have hnext : r (j+1) = (r j)^32 := selectorScale_succ ..
  have hvalid : 2 * r (j+1) ≤ n := calc
    _ = 2 * (r j)^32 := by rw [hnext]
    _ ≤ r j * (r j)^32 := Nat.mul_le_mul_right _ (by omega)
    _ = (r j)^33 := (pow_succ' ..).symm
    _ ≤ (r j)^10000 := Nat.pow_le_pow_right (selectorScale_pos ..) (by decide : 33 ≤ 10000)
    _ ≤ n := hbudget
  have hstep := selectorScale_mono n (Nat.le_succ j)
  have expand := selectorLayer_expands G S r (selectorScale_mono n) (selectorScale_pos n 0) hseed hcard
  refine ⟨L j, L (j+1), r j, selectorLayer_mono G S h (Nat.le_succ j),
    hsize.trans (Nat.mul_le_mul_right _ (card_le_card (hSL j))), hgap, hmin, h64, hbudget,
    expand j ((Nat.mul_le_mul_left 2 hstep).trans hvalid), ?_, ?_⟩
  · simpa only [hnext, ← pow_mul] using expand (j+1) hvalid
  · intro inst
    rw [← hnext]
    exact selectorGrow_boundary_div G (L j) (selectorScale_pos n (j+1))

open scoped Classical in
/-- Uniform large-`n` form. The cutoff is independent of the graph and its vertex type. -/
theorem exists_dense_selection_cutoff :
    ∃ N : ℕ, ∀ {W : Type u} [Fintype W] (G : SimpleGraph W) [Fintype G.edgeSet],
    N ≤ Fintype.card W → (Fintype.card W)^2 < G.edgeFinset.card * (selectorEll (Fintype.card W))^32 →
      ∃ (A P : Finset W) (R : ℕ), DenseSelection G A P R := by
  have large (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, k ≤ selectorEll n :=
    ⟨2^k, fun _ h => selector_large_of_le h⟩
  obtain ⟨N,hN⟩ := large (2^64)
  refine ⟨N, ?_⟩
  intro W _ G _ hn hdense
  exact exists_dense_selection G (hN _ hn) hdense

section Retention
variable {G : SimpleGraph V} {A P : Finset V} {R : ℕ}

open scoped Classical in
theorem DenseSelection.boundary_mul [DecidableEq V] (s : DenseSelection G A P R) :
    cut G A Pᶜ * R^32 ≤ (Fintype.card V)^2 := Nat.mul_le_of_le_div _ _ _ s.boundary

open scoped Classical in
/-- For router edges supported on the inner host, charge the degree loss to
*inner* crossings of each outer cut. -/
theorem DenseSelection.cut_retained [DecidableEq V] (s : DenseSelection G A P R)
    (T : SimpleGraph V) [decT : DecidableRel T.Adj] (hT : T ≤ G)
    (hsupp : ∀ {x y}, T.Adj x y → x ∈ A) {d : ℕ} (hdeg : ∀ x, (univ.filter (T.Adj x)).card ≤ d)
    (hcap : 8*d ≤ Fintype.card V / (16*R^2)) (X Y : Finset V) (hxy : Disjoint X Y) (hU : X ∪ Y = P) :
    7 * cut G X Y ≤ 8 * cut (G \ T) X Y := by
  classical
  have hdeg' (x : V) (i : DecidablePred (T.Adj x)) : (@filter _ (T.Adj x) i univ).card ≤ d := by
    rw [Subsingleton.elim i (decT x)]
    exact hdeg x
  apply EG184Rich.cut_retention G T hT A X Y d hsupp (fun x => hdeg' x _)
  apply (s.inner.mono hcap).partition _ _ (hxy.mono inter_subset_left inter_subset_left)
  rw [← union_inter_distrib_right, hU, inter_eq_right.mpr s.subset]

open scoped Classical in
/-- The retained host expands at a natural threshold half the unrounded outer scale. -/
theorem DenseSelection.retained (s : DenseSelection G A P R)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T ≤ G)
    (hsupp : ∀ {x y}, T.Adj x y → x ∈ A) {d : ℕ} (hdeg : ∀ x, (univ.filter (T.Adj x)).card ≤ d)
    (hcap : 8*d ≤ Fintype.card V / (16*R^2)) :
    CutExpands (G \ T) P (Fintype.card V / (32*R^64)) := by
  intro X Y hxy hU
  let n := Fintype.card V
  have hfloor : 2*(n/(32*R^64)) ≤ n/(16*R^64) := by
    rw [← show 16*R^64*2 = 32*R^64 by ring, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have h1 := (Nat.mul_le_mul_right (min X.card Y.card) hfloor).trans (s.outer X Y hxy hU)
  rw [Nat.mul_assoc] at h1
  have h2 := s.cut_retained T hT hsupp hdeg hcap X Y hxy hU
  change n/(32*R^64) * min X.card Y.card ≤ _
  omega

open scoped Classical in
/-- Integer form of `exp((G−T)[P]) ≥ n^(19/20)`, hence also `≥ |P|^(19/20)`. -/
theorem DenseSelection.retained_exponent (s : DenseSelection G A P R)
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T ≤ G)
    (hsupp : ∀ {x y}, T.Adj x y → x ∈ A) {d : ℕ} (hdeg : ∀ x, (univ.filter (T.Adj x)).card ≤ d)
    (hcap : 8*d ≤ Fintype.card V / (16*R^2)) :
    ∃ w : ℕ, (Fintype.card V)^19 ≤ w^20 ∧ CutExpands (G \ T) P w :=
  ⟨_, selector_retained_power s.scale_ge_64 s.scale_budget, s.retained T hT hsupp hdeg hcap⟩

end Retention
end EG184
