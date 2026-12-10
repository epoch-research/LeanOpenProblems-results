import Submission.Upper.Anchored.Local

/-! # Counting clean long paths by minimally nongood segments -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571Proof.Anchored
open Paths

variable {V W : Type*} [Fintype V] [Fintype W] {J : SimpleGraph V}
    {c : J.Coloring (Fin 2)} {G : SimpleGraph W}

noncomputable def badPaths (f : ℕ → ℕ) (ell : ℕ) : Finset (Path G ell) :=
  Finset.univ.filter fun p => Admissible f p ∧ ¬Good f ell p

noncomputable def cleanPaths (f : ℕ → ℕ) (m k : ℕ) : Finset (Path G k) :=
  Finset.univ.filter (Clean f m)

/-- Segment positions at the lengths relevant to cleanliness. -/
abbrev BadIndex (k m : ℕ) := {ab : Fin (k + 1) × Fin (m + 1) // 2 ≤ ab.2.val ∧ ab.1.val + ab.2.val ≤ k}

variable [DecidableRel G.Adj]

/-- Sum the local count over the prescribed second vertex. -/
theorem global_bad_count {m L ell Δ : ℕ} (he : 2 ≤ ell) (hem : ell ≤ m)
    (hL : 0 < L)
    (hLlift : patternSize J c m + Fintype.card (OrientedEdge J c) * m < L)
    (hLtree : m * (treeSize (branching J c m) m + clusterSize J c m + 2) < L ^ 2)
    (hΔ : ∀ w, G.degree w ≤ Δ) (hd : localCutoff J c m L ≤ G.minDegree)
    (hfree : (Bm J c m).Free G) :
    L * (badPaths (G := G) (threshold L (thresholdExponent J c m)) ell).card ≤
      2 * Fintype.card W * Δ ^ ell := by
  let f := threshold L (thresholdExponent J c m)
  have hcard : (badPaths (G := G) f ell).card =
      ∑ v : W, (badAt (G := G) f ell (by omega) v).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Path G ell => p ⟨1, by omega⟩)
      (s := badPaths (G := G) f ell) (t := (Finset.univ : Finset W))
      (fun p _ => Finset.mem_univ (p ⟨1, by omega⟩))]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ext p
    simp only [badPaths, badAt, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  change L * (badPaths (G := G) f ell).card ≤ _
  rw [hcard, Finset.mul_sum]
  calc
    _ ≤ ∑ _v : W, 2 * Δ ^ ell := by
      apply Finset.sum_le_sum
      intro v _
      have hh := local_bad_count he hem hL hLlift hLtree hΔ hd hfree v
      have hLF := threshold_ge L (thresholdExponent J c m) (ell - 1)
      have ht : L * (badAt (G := G) f ell (by omega) v).card ≤
          (badAt (G := G) f ell (by omega) v).card * f (ell - 1) := by
        simpa only [Nat.mul_comm] using
          Nat.mul_le_mul_right (badAt (G := G) f ell (by omega) v).card hLF
      exact ht.trans hh
    _ = _ := by simp; ring

/-- Union-bound constant; no attempt is made to optimize the number of indices. -/
def badConstant (m k : ℕ) : ℕ := 2 * (k + 1) * (m + 1)

/-- Each nonclean path contains a minimally nongood admissible segment. The
extension factor is the full two-sided `Δ^(k-ell)` bound. -/
theorem nonclean_count {m L k Δ : ℕ}
    (hL : 0 < L)
    (hLlift : patternSize J c m + Fintype.card (OrientedEdge J c) * m < L)
    (hLtree : m * (treeSize (branching J c m) m + clusterSize J c m + 2) < L ^ 2)
    (hΔ : ∀ w, G.degree w ≤ Δ) (hd : localCutoff J c m L ≤ G.minDegree)
    (hfree : (Bm J c m).Free G) :
    L * (Finset.univ.filter fun p : Path G k =>
      ¬Clean (threshold L (thresholdExponent J c m)) m p).card ≤
      badConstant m k * Fintype.card W * Δ ^ k := by
  let f := threshold L (thresholdExponent J c m)
  let B : Finset (Path G k) := Finset.univ.filter fun p => ¬Clean f m p
  let E : BadIndex k m → Finset (Path G k) := fun ab =>
    Finset.univ.filter fun p => p.segment ab.val.1.val ab.val.2.val ab.property.2 ∈ badPaths f ab.val.2.val
  have hcover : B ⊆ Finset.univ.biUnion E := by
    intro p hp
    obtain ⟨a, b, hab, hb, hbm, hadm, hbad⟩ := not_clean_has_bad_segment f m p (Finset.mem_filter.mp hp).2
    apply Finset.mem_biUnion.mpr
    let ab : BadIndex k m := ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), hb, hab⟩
    exact ⟨ab, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadm, hbad⟩⟩⟩
  have hE (ab : BadIndex k m) : L * (E ab).card ≤ 2 * Fintype.card W * Δ ^ k := by
    have hglobal := global_bad_count ab.property.1 (by have := ab.val.2.isLt; omega)
      hL hLlift hLtree hΔ hd hfree
    have hcount := card_extensions_finset_le hΔ ab.val.1.val ab.val.2.val ab.property.2
      (badPaths (G := G) f ab.val.2.val)
    calc
      L * (E ab).card ≤ L * ((badPaths (G := G) f ab.val.2.val).card * Δ ^ (k - ab.val.2.val)) :=
        Nat.mul_le_mul_left L hcount
      _ ≤ (2 * Fintype.card W * Δ ^ ab.val.2.val) * Δ ^ (k - ab.val.2.val) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (Δ ^ (k - ab.val.2.val)) hglobal
      _ = _ := by
        rw [Nat.mul_assoc (2 * Fintype.card W), ← pow_add,
          Nat.add_sub_of_le (show ab.val.2.val ≤ k by have := ab.property.2; omega)]
  have hindices : Fintype.card (BadIndex k m) ≤ (k + 1) * (m + 1) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_subtype_le (fun ab : Fin (k + 1) × Fin (m + 1) => 2 ≤ ab.2.val ∧ ab.1.val + ab.2.val ≤ k)
  calc
    L * B.card ≤ L * (Finset.univ.biUnion E).card := Nat.mul_le_mul_left _ (Finset.card_le_card hcover)
    _ ≤ L * ∑ ab : BadIndex k m, (E ab).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ ab : BadIndex k m, L * (E ab).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _ab : BadIndex k m, 2 * Fintype.card W * Δ ^ k := Finset.sum_le_sum fun ab _ => hE ab
    _ = Fintype.card (BadIndex k m) * (2 * Fintype.card W * Δ ^ k) := by simp
    _ ≤ ((k + 1) * (m + 1)) * (2 * Fintype.card W * Δ ^ k) := Nat.mul_le_mul_right _ hindices
    _ = badConstant m k * Fintype.card W * Δ ^ k := by unfold badConstant; ring

/-- At least a fixed fraction of `n d^(m+2)` long paths are clean. The coarse
`d/2` greedy-growth estimate keeps this entirely in natural-number arithmetic.
This uniform statement also includes `m=1`, when there are no bad lengths. -/
theorem clean_count {m L K : ℕ} (hK : 1 ≤ K)
    (hL : 0 < L)
    (hLlift : patternSize J c m + Fintype.card (OrientedEdge J c) * m < L)
    (hLtree : m * (treeSize (branching J c m) m + clusterSize J c m + 2) < L ^ 2)
    (hLclean : 2 ^ (m + 3) * badConstant m (m + 2) * K ^ (m + 2) ≤ L)
    (hd : localCutoff J c m L ≤ G.minDegree) (hdlarge : 2 * (m + 2) ≤ G.minDegree)
    (hreg : G.maxDegree ≤ K * G.minDegree) (hfree : (Bm J c m).Free G) :
    Fintype.card W * G.minDegree ^ (m + 2) ≤
      2 ^ (m + 3) * (cleanPaths (G := G) (threshold L (thresholdExponent J c m)) m (m + 2)).card := by
  let k := m + 2
  let d := G.minDegree
  let n := Fintype.card W
  let f := threshold L (thresholdExponent J c m)
  let B : Finset (Path G k) := Finset.univ.filter fun p => ¬Clean f m p
  let C := cleanPaths (G := G) f m k
  have hbad := nonclean_count (k := k) hL hLlift hLtree G.degree_le_maxDegree hd hfree
  have hmax : G.maxDegree ^ k ≤ K ^ k * d ^ k := by
    simpa only [mul_pow] using Nat.pow_le_pow_left hreg k
  have hbad' : L * B.card ≤ badConstant m k * n * (K ^ k * d ^ k) :=
    hbad.trans (Nat.mul_le_mul_left _ hmax)
  have hcoef : 0 < badConstant m k * K ^ k := by dsimp [badConstant]; positivity
  have htwobad : 2 ^ (k + 1) * B.card ≤ n * d ^ k := by
    apply (Nat.mul_le_mul_left_iff hcoef).mp
    have hh := (Nat.mul_le_mul_right B.card hLclean).trans hbad'
    convert hh using 1 <;> first | rfl | (dsimp only [k]; ring)
  have hcount : n * (d - k) ^ k ≤ Fintype.card (Path G k) := card_path_ge_of_minDegree le_rfl k
  have hd2 : d ≤ 2 * (d - k) := by dsimp only [d, k]; omega
  have hpow : d ^ k ≤ 2 ^ k * (d - k) ^ k := by simpa only [mul_pow] using Nat.pow_le_pow_left hd2 k
  have hpartition : C.card + B.card = Fintype.card (Path G k) := by
    simpa only [C, B, cleanPaths, Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Path G k))) (Clean f m)
  have htotal : n * d ^ k ≤ 2 ^ k * (C.card + B.card) := by
    calc
      _ ≤ n * (2 ^ k * (d - k) ^ k) := Nat.mul_le_mul_left n hpow
      _ ≤ 2 ^ k * Fintype.card (Path G k) := by
        simpa only [Nat.mul_left_comm] using Nat.mul_le_mul_left (2 ^ k) hcount
      _ = _ := by rw [hpartition]
  have hh : n * d ^ k ≤ 2 ^ (k + 1) * C.card := by
    rw [show 2 ^ (k + 1) = 2 ^ k * 2 from pow_succ 2 k] at htwobad ⊢
    nlinarith only [htotal, htwobad]
  exact hh

end Erdos571Proof.Anchored
