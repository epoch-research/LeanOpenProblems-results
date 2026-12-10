import Submission.PrepCore
import Submission.SplitBatch
import Submission.TrimPorts

/-! # Preprocessing the monochromatic edges

Batch each label fiber separately, trim overloaded ports across all fibers at once,
and then subdivide the surviving batches without changing the flattened demand list.
-/

namespace EG184
open SimpleGraph

variable {V J : Type*} {G : SimpleGraph V}

open scoped Classical in
/-- Concatenate the per-fiber batches. Both count budgets are charged to the sum of
fiber sizes, which is exactly `B.card`, even when `lab` is not surjective. -/
private theorem fiber_batches (oracle : BipOracle G) (lab : V → J) (B : Finset V)
    (S : Finset (Sym2 V)) (k : ℕ) (hB : B.card ≤ 2^k)
    (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (hsupp : ∀ u v, s(u,v) ∈ S → u ∈ B ∧ v ∈ B)
    (hmono : ∀ u v, s(u,v) ∈ S → lab u = lab v) :
    ∃ D : List (List (Demand G)), DemandPack D.flatten ∧ demandCover D.flatten = S ∧
      (∀ b ∈ D, DisjointBatch b) ∧ (∀ b ∈ D, MonoDomain lab b) ∧
      D.length ≤ 12*B.card ∧ D.flatten.length ≤ 4*k*B.card := by
  let U (j : J) := B.filter fun v => lab v = j
  let T (j : J) := insideEdges S (U j)
  have onFiber {j : J} {u v : V} (he : s(u,v) ∈ T j) : lab u = j :=
    (Finset.mem_filter.mp (mem_insideEdges.mp he).2.1).2
  have batches (t : Finset J) : ∃ D : List (List (Demand G)),
      DemandPack D.flatten ∧ demandCover D.flatten = t.biUnion T ∧
      (∀ b ∈ D, DisjointBatch b) ∧ (∀ b ∈ D, MonoDomain lab b) ∧
      D.length ≤ 12 * (∑ j ∈ t, (U j).card) ∧
      D.flatten.length ≤ 4*k * (∑ j ∈ t, (U j).card) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | insert j t hj ih =>
      obtain ⟨D, hpD, hcD, hdD, hmD, hnD, hfD⟩ := ih
      have hs (u v : V) (he : s(u,v) ∈ T j) : u ∈ U j ∧ v ∈ U j :=
        (mem_insideEdges.mp he).2
      obtain ⟨X, hpX, hcX, hdX, hnX, hfX⟩ := balanced_batches oracle k (U j) (T j)
        ((Finset.card_filter_le ..).trans hB) (fun u v he => hadj u v (mem_insideEdges.mp he).1) hs
      have hmX : MonoDomain lab X.flatten := MonoDomain.of_cover_inside
        (fun u v he => hs u v (hcX ▸ he)) (fun _ hv => (Finset.mem_filter.mp hv).2)
      have hsep : Disjoint (T j) (t.biUnion T) := by
        apply Finset.disjoint_left.mpr
        intro e hej het
        obtain ⟨i, hi, hei⟩ := Finset.mem_biUnion.mp het
        induction e using Sym2.inductionOn with
        | _ u v => exact hj ((onFiber hei).symm.trans (onFiber hej) ▸ hi)
      refine ⟨X ++ D, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.flatten_append]
        exact demandPack_append.mpr ⟨hpX, hpD, by simpa only [hcX, hcD] using hsep⟩
      · rw [List.flatten_append, demandCover_append, hcX, hcD, Finset.biUnion_insert]
      · intro b hb
        exact (List.mem_append.mp hb).elim (hdX b) (hdD b)
      · intro b hb
        exact (List.mem_append.mp hb).elim
          (fun h => hmX.subset (fun _ hp => List.mem_flatten_of_mem h hp)) (hmD b)
      · rw [List.length_append, Finset.sum_insert hj, Nat.mul_add]
        exact Nat.add_le_add (hnX.trans (Nat.mul_le_mul_left 12 (Nat.sub_le ..))) hnD
      · rw [List.flatten_append, List.length_append, Finset.sum_insert hj, Nat.mul_add]
        exact Nat.add_le_add hfX hfD
  have htotal : (B.image lab).biUnion T = S := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      constructor
      · intro he
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp he
        exact (mem_insideEdges.mp hj).1
      · intro he
        obtain ⟨hu, hv⟩ := hsupp u v he
        exact Finset.mem_biUnion.mpr ⟨lab u, Finset.mem_image_of_mem lab hu,
          mem_insideEdges.mpr ⟨he, Finset.mem_filter.mpr ⟨hu, rfl⟩,
            Finset.mem_filter.mpr ⟨hv, (hmono u v he).symm⟩⟩⟩
  obtain ⟨D, hp, hc, hd, hm, hn, hf⟩ := batches (B.image lab)
  have hsum : (∑ j ∈ B.image lab, (U j).card) = B.card :=
    (Finset.card_eq_sum_card_image lab B).symm
  rw [hsum] at hn hf
  exact ⟨D, hp, hc.trans htotal, hd, hm, hn, hf⟩

/-- The height, total-demand, trimming, piece, and subdivision budgets, respectively. -/
private theorem mono_estimates (n r : ℕ) (hr : 10000 ≤ r)
    (hnlo : r^1000 ≤ n) (hnhi : n ≤ 2*r^1000) :
    n ≤ 2^(r^2) ∧ 4*r^2*n ≤ r^1006 ∧ 2*(4*r^2*n) ≤ (r^600+1)*r^410 ∧
      (r^410)^2 ≤ n ∧ 4*r^2 ≤ r^240 := by
  have hrpos : 0 < r := by omega
  -- Keep the powers symbolic; only arithmetic on their exponents needs evaluation.
  have mono {i j : ℕ} (h : i ≤ j) : r^i ≤ r^j := Nat.pow_le_pow_right hrpos h
  have liftPow (i : ℕ) : r^i ≤ (2^r)^i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le i
  have grow (c e : ℕ) (h : c ≤ r) : c*r^e ≤ r^(e+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ h
  have hn : n ≤ r^1001 := by
    simpa only [Nat.reduceAdd] using hnhi.trans (grow 2 1000 (by omega))
  have hk : 4*r^2 ≤ r^3 := grow 4 2 (by omega)
  have htot : 4*r^2*n ≤ r^1004 := calc
    4*r^2*n ≤ r^3 * r^1001 := Nat.mul_le_mul hk hn
    _ = r^1004 := by simp only [← pow_add, Nat.reduceAdd]
  refine ⟨?_, htot.trans (mono (by decide)), ?_, ?_,
    hk.trans (mono (by decide))⟩
  · calc n ≤ r^1001 := hn
         _ ≤ (2^r)^1001 := liftPow 1001
         _ = 2^(r*1001) := (pow_mul ..).symm
         _ ≤ 2^(r^2) := by
           rw [pow_two]
           exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left r (by omega))
  · calc 2*(4*r^2*n) ≤ 2*r^1004 := Nat.mul_le_mul_left 2 htot
         _ ≤ r^1005 := by simpa only [Nat.reduceAdd] using grow 2 1004 (by omega)
         _ ≤ r^(600+410) := mono (by decide)
         _ = r^600 * r^410 := pow_add ..
         _ ≤ (r^600+1)*r^410 := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · calc (r^410)^2 = r^(410*2) := (pow_mul ..).symm
         _ ≤ r^1000 := mono (by decide)
         _ ≤ n := hnlo

open scoped Classical in
/-- Prepare all edges of `S` when the two ends of each edge have the same label. -/
theorem prep_mono [Fintype V] [DecidableEq V] (oracle : BipOracle G) (lab : V → J)
    (B : Finset V) (S : Finset (Sym2 V)) (r : Nat) (hr : 10000 ≤ r)
    (hnlo : r^1000 ≤ Fintype.card V) (hnhi : Fintype.card V ≤ 2*r^1000)
    (hadj : ∀ u v, s(u,v) ∈ S → G.Adj u v)
    (hsupp : ∀ u v, s(u,v) ∈ S → u ∈ B ∧ v ∈ B)
    (hmono : ∀ u v, s(u,v) ∈ S → lab u = lab v) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)), PrepPack lab S D L ∧
      D.length ≤ 13*Fintype.card V ∧ L.length ≤ 3*Fintype.card V ∧ D.flatten.length ≤ r^1006 ∧
      (∀ b ∈ D, b.length ≤ r^240) ∧ ∀ v, portLoad D.flatten v ≤ r^600 + r^410 := by
  obtain ⟨hheight, hmax, htrim, hpieces, hcap⟩ := mono_estimates (Fintype.card V) r hr hnlo hnhi
  obtain ⟨D, hp, hc, hd, hm, hn, hf⟩ := fiber_batches oracle lab B S (r^2)
    (B.card_le_univ.trans hheight) hadj hsupp hmono
  have hnD := hn.trans (Nat.mul_le_mul_left 12 B.card_le_univ)
  have hfD := hf.trans (Nat.mul_le_mul_left (4*r^2) B.card_le_univ)
  obtain ⟨T, L, hpT, hdT, hmT, hL, hsep, hcov, hnT, hfT, hload, hnL⟩ :=
    trim_ports_of_decidableEq oracle lab D hp hd hm (r^600) (r^410)
      ((Nat.mul_le_mul_left 2 hfD).trans htrim)
  obtain ⟨E, hE, hnE, hdE, hmE, hsize, _⟩ := split_demand_batches lab T (r^240)
    (Nat.pow_pos (by omega)) hdT hmT
  have hpack : PrepPack lab S E L := by
    refine ⟨?_, hdE, fun b hb => (hmE b hb).labelCycle, hL, ?_, ?_⟩
    · simpa only [hE] using hpT
    · simpa only [hE] using hsep
    · simpa only [hE] using hcov.trans hc
  have hflat := hfT.trans hfD
  have hextra : T.flatten.length / r^240 ≤ Fintype.card V :=
    Nat.div_le_of_le_mul (hflat.trans (Nat.mul_le_mul_right _ hcap))
  refine ⟨E, L, hpack, ?_, ?_, ?_, hsize, ?_⟩
  · calc E.length ≤ T.length + T.flatten.length / r^240 := hnE
         _ ≤ 12*Fintype.card V + Fintype.card V := Nat.add_le_add (hnT.trans hnD) hextra
         _ = 13*Fintype.card V := (Nat.succ_mul 12 _).symm
  · calc L.length ≤ 2*Fintype.card V + (r^410)^2 := hnL
         _ ≤ 2*Fintype.card V + Fintype.card V := Nat.add_le_add_left hpieces _
         _ = 3*Fintype.card V := (Nat.succ_mul 2 _).symm
  · simpa only [hE] using hflat.trans hmax
  · simpa only [hE] using hload

end EG184
