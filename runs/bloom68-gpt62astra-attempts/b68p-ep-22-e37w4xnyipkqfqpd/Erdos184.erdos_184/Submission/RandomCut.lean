import Submission.RandomTests

/-! # Randomly induced cuts on an ambient cluster

The deterministic witness calculation is `ElementaryBucketSampling.sampleCut_of_tests`.
We apply it to the subtype of a cluster, then translate `CutOn` back to the original
edge and vertex types. Probabilities always refer to unrestricted full labelings. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators
open ElementaryBucketSampling (CutOn countTo Accurate closure sampleCut_of_tests)
variable {V : Type*} [DecidableEq V]

/-- A singleton cut test implies that the tolerance is smaller than the cluster order. -/
theorem tolerance_lt_size {N : V → Finset V} {S : Finset V} {α t : ℝ} (ho : 2 ≤ S.card)
    (hα : 0 < α) (hG : CutOn N S α t) : t < sz S := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
  have hc := hG {x} (singleton_subset_iff.mpr hx) ∅ (empty_subset _) (singleton_nonempty _)
    (by simp only [card_singleton]; omega) (by simpa [ElementaryBucketSampling.sz] using hα)
  calc t < sz (N x ∩ (S \ ({x} ∪ ∅))) := by simpa [countTo,ElementaryBucketSampling.sz] using hc
       _ ≤ sz S := Nat.cast_le.mpr (card_le_card (inter_subset_right.trans sdiff_subset))

variable [Fintype V] {m : ℕ} [NeZero m]

/-- Sampled Cut on a finite vertex type, allowing an arbitrary neighborhood map. -/
theorem prob_not_cutOn_univ_le (N : V → Finset V) (c : Finset (Fin m)) {ε t : ℝ} {n : ℕ}
    (ho : 2 ≤ Fintype.card V) (hn : Fintype.card V ≤ n) (hp : 0 < density c)
    (he : 0 < ε) (he₁ : ε ≤ 1/100) (ht : 0 < t)
    (hpt : 10000*logOrder n ≤ ε^2*(density c*t)) (hG : CutOn N univ (100*ε) t) :
    prob (fun ω => ¬ CutOn N (sample univ c ω) ε (ε*(ε*(density c*t)/16))) ≤ failBound n := by
  have hlog := logOrder_half_le (ho.trans hn)
  have hcost : testCost n ε ≤ ε*(density c*t)/16 := by
    apply (div_le_iff₀ he).mpr; nlinarith only [hpt,hlog]
  have hlarge : 2 ≤ ε*(density c*t) := by
    have h := mul_le_mul_of_nonneg_right (show ε ≤ 1 by linarith) (mul_nonneg he.le (mul_nonneg hp.le ht.le))
    nlinarith only [h,hpt,hlog]
  have htS := tolerance_lt_size (by simpa using ho) (by positivity) hG
  have hsize : 100*logOrder n ≤ ε^2 * mean (univ : Finset V) c := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htS.le hp.le) (sq_nonneg ε)
    linarith only [hpt,hlog,h]
  have hb := prob_not_witnessTests_le univ N t (fun _ _ => subset_univ _) c (ho.trans hn)
    (by simpa using hn) he (by linarith) hsize
  apply le_trans _ hb; apply prob_mono; intro ω hbad htests; apply hbad
  apply sampleCut_of_tests N _ hp (density_le_one c) he he₁ ht hcost hlarge ho hG htests.1
  intro R hR
  have hh := htests.2 R (subset_univ _) hR
  exact ⟨hh _ (by simp [witnessTargets]), hh _ (by simp [witnessTargets,ElementaryBucketSampling.closure]),
    hh _ (by simp [witnessTargets,ElementaryBucketSampling.closure])⟩

/-- Neighborhoods on the subtype of the cluster; edges still have the original type. -/
def clusterNb (E : Edges V) (S : Finset V) (x : S) : Finset S :=
  univ.filter fun y => s((x:V),(y:V)) ∈ E

/-- Forget the cluster membership proof. -/
abbrev clusterEmb (S : Finset V) : S ↪ V := Function.Embedding.subtype _

omit [DecidableEq V] [Fintype V] in
@[simp] theorem map_cluster_univ (S : Finset V) : (univ : Finset S).map (clusterEmb S) = S :=
  attach_map_val

omit [DecidableEq V] [Fintype V] [NeZero m] in
theorem map_cluster_sample (S : Finset V) (c : Finset (Fin m)) (ω : V → Fin m) :
    (sample univ c (fun x : S => ω x)).map (clusterEmb S) = sample S c ω := by
  ext x; constructor
  · rintro hx; obtain ⟨y,hy,rfl⟩ := mem_map.mp hx; exact mem_sample.mpr ⟨y.property,(mem_sample.mp hy).2⟩
  · intro hx; obtain ⟨hy,hc⟩ := mem_sample.mp hx
    exact mem_map.mpr ⟨⟨x,hy⟩,mem_sample.mpr ⟨mem_univ _,hc⟩,rfl⟩

omit [Fintype V] in
/-- Translation of the cut count, including the fact that `EG.nb` uses its ambient finset. -/
theorem countTo_cluster (E : Edges V) (S : Finset V) (A X Y : Finset S) (hY : Y ⊆ A) :
    countTo (clusterNb E S) X Y =
      countTo (nb E (A.map (clusterEmb S))) (X.map (clusterEmb S)) (Y.map (clusterEmb S)) := by
  let e := clusterEmb S
  simp only [countTo,sum_map]; apply sum_congr rfl; intro x _
  have h : (clusterNb E S x ∩ Y).map e = nb E (A.map e) (e x) ∩ Y.map e := by
    ext z; constructor
    · intro hz; obtain ⟨y,hy,rfl⟩ := mem_map.mp hz; obtain ⟨hN,hy⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_map' e).mpr (hY hy),(mem_filter.mp hN).2⟩,
        (mem_map' e).mpr hy⟩
    · intro hz; obtain ⟨hn,hy⟩ := mem_inter.mp hz; obtain ⟨y,hyY,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨y,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩,hyY⟩,rfl⟩
  change sz _ = sz (nb E (A.map e) (e x) ∩ Y.map e)
  rw [← h]; simp [ElementaryBucketSampling.sz]

omit [Fintype V] in
/-- Subtype-to-ambient transport for *every* sampled vertex set `A` in the cluster. -/
theorem cutOn_cluster_iff (E : Edges V) (S : Finset V) (A : Finset S) (α t : ℝ) :
    CutOn (clusterNb E S) A α t ↔ Cut E (A.map (clusterEmb S)) α t := by
  let e := clusterEmb S
  constructor
  · intro h X hX W hW hne hhalf hsmall
    obtain ⟨X',hX',rfl⟩ := subset_map_iff.mp hX
    obtain ⟨W',hW',rfl⟩ := subset_map_iff.mp hW
    have hc := h X' hX' W' hW' (map_nonempty.mp hne) (by simpa only [card_map] using hhalf)
      (by simpa only [ElementaryBucketSampling.sz,card_map] using hsmall)
    rw [countTo_cluster E S A _ _ sdiff_subset] at hc
    simpa only [Finset.map_union,Finset.map_sdiff,ElementaryBucketSampling.sz,card_map] using hc
  · intro h X hX W hW hne hhalf hsmall
    have hc := h (X.map e) (map_subset_map.mpr hX) (W.map e) (map_subset_map.mpr hW)
      (map_nonempty.mpr hne) (by simpa only [card_map] using hhalf)
      (by simpa only [ElementaryBucketSampling.sz,card_map] using hsmall)
    rw [countTo_cluster E S A _ _ sdiff_subset]
    simpa only [Finset.map_union,Finset.map_sdiff,ElementaryBucketSampling.sz,card_map] using hc

/-- **Vertex sampling on an arbitrary predetermined cluster.** The failure budget is on
`V → Fin m` itself, so this estimate can be combined for many clusters, subgraphs and label
classes of one coloring, even when the success events are dependent. -/
theorem prob_not_cut_sample_le (E : Edges V) (S : Finset V) (c : Finset (Fin m)) {ε t : ℝ} {n : ℕ}
    (ho : 2 ≤ S.card) (hn : S.card ≤ n) (hp : 0 < density c) (he : 0 < ε) (he₁ : ε ≤ 1/100)
    (ht : 0 < t) (hpt : 10000*logOrder n ≤ ε^2*(density c*t)) (hG : Cut E S (100*ε) t) :
    prob (fun ω => ¬ Cut E (sample S c ω) ε (ε*(ε*(density c*t)/16))) ≤ failBound n := by
  let N := clusterNb E S
  let B (σ : S → Fin m) := ¬ CutOn N (sample univ c σ) ε (ε*(ε*(density c*t)/16))
  have hG' : CutOn N univ (100*ε) t := (cutOn_cluster_iff E S _ _ _).mpr (by simpa only [map_cluster_univ] using hG)
  have hb : prob B ≤ failBound n := prob_not_cutOn_univ_le N c (by simpa using ho)
    (by simpa using hn) hp he he₁ ht hpt hG'
  rw [← prob_restrict S B] at hb
  apply le_trans _ hb; apply prob_mono; intro ω hbad hc; apply hbad
  simpa only [map_cluster_sample] using (cutOn_cluster_iff E S _ _ _).mp hc

end
end EG.Random
