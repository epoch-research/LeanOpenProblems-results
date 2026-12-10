import Submission.Pools184Counting

/-!
# From edge labels to routing pools

The coordinates are all unordered pairs in `U`. The pools use only actual
edges internal to their own core. For sparsity we may count *all* pairs
carrying one of the three distinguished labels, even those not in any pool.
-/

namespace EG184.Routing.PoolSampling

noncomputable section

variable {V K : Type*}

open scoped Classical in
/-- Coordinates of the pairs in `A` that lie in the sample space. -/
def trials (U : Finset V) (A : Finset (Sym2 V)) : Finset U.sym2 :=
  A.subtype (· ∈ U.sym2)

theorem card_trials {U : Finset V} {A : Finset (Sym2 V)} (h : A ⊆ U.sym2) :
    (trials U A).card = A.card := by
  classical
  simp only [trials, Finset.card_subtype, Finset.filter_eq_self.mpr (fun _ ha ↦ h ha)]

theorem vertex_trials_bound (U W : Finset V) : (trials U W.sym2).card ≤ W.card^2 := by
  classical
  calc
    _ ≤ W.sym2.card := by simp only [trials, Finset.card_subtype]; apply Finset.card_filter_le
    _ ≤ (W ×ˢ W).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = W.card^2 := by rw [Finset.card_product, pow_two]

open scoped Classical in
private def sample (U : Finset V) (w : U.sym2 → K) (L : Finset K) (A : Finset (Sym2 V)) :=
  ((trials U A).filter fun e ↦ w e ∈ L).map (Function.Embedding.subtype (· ∈ U.sym2))

private theorem sample_card (U : Finset V) (w : U.sym2 → K) (L : Finset K) (A : Finset (Sym2 V)) :
    (sample U w L A).card = hits (trials U A) L w := by simp only [sample, hits, Finset.card_map]

private theorem mem_sample {U : Finset V} {w : U.sym2 → K} {L : Finset K} {A : Finset (Sym2 V)}
    {e : Sym2 V} : e ∈ sample U w L A ↔ e ∈ A ∧ ∃ h : e ∈ U.sym2, w ⟨e,h⟩ ∈ L := by
  classical
  simp only [sample, Finset.mem_map, Finset.mem_filter, trials, Finset.mem_subtype,
    Function.Embedding.subtype_apply]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨hA, hL⟩, rfl⟩
    exact ⟨hA, ha, hL⟩
  · rintro ⟨hA, he, hL⟩
    exact ⟨⟨e, he⟩, ⟨hA, hL⟩, rfl⟩

open scoped Classical in
private theorem cut_internal {E : Finset (Sym2 V)} {A X : Finset V} (hX : X ⊆ A) :
    cut E X (A \ X) ⊆ inside E A := by
  classical
  intro e he
  obtain ⟨he, ⟨x, hxe, hx⟩, y, hye, hy⟩ := Finset.mem_filter.mp he
  have hy' := Finset.mem_sdiff.mp hy
  have hne : x ≠ y := fun heq ↦ hy'.2 (heq ▸ hx)
  have heq := (Sym2.mem_and_mem_iff hne).mp ⟨hxe, hye⟩
  refine Finset.mem_filter.mpr ⟨he, fun v hv ↦ ?_⟩
  rw [heq] at hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hX hx
  · exact hy'.1

open scoped Classical in
/-- Deterministic interface: cut tests for singleton labels and induced-pair
counts for their union suffice for every field of `Pools`. -/
theorem pools_of_samples {I : Type*} [Fintype I] {s : ℕ} (U : Finset V)
    (E : Finset (Sym2 V)) (C : I → Finset V) (code : Col ↪ K) (w : U.sym2 → K)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hc : ∀ i c X, X ⊆ C i → 2 * X.card ≤ (C i).card →
      s^940 * X.card ≤ hits (trials U (cut E X (C i \ X))) {code c} w)
    (hs : ∀ W ⊆ U, (hits (trials U W.sym2) (Finset.univ.map code) w : ℝ) ≤
      1024 * (W.card : ℝ)^(2 - 1/128 : ℝ)) : ∃ H, Pools E C H s := by
  classical
  let H (i : I) (c : Col) := sample U w {code c} (inside E (C i))
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro i c e he
    exact (mem_sample.mp he).1
  · intro i j c d hne
    apply Finset.disjoint_left.mpr
    intro e hei hej
    obtain ⟨hei, hi, hci⟩ := mem_sample.mp hei
    obtain ⟨hej, _hj, hdj⟩ := mem_sample.mp hej
    by_cases hij : i = j
    · have hcd : c = d := code.injective ((Finset.mem_singleton.mp hci).symm.trans (Finset.mem_singleton.mp hdj))
      exact hne (Prod.ext hij hcd)
    · have hv := Sym2.out_fst_mem e
      exact Finset.disjoint_left.mp (hd hij) ((Finset.mem_filter.mp hei).2 _ hv) ((Finset.mem_filter.mp hej).2 _ hv)
  · intro i c X hX hhalf
    have hsub : sample U w {code c} (cut E X (C i \ X)) ⊆ cut (H i c) X (C i \ X) := by
      intro e he
      obtain ⟨hecut, hm⟩ := mem_sample.mp he
      exact Finset.mem_filter.mpr ⟨mem_sample.mpr ⟨cut_internal hX hecut, hm⟩, (Finset.mem_filter.mp hecut).2⟩
    have hcard := Finset.card_le_card hsub
    rw [sample_card] at hcard
    exact_mod_cast (hc i c X hX hhalf).trans hcard
  · intro W
    let T := W ∩ U
    have hsub : inside (poolEdges H) W ⊆ sample U w (Finset.univ.map code) T.sym2 := by
      intro e he
      obtain ⟨hepool, heW⟩ := Finset.mem_filter.mp he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp hepool
      obtain ⟨c, _, hec⟩ := Finset.mem_biUnion.mp hei
      obtain ⟨_, hcoord, hlabel⟩ := mem_sample.mp hec
      refine mem_sample.mpr ⟨Finset.mem_sym2_iff.mpr (fun v hv ↦ Finset.mem_inter.mpr
        ⟨heW v hv, Finset.mem_sym2_iff.mp hcoord v hv⟩), hcoord, ?_⟩
      exact Finset.mem_map.mpr ⟨c, Finset.mem_univ c, (Finset.mem_singleton.mp hlabel).symm⟩
    calc
      _ ≤ ((sample U w (Finset.univ.map code) T.sym2).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = _ := congrArg Nat.cast (sample_card _ _ _ _)
      _ ≤ 1024 * (T.card : ℝ)^(2 - 1/128 : ℝ) := hs T Finset.inter_subset_right
      _ ≤ _ := by
        have hTW : T ⊆ W := Finset.inter_subset_left
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Finset.card_le_card hTW) (by norm_num)) (by norm_num)

end
end EG184.Routing.PoolSampling
