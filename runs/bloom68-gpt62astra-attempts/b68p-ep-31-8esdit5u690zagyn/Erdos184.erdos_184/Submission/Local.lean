import Submission.Interfaces

/-! # Local deletion from thin absorption and the homogeneous bound

Prune the active set, then pay for its thin attachment using edges of the core.
On the union of the core and middle band, only those borrowed edges can cost
any degree, and they cost no degree at all in the middle band.
-/

open SimpleGraph Finset

namespace EG184

universe u

/-- At sufficiently large order the core can afford the degree used by thin absorption. -/
private lemma exists_degree_buffer (c : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ (n : ℝ) ∧
      (n : ℝ) ^ (1 - 100 * pruneExponent) + c * (n : ℝ) ^ (1 - 30 * pruneExponent) ≤
        (n : ℝ) ^ (1 - 6 * pruneExponent) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (24 * pruneExponent)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (mul_pos (by norm_num) pruneExponent_pos)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp ht (1 + c)
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (le_max_left 1 N).trans hn
  refine ⟨hn₁, ?_⟩
  calc
    _ ≤ (n : ℝ) ^ (1 - 30 * pruneExponent) + c * (n : ℝ) ^ (1 - 30 * pruneExponent) :=
      add_le_add_left (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [pruneExponent])) _
    _ = (1 + c) * (n : ℝ) ^ (1 - 30 * pruneExponent) := by ring
    _ ≤ (n : ℝ) ^ (24 * pruneExponent) * (n : ℝ) ^ (1 - 30 * pruneExponent) :=
      mul_le_mul_of_nonneg_right (hN n ((le_max_right 1 N).trans hn)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hn₁)]; ring_nf

/-- Each attachment edge has an active end in the core and a thin end outside it. -/
private lemma attachment_crosses {V : Type*} (G : SimpleGraph V) {A W T : Finset V}
    (hAW : A ⊆ W) (hWT : Disjoint W T) {x y : V} (h : (touch (touch G A) T).Adj x y) :
    (x ∈ W ∧ y ∉ W) ∨ (y ∈ W ∧ x ∉ W) := by
  have hW : x ∈ W ∨ y ∈ W := h.1.2.imp (fun hx => hAW hx) (fun hy => hAW hy)
  have notW {z : V} (hz : z ∈ T) : z ∉ W := fun hw => disjoint_left.mp hWT hw hz
  rcases h.2 with hx | hy
  · exact Or.inr ⟨hW.resolve_left (notW hx), notW hx⟩
  · exact Or.inl ⟨hW.resolve_right (notW hy), notW hy⟩

/-- Away from the thin set, every missing internal neighbor was paid for by `K`. -/
private lemma degInto_remainder {V : Type*} [Fintype V] (J K : SimpleGraph V) {U T : Finset V}
    (hUT : Disjoint U T) {x : V} (hx : x ∈ U) [Fintype (K.neighborSet x)] :
    degInto J U x ≤ degInto (J \ (touch J T ⊔ K)) U x + K.degree x := by
  classical
  let R := J \ (touch J T ⊔ K)
  have hsub : J.neighborFinset x ∩ U ⊆ (R.neighborFinset x ∩ U) ∪ K.neighborFinset x := by
    intro y hy
    obtain ⟨hyJ, hyU⟩ := mem_inter.mp hy
    by_cases hk : K.Adj x y
    · exact mem_union_right _ ((K.mem_neighborFinset _ _).mpr hk)
    apply mem_union_left
    refine mem_inter.mpr ⟨(R.mem_neighborFinset _ _).mpr ⟨(J.mem_neighborFinset _ _).mp hyJ, ?_⟩, hyU⟩
    rintro (ht | hk')
    · exact ht.2.elim (disjoint_left.mp hUT hx) (disjoint_left.mp hUT hyU)
    · exact hk hk'
  change degInto J U x ≤ degInto R U x + K.degree x
  rw [degInto_eq_card_inter, degInto_eq_card_inter]
  exact (card_le_card hsub).trans (card_union_le ..)

/-- Apply the homogeneous hypothesis only to `U`, then put back the omitted isolates.
The order of the induced graph is at most the ambient order in both the degree test and the cost. -/
private lemma hom_at_ambient_order (hh : HomStatement.{u}) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ {V : Type u} [Fintype V] (R : SimpleGraph V) (U : Finset V),
      R.support ⊆ (U : Set V) →
      (∀ x ∈ U, (Fintype.card V : ℝ) ^ (1 - 100 * pruneExponent) ≤ (degInto R U x : ℝ)) →
      Fits R (d * Fintype.card V) := by
  classical
  obtain ⟨d, hd, hhom⟩ := hh
  refine ⟨d, hd, ?_⟩
  intro V _ R U hs hdeg
  have hc : (Fintype.card (U : Set V) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast set_fintype_card_le_univ (U : Set V)
  refine fits_mono (fits_of_induce hs (hhom (R.induce (U : Set V)) ?_)) (mul_le_mul_of_nonneg_left hc hd)
  intro x
  rw [degree_induce_eq_degInto, show (1 - 1/10000 : ℝ) = 1 - 100 * pruneExponent by norm_num [pruneExponent]]
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hc (by norm_num [pruneExponent])).trans (hdeg x x.property)

/-- Pruning, thin absorption and a homogeneous decomposition give the local deletion bound. -/
theorem local_of_thin_hom (ht : ThinStatement.{u}) (hh : HomStatement.{u}) :
    LocalStatement.{u} pruneExponent := by
  classical
  obtain ⟨c, hc, Nt, hthin⟩ := ht
  obtain ⟨d, hd, hhom⟩ := hom_at_ambient_order hh
  obtain ⟨Np, hprune⟩ := exists_pruned_core_large.{u}
  obtain ⟨Nb, hbuffer⟩ := exists_degree_buffer c
  let L := max Np (max Nt Nb)
  let C : ℝ := max (12 * (c + d)) (L.choose 2 : ℝ)
  have hC : 0 ≤ C := (Nat.cast_nonneg (L.choose 2)).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro V _ G s hs hsize hdeg
  let n := Fintype.card V
  by_cases hlarge : L ≤ n
  · have hN : Np ≤ n ∧ max Nt Nb ≤ n := max_le_iff.mp hlarge
    obtain ⟨hnT, hnB⟩ := max_le_iff.mp hN.2
    obtain ⟨hn₁, hgap⟩ := hbuffer n hnB
    obtain ⟨A, hAs, hhalf, hA⟩ := hprune G s hN.1 hsize hdeg
    let r := (n : ℝ) ^ (1 - 4 * pruneExponent)
    let b := (n : ℝ) ^ (1 - 90 * pruneExponent)
    let W := pruneCore G A r
    let M := middle G A r b
    let T := thin G A b
    let U := W ∪ M
    let J := touch G A
    let F := thinAttachment G A b
    have hbr : b ≤ r := Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [pruneExponent])
    obtain ⟨hWM, hWT, hMT, hall⟩ := pruneCore_partition G A hbr
    have hUT : Disjoint U T := disjoint_union_left.mpr ⟨hWT, hMT⟩
    have hAW : A ⊆ W := subset_union_left
    have hWU : W ⊆ U := subset_union_left
    obtain ⟨K, hKJ, hKs, hKd, hFK⟩ := @hthin V _ n hnT le_rfl J F W hA.core_degree
      (fun {_ _} h => attachment_crosses G hAW hWT h) (fun x => hA.thin_degree x)
    let R := J \ (F ⊔ K)
    have hsup : R.support ⊆ (U : Set V) := by
      rintro x ⟨y, hxy⟩
      have hx : x ∈ U ∪ T := (show U ∪ T = univ from hall).symm ▸ mem_univ x
      exact (mem_union.mp hx).resolve_right fun ht' => hxy.2 (Or.inl ⟨hxy.1, Or.inl ht'⟩)
    have hres (x : V) (hx : x ∈ U) : (n : ℝ) ^ (1 - 100 * pruneExponent) ≤ degInto R U x := by
      have hl : (degInto J U x : ℝ) ≤ (degInto R U x : ℝ) + K.degree x := by
        exact_mod_cast degInto_remainder J K hUT hx
      rcases mem_union.mp hx with hw | hm
      · -- In the core we use the buffer to pay the maximum degree of K.
        have hcore : (n : ℝ) ^ (1 - 6 * pruneExponent) ≤ degInto J U x :=
          (hA.core_degree x hw).trans (by exact_mod_cast degInto_mono J hWU x)
        linarith only [hgap, hl, hcore, hKd x]
      · -- In the middle band K has no neighbors, and A lies in U.
        have hmid : (n : ℝ) ^ (1 - 100 * pruneExponent) ≤ degInto J U x :=
          (hA.middle_degree x hm).trans (by exact_mod_cast degInto_mono J (hAW.trans hWU) x)
        have hz : K.degree x = 0 := (K.degree_eq_zero_iff_notMem_support x).mpr
          (fun h => disjoint_left.mp hWM (hKs h) hm)
        simpa only [hz, Nat.cast_zero, add_zero] using hmid.trans hl
    have hR := hhom R U hsup hres
    have hFJ : F ≤ J := fun _ _ h => h.1
    have hJ : Fits J (c * n + d * n) :=
      sup_sdiff_cancel_right (sup_le hFJ hKJ) ▸ fits_sup disjoint_sdiff_self_right hFK hR
    refine ⟨A, hAs, hhalf, fits_mono hJ ?_⟩
    have hnA : (n : ℝ) ≤ 12 * A.card := by dsimp only [n]; linarith only [hsize, hhalf]
    calc
      c * n + d * n = (c + d) * n := (add_mul ..).symm
      _ ≤ (c + d) * (12 * (A.card : ℝ)) := mul_le_mul_of_nonneg_left hnA (add_nonneg hc.le hd)
      _ = (12 * (c + d)) * A.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  · -- At bounded order, take the entire input set and one piece per incident edge.
    refine ⟨s, Finset.Subset.rfl, ?_, fits_mono (fits_singles (touch G s)) ?_⟩
    · linarith only [Nat.cast_nonneg (α := ℝ) s.card]
    · have he : (touch G s).edgeFinset.card ≤ L.choose 2 :=
        card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_choose 2 (le_of_not_ge hlarge))
      have hs₁ : 1 ≤ (s.card : ℝ) := by exact_mod_cast (show 1 ≤ s.card from hs.card_pos)
      exact (show ((touch G s).edgeFinset.card : ℝ) ≤ L.choose 2 by exact_mod_cast he).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hC hs₁))

end EG184
