import Submission.Proof.MaskAuxiliary

/-! End-to-end uniform qualitative positive-mask cleanup.
The threshold is chosen before the original host, carrier, support index type,
supports, and enumerations. Bad-block smallness is PROVED by contradiction via
one global disjointization, finite actual-mask classification, padded auxiliary
forcing, and a globally injective actual source copy.
-/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Finset Fintype Cleanup
namespace MaskCleanup
universe u v w z
noncomputable section
open scoped Classical

/-- Combined loss of the genuine global marking/directed cut and all actual
labeled mask classes. It is fixed before the host and its support index type. -/
def retentionDenom (K μ : ℕ) : ℕ :=
  (4 * 2 ^ (2 * (K * (μ-1)) + 2)) * (2 ^ (K+K+K*K))

lemma retentionDenom_pos (K μ : ℕ) : 0 < retentionDenom K μ := by
  unfold retentionDenom
  positivity

lemma order_power_bound (n m : ℕ) (hm : m ≤ 2*n) :
    (m : ℝ) ^ (3/2 : ℝ) ≤ 4 * (n : ℝ) ^ (3/2 : ℝ) := by
  have hm' : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have hs : Real.sqrt m ≤ 2 * Real.sqrt n := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity),
      Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity),
      Real.sqrt_nonneg (m : ℝ), Real.sqrt_nonneg (n : ℝ)]
  rw [Subdivision.rpow_three_halves (by positivity),
    Subdivision.rpow_three_halves (by positivity)]
  have := mul_le_mul hm' hs (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ 2*n)
  nlinarith

/-- The number of ALL offending ordered disjoint-support blocks is uniformly
`o(n^(3/2))`. Empty and repeated supports are permitted and counted honestly.
No small-count, extraction, uniform-label, or forcing-oracle premise occurs. -/
theorem badPairs_sparse {β : Type u} [Finite β] {γ : Type z}
    (F : SimpleGraph γ) {k : ℕ} (M : LabeledMask k) (hM : Positive M)
    (Q : SimpleGraph β) (side : β → Bool) (q : QuotientData Q side)
    (source : F.Copy (maskProduct Q side M)) (K μ : ℕ)
    (D δ : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] (ι : Type w) [Fintype ι]
      (J : SimpleGraph α) (S : ι → Finset α),
      N ≤ Fintype.card α →
      (∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card α)) → F.Free J →
      (∀ i, (S i).card ≤ K) → (∀ x, (incidence S x).card ≤ μ) →
      ((badPairs J M S).card : ℝ) < δ * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
  let R : ℝ := retentionDenom K μ
  have hR : 0 < R := by dsimp [R]; exact_mod_cast retentionDenom_pos K μ
  let c := δ / (4*R)
  have hc : 0 < c := div_pos hδ (by positivity)
  have hcap : 0 < ((K : ℝ)+1)*D := mul_pos (by positivity) hD
  obtain ⟨N,hN⟩ := quotient_forcing.{u,max v w} Q side q c (((K : ℝ)+1)*D) hc hcap
  refine ⟨max N 1, ?_⟩
  intro α _ ι _ J S hn hd hfree hK hμ
  by_contra! hbad
  let E := badPairs J M S
  have hE : ∀ p ∈ E, p.1 ≠ p.2 ∧ Disjoint (S p.1) (S p.2) := by
    intro p hp
    exact (mem_filter.mp hp).2.1
  obtain ⟨A,U,V,hA,hUA,hUV,hretain⟩ := disjointize_directed_pairs S K μ hK hμ E hE
  let L := supportLabels S K hK
  let Ecut := E.filter (fun p => p.1 ∈ U ∧ p.2 ∈ V)
  obtain ⟨Tmask,hclasscount⟩ := exists_mask_class J L Ecut
  let C := Ecut.filter (fun p => actualMask J L p.1 p.2 = Tmask)
  have hcount : E.card ≤ retentionDenom K μ * C.card := by
    exact hretain.trans (by
      simpa only [retentionDenom, Nat.mul_assoc] using
        (Nat.mul_le_mul_left (4 * 2 ^ (2 * (K * (μ-1)) + 2)) hclasscount))
  have horig : ∀ p ∈ C, p ∈ E := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).1
  have hcut : ∀ p ∈ C, p.1 ∈ U ∧ p.2 ∈ V := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  have hclass : ∀ p ∈ C, actualMask J L p.1 p.2 = Tmask := by
    intro p hp
    exact (mem_filter.mp hp).2
  have hloop : ∀ p ∈ C, p.1 ≠ p.2 := fun p hp => (hE p (horig p hp)).1
  have hedge : ∀ p ∈ C, ∃ x ∈ S p.1, ∃ y ∈ S p.2, J.Adj x y := by
    intro p hp
    exact occurs_has_edge hM (mem_filter.mp (horig p hp)).2.2
  let T := activeSupports S A
  have hTne : ∀ i ∈ T, (S i).Nonempty := fun i hi => (mem_filter.mp hi).2
  have hTdis : (T : Set ι).Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i hi j hj hij
    exact hA (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
  have hTin : ∀ p ∈ C, p.1 ∈ T ∧ p.2 ∈ T := by
    intro p hp
    obtain ⟨x,hx,y,hy,_⟩ := hedge p hp
    have hpA : p.1 ∈ A ∧ p.2 ∈ A := by
      rw [← hUA]
      exact ⟨mem_union_left _ (hcut p hp).1, mem_union_right _ (hcut p hp).2⟩
    exact ⟨mem_filter.mpr ⟨hpA.1,x,hx⟩,mem_filter.mpr ⟨hpA.2,y,hy⟩⟩
  have hnpos : 0 < Fintype.card α := by omega
  have hpowpos : 0 < (Fintype.card α : ℝ) ^ (3/2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hnpos) _
  have hEpos : 0 < E.card := by
    have hp : (0 : ℝ) < E.card := (mul_pos hδ hpowpos).trans_le hbad
    exact_mod_cast hp
  have hCpos : 0 < C.card := by
    by_contra! hz
    have hz' : C.card = 0 := by omega
    rw [hz', Nat.mul_zero] at hcount
    omega
  obtain ⟨p,hp⟩ := card_pos.mp hCpos
  let embedding : MaskEmbedding M Tmask := hclass p hp ▸
    occurrenceEmbedding J L M p.1 p.2 (mem_filter.mp (horig p hp)).2.2
  let source' : F.Copy (maskProduct Q side Tmask) := (maskEmbeddingCopy Q side embedding).comp source
  let G := auxGraph (α := α) T C hloop
  have hord := aux_order S T hTne hTdis
  have hGc : C.card ≤ Nat.card G.edgeSet := aux_edge_count T U V C hloop hUV hcut hTin
  have hcountR : (E.card : ℝ) ≤ R * C.card := by dsimp [R]; exact_mod_cast hcount
  have hGedges : c * (Nat.card (T ⊕ α) : ℝ) ^ (3/2 : ℝ) ≤ (Nat.card G.edgeSet : ℝ) := by
    have hpower : (Nat.card (T ⊕ α) : ℝ) ^ (3/2 : ℝ) ≤
        4 * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
      simpa only [Nat.card_eq_fintype_card] using order_power_bound _ _ hord.2
    have hproduct : c * (4*R) = δ := by
      dsimp [c]
      exact div_mul_cancel₀ δ (ne_of_gt (by positivity : (0 : ℝ) < 4*R))
    have hGR : (C.card : ℝ) ≤ Nat.card G.edgeSet := by exact_mod_cast hGc
    have hsmall : c * (Nat.card (T ⊕ α) : ℝ) ^ (3/2 : ℝ) ≤ C.card := by
      have := mul_le_mul_of_nonneg_left hpower hc.le
      have hscaled := mul_le_mul_of_nonneg_left this hR.le
      nlinarith [hcountR, hbad]
    exact hsmall.trans hGR
  have hGcap : ∀ x, (Nat.card (G.neighborSet x) : ℝ) ≤
      (((K : ℝ)+1)*D) * Real.sqrt (Nat.card (T ⊕ α)) := by
    intro x
    have hb := aux_degree_cap J S T C hloop hedge hTdis K hK D hD.le hd x
    have hs : Real.sqrt (Fintype.card α) ≤ Real.sqrt (Fintype.card (T ⊕ α)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hord.1)
    have hKD : (K : ℝ)*D ≤ ((K : ℝ)+1)*D := by nlinarith
    have hb' := mul_le_mul hKD hs (Real.sqrt_nonneg _) (by positivity : (0 : ℝ) ≤ ((K : ℝ)+1)*D)
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] using hb.trans hb'
  obtain ⟨f,hf,hsupp⟩ := hN (T ⊕ α) G (auxShore T U) (auxShore T U)ᶜ
    (aux_bipartite T U V C hloop hUV hcut) (Set.union_compl_self _)
    (by simpa only [Nat.card_eq_fintype_card] using
      ((le_max_left N 1).trans hn).trans hord.1) hGedges hGcap
  exact hfree ⟨aux_source_copy J F Q side L Tmask source' T U V C hloop hUV hcut hclass hTdis f hf hsupp⟩

/-- Properties of every actual spanning cut, including all original isolates.
This also supplies monotonicity under unions used by the finite-family API. -/
lemma cut_properties {α : Type v} [Fintype α] (J : SimpleGraph α)
    (C : Finset (Sym2 α)) :
    J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
      (∀ x, J.degree x = 0 → (J.deleteEdges C).degree x = 0) := by
  have hle := J.deleteEdges_le C
  have hd : ∀ x, (J.deleteEdges C).degree x ≤ J.degree x :=
    fun x => SimpleGraph.degree_le_of_le hle
  exact ⟨hle,SimpleGraph.maxDegree_le_of_forall_degree_le _ _
    (fun x => (hd x).trans (J.degree_le_maxDegree x)),fun x hx => by have := hd x; omega⟩

/-- **Mandatory generic endpoint.** Fixed ordinary mask, fixed actual GLOBAL
source/product copy and genuine prescribed-shore quotient data, fixed K, μ,
D>0, ε>0: one threshold works for ALL original finite hosts and ALL finite
actual support families. Occurrences quantify arbitrary injective enumerations.
The returned finite set consists only of existing physical edges. -/
theorem uniform_positive_mask_cleanup {β : Type u} [Finite β] {γ : Type z}
    (F : SimpleGraph γ) {k : ℕ} (M : LabeledMask k) (hM : Positive M)
    (Q : SimpleGraph β) (side : β → Bool) (q : QuotientData Q side)
    (source : F.Copy (maskProduct Q side M)) (K μ : ℕ)
    (D ε : ℝ) (hD : 0 < D) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (α : Type v) [Fintype α] (ι : Type w) [Fintype ι]
      (J : SimpleGraph α) (S : ι → Finset α),
      N ≤ Fintype.card α → (J.maxDegree : ℝ) ≤ D * Real.sqrt (Fintype.card α) →
      F.Free J → (∀ i, (S i).card ≤ K) → (∀ x, (incidence S x).card ≤ μ) →
      ∃ C : Finset (Sym2 α), C ⊆ J.edgeFinset ∧
        (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) ∧
        J.deleteEdges C ≤ J ∧ (J.deleteEdges C).maxDegree ≤ J.maxDegree ∧
        (∀ x, J.degree x = 0 → (J.deleteEdges C).degree x = 0) ∧
        (∀ i j, Eligible S i j → ¬ Occurs (J.deleteEdges C) M (S i) (S j)) := by
  let a : ℝ := (K : ℝ)^2 + 1
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨N,hN⟩ := badPairs_sparse.{u,v,w,z} F M hM Q side q source K μ D (ε/a) hD (div_pos hε ha)
  refine ⟨N, ?_⟩
  intro α _ ι _ J S hn hd hf hK hμ
  have hdegree : ∀ x, (J.degree x : ℝ) ≤ D * Real.sqrt (Fintype.card α) := by
    intro x
    exact (by exact_mod_cast J.degree_le_maxDegree x : (J.degree x : ℝ) ≤ J.maxDegree).trans hd
  have hb := hN α ι J S hn hdegree hf hK hμ
  let E := badPairs J M S
  let C := blockCut J S E
  have hcost : (C.card : ℝ) ≤ (K : ℝ)^2 * E.card := by
    exact_mod_cast blockCut_card J S E K hK
  have hbudget : (C.card : ℝ) ≤ ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hb.le ha.le
    have heq : a * (ε/a * (Fintype.card α : ℝ) ^ (3/2 : ℝ)) =
        ε * (Fintype.card α : ℝ) ^ (3/2 : ℝ) := by field_simp
    rw [heq] at hmul
    have hepos : (0 : ℝ) ≤ E.card := by positivity
    dsimp [a] at hmul
    nlinarith
  obtain ⟨hle,hdeg,hiso⟩ := cut_properties J C
  refine ⟨C,blockCut_subset J S E,hbudget,hle,hdeg,hiso,?_⟩
  intro i j hel ho
  have horig := occurs_mono hle ho
  have hij : (i,j) ∈ E := (mem_badPairs J M S i j).mpr ⟨hel,horig⟩
  exact no_occurs_of_empty_block hM (fun x hx y hy => blockCut_kills J S E i j hij x y hx hy) ho

end
end MaskCleanup
