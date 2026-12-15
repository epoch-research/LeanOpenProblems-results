import Submission.Finite
/-! # Two-coloring maximal null spaces by parity of intersection -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

private lemma ann_maxIso (h : Split Q d) {M : P I} (hM : MaxIso Q d M) : ann Q M = M := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (show M ≤ ann Q M from hM.1)
  have := ann_finrank h.nd M
  have := h.dim
  have := hM.2
  omega

/-- In the sum of two adjacent maximal null planes, every null subspace lies on one side. -/
private lemma iso_side (h : Split Q d) {K M N : P I} (hK : IsoPlane Q K)
    (hM : MaxIso Q d M) (hN : MaxIso Q d N) (hs : finrank ℝ (M ⊔ N : P I) = d+2) :
    K ⊓ (M ⊔ N) ≤ M ∨ K ⊓ (M ⊔ N) ≤ N := by
  apply AddSubgroupClass.subset_union.mp
  intro x hx
  obtain ⟨hxK,hx⟩ := hx
  obtain ⟨m,hm,n,hn,rfl⟩ := Submodule.mem_sup.mp hx
  by_cases hnM : n ∈ M
  · exact Or.inl (M.add_mem hm hnM)
  have hmn : Q m n = 0 := by
    have hz := hK _ hxK _ hxK
    simp only [Q.add_left, Q.add_right, hM.1 _ hm _ hm, hN.1 _ hn _ hn, h.sym.eq n m] at hz
    linarith only [hz]
  -- Since n fills the missing dimension over M, m annihilates the whole sum.
  have he : M ⊔ Submodule.span ℝ {n} = M ⊔ N := by
    apply Submodule.eq_of_le_of_finrank_eq
      (sup_le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hn) _)
    rw [Submodule.finrank_sup_span_singleton hnM, hM.2, hs]
  have hp : m ∈ ann Q (M ⊔ N) := by
    change M ⊔ N ≤ LinearMap.ker (Q m)
    rw [← he]
    exact sup_le (hM.1 _ hm) ((Submodule.span_singleton_le_iff_mem _ _).mpr hmn)
  rw [ann_sup, ann_maxIso h hN] at hp
  exact Or.inr (N.add_mem hp.2 hn)

private lemma iso_sum_odd (h : Split Q d) {K M N : P I} (hK : MaxIso Q d K)
    (hM : MaxIso Q d M) (hN : MaxIso Q d N) (hs : finrank ℝ (M ⊔ N : P I) = d+2) :
    finrank ℝ (K ⊓ M : P I) + finrank ℝ (K ⊓ N : P I) =
      2 * finrank ℝ (K ⊓ (M ⊓ N) : P I) + 1 := by
  have hd : finrank ℝ (K ⊓ (M ⊔ N) : P I) = finrank ℝ (K ⊓ (M ⊓ N) : P I) + 1 := by
    have e := ann_finrank h.nd (K ⊔ (M ⊔ N))
    rw [ann_sup, ann_sup, ann_maxIso h hK, ann_maxIso h hM, ann_maxIso h hN, h.dim] at e
    have := K.finrank_sup_add_finrank_inf_eq (M ⊔ N)
    have := hK.2
    omega
  have he : (K ⊓ M) ⊔ (K ⊓ N) = K ⊓ (M ⊔ N) := by
    refine le_antisymm (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)) ?_
    rcases iso_side h hK.1 hM hN hs with hl | hl
    · exact (le_inf inf_le_left hl).trans le_sup_left
    · exact (le_inf inf_le_left hl).trans le_sup_right
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, he, ← inf_inf_distrib_left, hd]
  omega

lemma iso_color (h : Split Q d) : ∃ f : P I → Bool, ∀ M N : P I, MaxIso Q d M → MaxIso Q d N →
    f M = f N → M ≠ N → finrank ℝ (M ⊓ N : P I) + 2 ≤ d+1 := by
  obtain ⟨K,hK⟩ := h.max
  refine ⟨fun M => decide (finrank ℝ (K ⊓ M : P I) % 2 = 0), ?_⟩
  intro M N hM hN hc hne
  by_contra! hbad
  have hs : finrank ℝ (M ⊔ N : P I) = d+2 := by
    have hlt : M ⊓ N < M := inf_lt_left.mpr fun hl =>
      hne (Submodule.eq_of_le_of_finrank_eq hl (hM.2.trans hN.2.symm))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := M.finrank_sup_add_finrank_inf_eq N
    have := hM.2
    have := hN.2
    omega
  have := iso_sum_odd h hK hM hN hs
  rw [decide_eq_decide] at hc
  omega
end Erdos1083.Inc
