import Submission.Erdos713.HeavyBook
import Submission.Erdos713.DirtyWalks
import Submission.Erdos713.WalkBudget

/-! # A stability profile from a bounded-link graph -/
namespace Lac713
namespace Stability

open scoped Classical
noncomputable section
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem walk_eq_cn (H : SimpleGraph V) [DecidableRel H.Adj] (x z : V) :
    walkCommon H x z = cn H x z := by
  classical
  ext y
  simp [cn]

private theorem walkCodeg_eq_cn (H : SimpleGraph V) [DecidableRel H.Adj] (x z : V) :
    walkCodeg H x z = (cn H x z).card := congrArg _ (walk_eq_cn H x z)

omit [DecidableEq V] in
private theorem dirty_swap (H : SimpleGraph V) (L : ℕ) {x z : V} (hd : DirtyPair H L z x) :
    DirtyPair H L x z := by
  have hs : walkCommon H z x = walkCommon H x z := by ext; simp [and_comm]
  rcases hd with he | hh | ⟨y, hy, w, hw, hne, hl⟩
  · exact .inl he.symm
  · right; left
    simpa only [walkCodeg, hs] using hh
  · exact .inr (.inr ⟨y, hs ▸ hy, w, hs ▸ hw, hne, hl⟩)

/-- The natural profile in a graph, using intrinsic codegree at threshold `L`. -/
def linkProfile (H : SimpleGraph V) [DecidableRel H.Adj] (L : ℕ) : Profile H L where
  clean x z := ¬ DirtyPair H L x z
  symm _ _ h hz := h (dirty_swap _ _ hz)
  tube y x := (H.neighborFinset x).filter fun v => v = y ∨ L ≤ (cn H y v).card
  in_nbr _ _ := Finset.filter_subset ..
  high _ _ _ hN hL := Finset.mem_filter.mpr ⟨hN, .inr hL⟩
  capture x z hclean y hy v hv := by
    refine Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hv).1, ?_⟩
    by_cases he : v = y
    · exact .inl he
    · right
      by_contra! hlt
      apply hclean
      exact .inr (.inr ⟨y, (walk_eq_cn H x z).symm ▸ hy, v, (walk_eq_cn H x z).symm ▸ hv,
        he, (walkCodeg_eq_cn H y v) ▸ hlt⟩)

/-- The bad mass of the profile is bounded by the real-valued dirty-walk estimate. -/
theorem linkProfile_badMass (H : SimpleGraph V) [DecidableRel H.Adj] {k L : ℕ}
    (hk : k+1<L) (hcov : DirtyLinkCover H k) :
    badMass H (linkProfile H L).clean ≤ degSum H * (1+k+(k+k*L)*L) := by
  classical
  have h := dirtyWalks_le H hk hcov
  have hdec : (fun x z => Classical.propDecidable (H.Adj x z)) = (inferInstance : DecidableRel H.Adj) := Subsingleton.elim _ _
  rw [hdec] at h
  have h' : (∑ x, ∑ z, (if DirtyPair H L x z then (walkCodeg H x z : ℝ) else 0)) ≤
      (∑ x, (H.degree x : ℝ)) * (1+k+(k+k*L)*L) := by exact_mod_cast h
  convert h' using 1
  · unfold badMass linkProfile
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro z _
    by_cases hd : DirtyPair H L x z <;> simp [hd, walkCodeg_eq_cn]
  · rfl

private theorem tube_card_le (H : SimpleGraph V) [DecidableRel H.Adj] (L : ℕ) (x y : V) :
    ((linkProfile H L).tube y x).card ≤ 1 + (heavyLinkSide H x y L).card := by
  classical
  have h : (linkProfile H L).tube y x ⊆ insert y (heavyLinkSide H x y L) := by
    intro v hv
    obtain ⟨hadj, hh⟩ := Finset.mem_filter.mp hv
    by_cases he : v = y
    · exact Finset.mem_insert.mpr (.inl he)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨hadj, he, hh.resolve_left he⟩))
  exact (Finset.card_le_card h).trans ((Finset.card_insert_le ..).trans_eq (Nat.add_comm _ _))

/-- Trim edges with heavy endpoints and obtain a profile with controlled mass,
degree loss, and paired tube sizes. -/
theorem exists_linkProfile (G : SimpleGraph V) [DecidableRel G.Adj] {b L : ℕ}
    (hL : 2*(b+1)+2 ≤ L) (hbook : ∀ x y, G.Adj x y → ¬∃ B : LinkBook G x y (b+1), B.Strict) :
    ∃ H : SimpleGraph V, ∃ dH : DecidableRel H.Adj, letI := dH; ∃ P : Profile H L,
      H ≤ G ∧ degSum G - degSum H ≤ (b:ℝ) / L * degSum G ∧
      badMass H P.clean ≤ degSum H * (1+2*b+(2*b+2*b*L)*L) ∧
      ∀ y x, H.Adj y x → ((P.tube y x).card : ℝ) + (P.tube x y).card ≤ (b : ℝ)+2 := by
  classical
  let H := trimHeavyEdges G L
  let dH : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  let _ := dH
  have hle : H ≤ G := trimHeavyEdges_le G L
  have hk : 2*b+1 < L := by omega
  have hcv : DirtyLinkCover H (2*b) := by
    intro x y hxy
    obtain ⟨Z, hZ, hhit⟩ := strictLink_exists_cover G (hbook x y (hle hxy))
    exact ⟨Z, hZ, fun w z hxw hwz hzy hw hz => hhit w z (hle hxw) hw (hle hzy.symm) hz (hle hwz)⟩
  refine ⟨H, dH, linkProfile H L, hle, ?_, ?_, ?_⟩
  · have hmass := heavyEdgeNbrs_mass_le G hL hbook
    have hr : (L:ℝ) * (∑ y, ((heavyEdgeNbrs G y L).card : ℝ)) ≤ (b : ℝ) * degSum G := by
      unfold degSum
      exact_mod_cast hmass
    have heq : degSum H + (∑ y, ((heavyEdgeNbrs G y L).card : ℝ)) = degSum G := by
      unfold degSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hd : H.degree y + (heavyEdgeNbrs G y L).card = G.degree y := by
        first | exact degree_trimHeavyEdges_add G L y | (
          convert degree_trimHeavyEdges_add G L y using 2
          congr 1
          exact Subsingleton.elim _ _)
      exact_mod_cast hd
    have hLpos : (0:ℝ) < L := by exact_mod_cast (by omega : 0<L)
    have he := (eq_sub_iff_add_eq).mpr (by linarith :
      (∑ y, ((heavyEdgeNbrs G y L).card : ℝ)) + degSum H = degSum G)
    rw [← he, div_mul_eq_mul_div]
    exact (le_div_iff₀ hLpos).mpr (by linarith)
  · simpa only [Nat.cast_mul, Nat.cast_ofNat] using linkProfile_badMass H hk hcv
  · intro y x hyx
    have hbook' := hbook x y (hle hyx.symm)
    have ht := trimmed_heavyLinkSide_add_le G H hL (le_refl _) hbook'
    have ha := tube_card_le H L x y
    have hb := tube_card_le H L y x
    exact_mod_cast (by omega : ((linkProfile H L).tube y x).card + ((linkProfile H L).tube x y).card ≤ b+2)

end
end Stability
end Lac713
