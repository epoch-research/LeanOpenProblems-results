import Submission.E571.ShortLinks
import Submission.E571.FourBond
import Submission.E571.Sampling
import Submission.E571.FullCount
import Submission.E571.GrowthStep

/-!
# Clean powers at all rational Turán exponents

Fix an avoiding countersequence at the excess β. The path tests are obtained
first, using all the remaining joins to restart from a long socket. The flag
induction then runs *forward* over prefixes, and in each prefix by *decreasing*
size of the region. A cut-side growth experiment therefore uses lower-prefix
rarity on its pinned fibers and already proved larger-region rarity for the
newly exposed component. The threshold of a rare flag does not depend on the
deletion errors in the path tests. The full tree count finally contradicts the
root budget, at equality of the exponents.
-/
noncomputable section
open SimpleGraph Function Filter Finset
open scoped Classical
namespace Erdos571.Upper
namespace HostSeq
variable {β : ℝ} (H : HostSeq β)

/-- All short path tests for the prescribed kernel, with the two genuinely short
scaffold lengths handled before the inductive padding step. -/
theorem light_of_avoiding {k N : ℕ} (hk : 2 ≤ k) (ds : List Engel.Digit)
    (avoid : ∀ i v, ¬(Kernel.family ds).FullAmple k (H.G i) N v) :
    ∀ j ≤ k, H.Light j := by
  apply H.light_le_of_thin_links
  · intro m hm hm'
    obtain ⟨A,hA⟩ := H.long_socket_input (by omega : 0 < k) ds avoid m hm hm'
    exact H.thin_of_rare_link hA
  · exact fun _ => H.thin_two_of_no_fullAmple _ hk avoid
  · intro hs even arm
    by_cases long : 6 ≤ k
    · exact H.thin_three_of_six_le _ long arm avoid
    obtain ⟨m, hm⟩ := even
    have h4 : k = 4 := by omega
    rw [h4] at avoid
    exact H.thin_three_of_four_bonds _ arm avoid

end HostSeq
namespace Kernel

private def Regions {β : ℝ} (H : HostSeq β) (k : ℕ) (K : Kernel) : Prop :=
  ∀ I, K.Region I → ∀ σ, K.Decoration I σ → K.FlagRare k H I σ

private def Sockets {β : ℝ} (H : HostSeq β) (k : ℕ) (K : Kernel) : Prop :=
  ∀ {X : Type} [Finite X] {F : SimpleGraph X} {p : K.A → X}, SocketScaffold K F p →
    ∃ A, H.Rare F (fun i f => K.FullAmple k (H.G i) A (f ∘ p))

private theorem regions_join {β : ℚ} (H : HostSeq (β : ℝ)) {k : ℕ} (hk : 2 ≤ k)
    (light : ∀ j ≤ k, H.Light j) (K : Kernel) (s : Engel.Digit)
    (bal : (K.join s.val s.prop).CutBalanced β k) (start : Sockets H k (K.join s.val s.prop))
    (child : Regions H k K) : Regions H k (K.join s.val s.prop) := by
  let P := K.join s.val s.prop
  intro T
  refine Finset.strongDownwardInduction (p := fun I : Finset P.A => P.Region I →
    ∀ σ, P.Decoration I σ → P.FlagRare k H I σ) (n := Fintype.card P.A) ?_ T T.card_le_univ
  intro I larger _ hI σ hσ
  rcases K.flagRare_or_cutSide s.prop H hk hI hσ start child with done | ⟨_,_,v,u,g,hlow⟩
  · exact done
  · have cut := CutBalanced.bound P bal g.boundary
    refine g.flagRare_of_growth hk hI hσ (by exact_mod_cast cut) (hasSelection _) ?_ hlow ?_
    · exact P.pathTests_of_light k H _ (P.side_isTree (by omega) g.boundary) light
    · intro J
      exact larger (I ∪ J.val).card_le_univ (g.ssubset_union J.prop.2.2)
        (g.region_union hI J.prop.1 J.prop.2.2) _ (g.decoration_shift hσ J.prop.2.2)

private theorem regions_prefix {β : ℚ} (hb : 0 < β) (hh : β ≤ 1/2) (H : HostSeq (β : ℝ))
    {N : ℕ} (avoid : ∀ i v, ¬(finalKernel β hb).FullAmple (Engel.k β) (H.G i) N v)
    (light : ∀ j ≤ Engel.k β, H.Light j) (ds : List Engel.Digit) :
    ds <+: Engel.digits β hb → Regions H (Engel.k β) (family ds) := by
  have hk := Engel.two_le_k hb hh
  induction ds using List.reverseRecOn with
  | nil =>
    intro _ I hI
    obtain ⟨x,hx⟩ := hI.nonempty
    exact (not_cell_base x (hI.cells x hx)).elim
  | append_singleton pre s ih =>
    intro hp
    have bal := cutBalanced_of_prefix hb hp
    have socket : Sockets H (Engel.k β) (family (pre ++ [s])) :=
      fun sc => prefix_socket H (by omega) hp avoid sc
    rw [family_snoc] at bal socket ⊢
    exact regions_join H hk light (family pre) s bal socket
      (ih ((List.prefix_append pre [s]).trans hp))

end Kernel

/-- The sparse range is realized by an actual fixed connected rooted graph,
with the upper bound at every fixed clean power. -/
theorem low_clean_powers : Erdos571.LowCleanPowers := by
  intro β hb hh
  apply Kernel.final_realizedByCleanPowers_of_no_avoiding β hb hh
  intro N H avoid
  let ds := Engel.digits β hb
  let K := Kernel.finalKernel β hb
  let k := Engel.k β
  have hk : 2 ≤ k := Engel.two_le_k hb hh
  have light : ∀ j ≤ k, H.Light j := H.light_of_avoiding hk ds avoid
  have bal : β * K.physicalEdges k = K.bonds := Kernel.final_exact β hb
  refine K.false_of_final_tests hk H (by exact_mod_cast bal) avoid (hasSelection _) ?_ ?_
  · exact K.pathTests_of_light k H _ (K.fullSide_isTree (by omega)) light
  · intro J hJ _
    exact Kernel.regions_prefix hb hh H avoid light ds (by rfl) J hJ id (K.decoration_id _)

end Erdos571.Upper
