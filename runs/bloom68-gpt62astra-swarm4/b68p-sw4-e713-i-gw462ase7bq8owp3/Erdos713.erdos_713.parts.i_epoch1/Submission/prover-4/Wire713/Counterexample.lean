import Submission.Wire713.Endgame
import Submission.Wire713.CleanCertificate
import Submission.Wire713.SkReady
import Submission.Wire713.SeedLift

/-! # The counterexample to the proposed pure-power equivalent

The graphs `X r` are ordinary finite bipartite graphs. The affine polarity
construction gives a leading coefficient at least `sqrt (s r) / 2` along
peak orders. For an appropriate fixed `r`, a host close to that coefficient
at a large midpoint would have a dense quotient seed; the seed lifts to a
copy of the very graph the host forbids. `Endgame` turns the resulting strict
midpoint gap into the failure of every pure-power equivalent.
-/

open SimpleGraph Filter
namespace Wire713

private theorem contained_biclique {A : Type*} [Fintype A] {H : SimpleGraph A} (hb : H.IsBipartite) :
    H ⊑ completeBipartiteGraph (Fin (Fintype.card A)) (Fin (Fintype.card A)) := by
  classical
  obtain ⟨c⟩ := hb
  let e := Fintype.equivFin A
  let f (x : A) : Fin (Fintype.card A) ⊕ Fin (Fintype.card A) :=
    if c x = 0 then .inl (e x) else .inr (e x)
  have recover (x : A) : Sum.elim id id (f x) = e x := by dsimp only [f]; split <;> rfl
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro v w h
    have hn : ¬ (c v = 0 ↔ c w = 0) := fun he ↦ c.valid h (Fin.fin_two_eq_of_eq_zero_iff he)
    by_cases hv : c v = 0 <;> by_cases hw : c w = 0 <;> simp_all [f]
  · intro v w h
    exact e.injective ((recover v).symm.trans ((congrArg (Sum.elim id id) h).trans (recover w)))

/-- Concrete ordinary-host cleaning: an oriented skeleton with fresh books
at all its point-shore roots would embed the whole forbidden graph. -/
theorem cleanRows_X : Endgame.CleanRows := by
  classical
  obtain ⟨K,hK,hcert⟩ := Clean.clean_certificate.{0}
  refine ⟨K,hK,?_⟩
  intro r hr
  let h := Fintype.card (XVert r)
  have hh : 1 ≤ h := Fintype.card_pos_iff.mpr ⟨XVert.old (.tab (0,0))⟩
  have hb : 1 ≤ budget r := by unfold budget; omega
  obtain ⟨M,W,hclean⟩ := hcert r (budget r) (t r) h (by omega) hb hh
  refine ⟨M,W,?_⟩
  filter_upwards [hclean] with n hcleanN
  intro G hfree
  apply hcleanN G (Fintype.card_fin n) (fun hk ↦ hfree ((contained_biclique (X_isBipartite r)).trans hk))
  intro H hHG A B hf ready
  obtain ⟨f,hmid⟩ := skReady (by omega : 10 ≤ r) ready
  exact hfree ((X_of_fresh f (fun m ↦ hf _ (hmid m))).mono_right hHG)

/-- The seed provided by stability is in the actual dense cell graph of the
host, with enough unused bags and enough sheets per bag to lift the pattern. -/
theorem liftsSeeds_X : Endgame.LiftsSeeds := by
  classical
  intro n r hr G d τ B S R
  exact X_of_K22_or_F (C := fun i:S ↦ B.C i.val) (J := B.graph.induce S) hr
    (WireCell.denseCells_of_edgeDensity R.dense) R.size_lower (fun i _ ↦ R.min_degree i) R.disjoint R.seed

open scoped Classical in
/-- Failure of the claimed universal equivalent, for ordinary extremal numbers. -/
theorem not_all_bipartite_pure_power :
    ¬ (∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧
        Asymptotics.IsEquivalent atTop (fun n:ℕ ↦ (extremalNumber n G : ℝ))
          (fun n ↦ c*(n:ℝ)^α)) := Endgame.disproof_of_clean_seed cleanRows_X liftsSeeds_X

end Wire713
