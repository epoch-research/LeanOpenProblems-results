import Submission.ConflictThetaHomEquiv

/-!
# The bad-cycle interface for simultaneous theta selection

A graph homomorphism is good if it is injective and its used vertices and
physical edges have no conflicts.  We show that the bad paired-walk count
is bounded by the number of non-good homomorphisms from the even cycle.
Consequently, an appropriate global bad-cycle estimate implies a jointly
clean theta.  The density-dependent bad-cycle estimate itself is not
assumed or proved in this module.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ConflictWalkAverage

open E571EdgeConflict E571VertexEdgeConflict E571ThetaFamily
open E571ConflictFiberAverage E571ConflictJointPaths E571ConflictThetaPaths

/-- A graph homomorphism is good when it is injective and simultaneously
vertex/edge-conflict-free.  Only distinct physical vertices and edges need
be nonconflicting. -/
def JointGoodHom {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop) (h : F →g G) : Prop :=
  Function.Injective h ∧
  (∀ a b, a ≠ b → ¬ RV (h a) (h b)) ∧
  (∀ a b c d, F.Adj a b → F.Adj c d → s(h a,h b) ≠ s(h c,h d) →
    ¬ RE s(h a,h b) s(h c,h d))

/-- Restricting a jointly good homomorphism along a graph copy preserves
goodness. -/
theorem jointGoodHom_precomp_copy {U W V : Type*}
    (F : SimpleGraph U) (H : SimpleGraph W) (G : SimpleGraph V)
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (i : F.Copy H) (h : H →g G) (hgood : JointGoodHom H G RV RE h) :
    JointGoodHom F G RV RE (h.comp i.toHom) := by
  refine ⟨hgood.1.comp i.injective, ?_, ?_⟩
  · intro a b hab
    exact hgood.2.1 (i a) (i b) (i.injective.ne hab)
  · intro a b c d hab hcd hne
    exact hgood.2.2 (i a) (i b) (i c) (i d)
      (i.toHom.map_adj hab) (i.toHom.map_adj hcd) hne

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each thread is injectively represented in the two-branch theta. -/
theorem thetaThread_injective (k : ℕ) (hk : 2 ≤ k) (i : Fin 2) :
    Function.Injective (thread k hk 2 i) := by
  intro u v h
  exact ((thread_eq_iff k hk 2 i i u v).mp h).1

/-- Every restriction of a good theta homomorphism to a thread is a
simple and jointly clean path map. -/
theorem jointGoodHom_thread_simple (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (h : (theta k hk 2) →g G)
    (hgood : JointGoodHom (theta k hk 2) G RV RE h) (i : Fin 2) :
    JointSimple RV RE k (fun u => h (thread k hk 2 i u)) := by
  refine ⟨hgood.1.comp (thetaThread_injective k hk i), ?_, ?_⟩
  · intro u v huv
    exact hgood.2.1 _ _ ((thetaThread_injective k hk i).ne huv)
  · intro u v s t huv hst hne
    apply hgood.2.2 (thread k hk 2 i u) (thread k hk 2 i v)
      (thread k hk 2 i s) (thread k hk 2 i t)
    · exact (theta_adj_iff k hk 2 _ _).mpr ⟨i,u,v,huv,rfl,rfl⟩
    · exact (theta_adj_iff k hk 2 _ _).mpr ⟨i,s,t,hst,rfl,rfl⟩
    · exact hne

/-- Restrictions of a good theta homomorphism to two different threads
are jointly compatible. -/
theorem jointGoodHom_threads_compatible (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (h : (theta k hk 2) →g G)
    (hgood : JointGoodHom (theta k hk 2) G RV RE h) (i j : Fin 2) (hij : i ≠ j) :
    JointCompatible RV RE k (fun u => h (thread k hk 2 i u))
      (fun u => h (thread k hk 2 j u)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v heq
    have heq' := hgood.1 heq
    obtain ⟨huv, hcase⟩ := (thread_eq_iff k hk 2 i j u v).mp heq'
    exact ⟨huv, hcase.resolve_right hij⟩
  · intro u v s t huv hst hne
    apply hgood.2.2 (thread k hk 2 i u) (thread k hk 2 i v)
      (thread k hk 2 j s) (thread k hk 2 j t)
    · exact (theta_adj_iff k hk 2 _ _).mpr ⟨i,u,v,huv,rfl,rfl⟩
    · exact (theta_adj_iff k hk 2 _ _).mpr ⟨j,s,t,hst,rfl,rfl⟩
    · exact hne
  · intro u v hne
    have hpat : thread k hk 2 i u ≠ thread k hk 2 j v := fun he => hne (congrArg h he)
    exact hgood.2.1 _ _ hpat

/-- If the homomorphism associated with a pair of walks is good, then that
ordered pair is not bad in the averaging criterion. -/
theorem pair_not_bad_of_jointGoodHom (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (ab : EqualEndpointPair (endpoints G k))
    (hgood : JointGoodHom (theta k hk 2) G RV RE (thetaHomOfPair G k hk ab)) :
    ¬ JointBad RV RE k (fun w : KWalk G k => w.val) ab.val.1 ab.val.2 := by
  classical
  let h := thetaHomOfPair G k hk ab
  have hp0 : (fun u => h (thread k hk 2 0 u)) = ab.val.1.val := by
    funext u
    simpa [h, pairPaths] using thetaHomOfPair_thread G k hk ab 0 u
  have hp1 : (fun u => h (thread k hk 2 1 u)) = ab.val.2.val := by
    funext u
    simpa [h, pairPaths] using thetaHomOfPair_thread G k hk ab 1 u
  have hsimple0 := jointGoodHom_thread_simple G RV RE k hk h hgood 0
  have hsimple1 := jointGoodHom_thread_simple G RV RE k hk h hgood 1
  have hcompat := jointGoodHom_threads_compatible G RV RE k hk h hgood 0 1 (by decide)
  rw [hp0] at hsimple0
  rw [hp1] at hsimple1
  rw [hp0, hp1] at hcompat
  have hne : ab.val.1 ≠ ab.val.2 := by
    intro heq
    let u : Fin (k+1) := ⟨1, by omega⟩
    have hthread : thread k hk 2 0 u ≠ thread k hk 2 1 u := by
      intro hh
      have hc := (thread_eq_iff k hk 2 0 1 u u).mp hh
      rcases hc.2 with hend | h01
      · rcases hend with h0 | hk'
        · change 1 = 0 at h0
          omega
        · change 1 = k at hk'
          omega
      · have hv := congrArg Fin.val h01
        norm_num at hv
    have himages : h (thread k hk 2 0 u) = h (thread k hk 2 1 u) := by
      have hw : ab.val.1.val u = ab.val.2.val u := congrArg (fun w : KWalk G k => w.val u) heq
      have h0 := congrFun hp0 u
      have h1 := congrFun hp1 u
      exact h0.trans (hw.trans h1.symm)
    exact hthread (hgood.1 himages)
  intro hb
  rcases hb with heq | hbad
  · exact hne heq
  · exact hbad ⟨hsimple0, hsimple1, hcompat⟩

/-- Conversely, a nonbad pair gives a good two-branch theta homomorphism
when the vertex and edge relations are symmetric. -/
theorem jointGoodHom_of_pair_not_bad
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (ab : EqualEndpointPair (endpoints G k))
    (hnot : ¬ JointBad RV RE k (fun w : KWalk G k => w.val) ab.val.1 ab.val.2) :
    JointGoodHom (theta k hk 2) G RV RE (thetaHomOfPair G k hk ab) := by
  classical
  have hpair : JointSimple RV RE k ab.val.1.val ∧ JointSimple RV RE k ab.val.2.val ∧
      JointCompatible RV RE k ab.val.1.val ab.val.2.val := by
    by_contra h
    exact hnot (Or.inr h)
  have hsimple (i : Fin 2) : JointSimple RV RE k (pairPaths G k ab i) := by
    fin_cases i
    · simpa [pairPaths] using hpair.1
    · simpa [pairPaths] using hpair.2.1
  have h01 : JointCompatible RV RE k (pairPaths G k ab 0) (pairPaths G k ab 1) := by
    simpa [pairPaths] using hpair.2.2
  have hcompat (i j : Fin 2) (hij : i ≠ j) :
      JointCompatible RV RE k (pairPaths G k ab i) (pairPaths G k ab j) := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · exact jointCompatible_symm RV RE hsymV hsymE k _ _ h01
    · exact (hij rfl).elim
  let h := thetaHomOfPair G k hk ab
  have hinj : Function.Injective h := by
    intro x y hxy
    obtain ⟨i,u,rfl⟩ := theta_vertices_covered k hk 2 (by decide) x
    obtain ⟨j,v,rfl⟩ := theta_vertices_covered k hk 2 (by decide) y
    change thetaHomOfPair G k hk ab (thread k hk 2 i u) =
      thetaHomOfPair G k hk ab (thread k hk 2 j v) at hxy
    rw [thetaHomOfPair_thread, thetaHomOfPair_thread] at hxy
    by_cases hij : i = j
    · subst j
      exact congrArg (thread k hk 2 i) ((hsimple i).1 hxy)
    · obtain ⟨huv, hend⟩ := (hcompat i j hij).1.1 u v hxy
      exact (thread_eq_iff k hk 2 i j u v).mpr ⟨huv, Or.inl hend⟩
  refine ⟨hinj, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨i,u,rfl⟩ := theta_vertices_covered k hk 2 (by decide) x
    obtain ⟨j,v,rfl⟩ := theta_vertices_covered k hk 2 (by decide) y
    have hne := hinj.ne hxy
    change thetaHomOfPair G k hk ab (thread k hk 2 i u) ≠
      thetaHomOfPair G k hk ab (thread k hk 2 j v) at hne
    change ¬ RV (thetaHomOfPair G k hk ab (thread k hk 2 i u))
      (thetaHomOfPair G k hk ab (thread k hk 2 j v))
    simp only [thetaHomOfPair_thread] at hne ⊢
    by_cases hij : i = j
    · subst j
      have huv : u ≠ v := fun heq => hne (congrArg (pairPaths G k ab i) heq)
      exact (hsimple i).2.1 u v huv
    · exact (hcompat i j hij).2 u v hne
  · intro x y z w hxy hzw hne
    obtain ⟨i,u,v,huv,rfl,rfl⟩ := (theta_adj_iff k hk 2 x y).mp hxy
    obtain ⟨j,s,t,hst,rfl,rfl⟩ := (theta_adj_iff k hk 2 z w).mp hzw
    change s(thetaHomOfPair G k hk ab (thread k hk 2 i u),
      thetaHomOfPair G k hk ab (thread k hk 2 i v)) ≠
      s(thetaHomOfPair G k hk ab (thread k hk 2 j s),
      thetaHomOfPair G k hk ab (thread k hk 2 j t)) at hne
    change ¬ RE s(thetaHomOfPair G k hk ab (thread k hk 2 i u),
      thetaHomOfPair G k hk ab (thread k hk 2 i v))
      s(thetaHomOfPair G k hk ab (thread k hk 2 j s),
      thetaHomOfPair G k hk ab (thread k hk 2 j t))
    simp only [thetaHomOfPair_thread] at hne ⊢
    by_cases hij : i = j
    · subst j
      exact (hsimple i).2.2 u v s t huv hst hne
    · exact (hcompat i j hij).1.2 u v s t huv hst hne

/-- A theta homomorphism is good if its transport to the isomorphic cycle
is good. -/
theorem thetaGood_of_cycleGood (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (h : (theta k hk 2) →g G)
    (hgood : JointGoodHom (cycleGraph (2*k)) G RV RE (thetaHomEquivCycleHom G k hk h)) :
    JointGoodHom (theta k hk 2) G RV RE h := by
  have ht := jointGoodHom_precomp_copy (theta k hk 2) (cycleGraph (2*k)) G RV RE
    (cycleIsoThetaTwo k hk).symm.toCopy (thetaHomEquivCycleHom G k hk h) hgood
  change JointGoodHom (theta k hk 2) G RV RE
    ((thetaHomEquivCycleHom G k hk).symm (thetaHomEquivCycleHom G k hk h)) at ht
  simpa only [Equiv.symm_apply_apply] using ht

/-- A good theta homomorphism transports to a good homomorphism from the
isomorphic cycle. -/
theorem cycleGood_of_thetaGood (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) (hk : 2 ≤ k) (h : (theta k hk 2) →g G)
    (hgood : JointGoodHom (theta k hk 2) G RV RE h) :
    JointGoodHom (cycleGraph (2*k)) G RV RE (thetaHomEquivCycleHom G k hk h) := by
  exact jointGoodHom_precomp_copy (cycleGraph (2*k)) (theta k hk 2) G RV RE
    (cycleIsoThetaTwo k hk).toCopy h hgood

/-- Bad homomorphisms from the `2k`-cycle; non-injective maps are included. -/
abbrev BadCycleHom (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) :=
  {h : (cycleGraph (2*k)) →g G // ¬ JointGoodHom (cycleGraph (2*k)) G RV RE h}

/-- Actual number of bad labelled cycle homomorphisms. -/
noncomputable def badCycleHomCount (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (k : ℕ) : ℕ := Fintype.card (BadCycleHom G RV RE k)

/-- Every bad equal-endpoint pair determines a distinct bad homomorphic
cycle.  This is a comparison of actual cardinalities, not a postulated
estimate. -/
theorem badPairedWalks_le_badCycleHomCount
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop) (k : ℕ) (hk : 2 ≤ k) :
    badPairedWalks G RV RE k ≤ badCycleHomCount G RV RE k := by
  classical
  let Bad := JointBad RV RE k (fun w : KWalk G k => w.val)
  let E := (pairedWalksEquivThetaHom G k hk).trans (thetaHomEquivCycleHom G k hk)
  let f : BadEqualEndpointPair (endpoints G k) Bad → BadCycleHom G RV RE k := fun ab =>
    ⟨E ⟨ab.val,ab.property.1⟩, by
      intro hg
      have hc : JointGoodHom (cycleGraph (2*k)) G RV RE
          (thetaHomEquivCycleHom G k hk (thetaHomOfPair G k hk ⟨ab.val,ab.property.1⟩)) := hg
      have ht := thetaGood_of_cycleGood G RV RE k hk (thetaHomOfPair G k hk ⟨ab.val,ab.property.1⟩) hc
      exact pair_not_bad_of_jointGoodHom G RV RE k hk ⟨ab.val,ab.property.1⟩ ht ab.property.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hh : E ⟨a.val,a.property.1⟩ = E ⟨b.val,b.property.1⟩ := congrArg Subtype.val hab
    have hh' := E.injective hh
    have hval : a.val = b.val := congrArg (fun z : EqualEndpointPair (endpoints G k) => z.val) hh'
    exact Subtype.ext hval
  have hc := Fintype.card_le_of_injective f hinj
  calc
    badPairedWalks G RV RE k = Fintype.card (BadEqualEndpointPair (endpoints G k) Bad) := by
      convert! badPairedWalks_eq_card G RV RE k
    _ ≤ badCycleHomCount G RV RE k := by
      convert! hc

/-- With symmetric relations, every bad cycle homomorphism comes from a
bad paired walk; together with the preceding injection this identifies the
counts exactly. -/
theorem badCycleHomCount_le_badPairedWalks
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (k : ℕ) (hk : 2 ≤ k) :
    badCycleHomCount G RV RE k ≤ badPairedWalks G RV RE k := by
  classical
  let Bad := JointBad RV RE k (fun w : KWalk G k => w.val)
  let E := (pairedWalksEquivThetaHom G k hk).trans (thetaHomEquivCycleHom G k hk)
  let f : BadCycleHom G RV RE k → BadEqualEndpointPair (endpoints G k) Bad := fun h =>
    let ab := E.symm h.val
    ⟨ab.val, ab.property, by
      by_contra hnot
      have ht := jointGoodHom_of_pair_not_bad G RV RE hsymV hsymE k hk ab hnot
      have hc := cycleGood_of_thetaGood G RV RE k hk (thetaHomOfPair G k hk ab) ht
      change JointGoodHom (cycleGraph (2*k)) G RV RE (E ab) at hc
      rw [Equiv.apply_symm_apply] at hc
      exact h.property hc⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hp : (E.symm a.val).val = (E.symm b.val).val :=
      congrArg (fun z : BadEqualEndpointPair (endpoints G k) Bad => z.val) hab
    have hp' : E.symm a.val = E.symm b.val := Subtype.ext hp
    exact Subtype.ext (E.symm.injective hp')
  have hc := Fintype.card_le_of_injective f hinj
  calc
    badCycleHomCount G RV RE k ≤ Fintype.card (BadEqualEndpointPair (endpoints G k) Bad) := by
      convert! hc
    _ = badPairedWalks G RV RE k := by
      symm
      convert! badPairedWalks_eq_card G RV RE k

/-- For symmetric conflicts, the bad-walk and bad-cycle-homomorphism counts
are exactly equal. -/
theorem badPairedWalks_eq_badCycleHomCount
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE) (k : ℕ) (hk : 2 ≤ k) :
    badPairedWalks G RV RE k = badCycleHomCount G RV RE k :=
  Nat.le_antisymm (badPairedWalks_le_badCycleHomCount G RV RE k hk)
    (badCycleHomCount_le_badPairedWalks G RV RE hsymV hsymE k hk)

/-- A small global bad-cycle fraction yields a simultaneously clean theta
of any branch count.  In particular, this theorem isolates the exact
bad-cycle estimate that remains to be proved from density and local
conflict bounds. -/
theorem joint_theta_of_few_bad_cycle_homs
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (hfew : (p-1)*badCycleHomCount G RV RE k < Fintype.card ((cycleGraph (2*k)) →g G)) :
    JointCleanCopy G RV RE (theta k hk p) := by
  have hbad := badPairedWalks_le_badCycleHomCount G RV RE k hk
  have htot := totalPairedWalks_eq_cycleHom_card G k hk
  apply joint_theta_of_few_bad_paired_walks G RV RE hsymV hsymE k hk p hp
  rw [htot]
  exact (Nat.mul_le_mul_left (p-1) hbad).trans_lt hfew

/-- Contrapositive: theta avoidance forces at least a `1/(p-1)` fraction
of homomorphic even cycles to be bad. -/
theorem many_bad_cycle_homs_of_joint_theta_free
    (RV : V → V → Prop) (RE : Sym2 V → Sym2 V → Prop)
    (hsymV : Std.Symm RV) (hsymE : Std.Symm RE)
    (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 2 ≤ p)
    (hfree : ¬ JointCleanCopy G RV RE (theta k hk p)) :
    Fintype.card ((cycleGraph (2*k)) →g G) ≤ (p-1)*badCycleHomCount G RV RE k := by
  by_contra h
  have hfew : (p-1)*badCycleHomCount G RV RE k < Fintype.card ((cycleGraph (2*k)) →g G) := by
    omega
  exact hfree (joint_theta_of_few_bad_cycle_homs G RV RE hsymV hsymE k hk p hp hfew)

end E571ConflictWalkAverage
