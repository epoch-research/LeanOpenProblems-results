import Submission.TreeCountFamily

/-!
# Peeling and an extremal bound for the overlap family

Rooted powers are hereditary under injective graph homomorphisms.  The
minimum-degree count therefore gives a low-degree vertex in every nonempty
subgraph.  Deleting low-degree vertices yields an explicit integer nth-root
upper bound on the ordinary extremal number of the finite overlap family.
-/

open Finset
open scoped Classical

namespace E571TreeCount

variable {W V X : Type*} [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-- Injective graph homomorphisms transport rooted powers, including all
cross-copy overlap patterns and the distinctness of the labelled maps. -/
theorem hasPower_map (T : SimpleGraph W) (G : SimpleGraph V) (H : SimpleGraph X)
    (j : G.Copy H) (U : Finset W) (p : ℕ)
    (h : E571Rooted.HasRootedPower T G U p) : E571Rooted.HasRootedPower T H U p := by
  classical
  obtain ⟨root, fs, hfs, hmem⟩ := h
  let root' : W → X := fun w => j (root w)
  let fs' : Fin p → (W → X) := fun i w => j (fs i w)
  refine ⟨root', fs', ?_, ?_⟩
  · intro i k he
    apply hfs
    funext w
    exact j.injective (congrFun he w)
  · intro i
    obtain ⟨hinj, hadj, hroot⟩ := (E571Rooted.mem_rootedCopies T G U root (fs i)).mp (hmem i)
    apply (E571Rooted.mem_rootedCopies T H U root' (fs' i)).mpr
    refine ⟨?_, ?_, ?_⟩
    · exact j.injective.comp hinj
    · intro a b hab
      exact j.toHom.map_adj (hadj a b hab)
    · intro w hw
      exact congrArg j (hroot w hw)

/-- A finite-power-free graph with a nonempty support has a vertex below any
threshold whose `b`th power exceeds `p * |V|^(r-1)`. This also handles zero
roots: the support is nonempty, so the empty tuple contributes at most one. -/
theorem exists_low_degree_of_no_power (T : SimpleGraph W) (htree : T.IsTree)
    (G : SimpleGraph V) (R : Finset W) (p q : ℕ)
    (hfree : ¬ E571Rooted.HasRootedPower T G Rᶜ (p+1))
    (hlarge : p * (Fintype.card V)^(R.card-1) < q^T.edgeFinset.card)
    (hs : G.support.Nonempty) :
    ∃ v ∈ G.support, G.degree v ≤ Fintype.card W + q := by
  classical
  obtain ⟨v, hv⟩ := hs
  letI : Nonempty G.support := ⟨⟨v, hv⟩⟩
  by_contra hnone
  let H := G.induce G.support
  have hmin : ∀ w : G.support, Fintype.card W + q ≤ H.degree w := by
    intro w
    have hnot : ¬ G.degree w.1 ≤ Fintype.card W + q :=
      fun h => hnone ⟨w.1, w.2, h⟩
    rw [G.degree_induce_support]
    omega
  have hfree' : ¬ E571Rooted.HasRootedPower T H Rᶜ (p+1) := by
    intro h
    exact hfree (hasPower_map T H G (SimpleGraph.Copy.induce G G.support) Rᶜ (p+1) h)
  have hcount := min_degree_no_power_bound T htree H (Fintype.card W + q) hmin R p hfree'
  have hcount' : Fintype.card G.support * q^T.edgeFinset.card ≤
      p * (Fintype.card G.support)^R.card := by
    simpa using hcount
  have hmpos : 0 < Fintype.card G.support := Fintype.card_pos
  have hmle : Fintype.card G.support ≤ Fintype.card V := Fintype.card_subtype_le _
  have hpow : (Fintype.card G.support)^R.card ≤
      Fintype.card G.support * (Fintype.card V)^(R.card-1) := by
    cases hr : R.card with
    | zero => simp only [hr, Nat.zero_sub, pow_zero, mul_one]; omega
    | succ r =>
      simp only [hr, Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmle r)
  have hupper : p * (Fintype.card G.support)^R.card ≤
      Fintype.card G.support * (p * (Fintype.card V)^(R.card-1)) := by
    calc
      _ ≤ p * (Fintype.card G.support * (Fintype.card V)^(R.card-1)) :=
        Nat.mul_le_mul_left _ hpow
      _ = _ := by ring
  have hstrict := Nat.mul_lt_mul_of_pos_left hlarge hmpos
  exact (not_lt_of_ge (hcount'.trans hupper)) hstrict

/-- Vertex degree does not depend on which finite enumeration of its
neighbourhood is used. -/
theorem degree_fintype_irrel (G : SimpleGraph V) (v : V)
    (i₁ i₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v i₁ = @SimpleGraph.degree V G v i₂ := by
  calc
    @SimpleGraph.degree V G v i₁ = @Fintype.card (G.neighborSet v) i₁ :=
      (@SimpleGraph.card_neighborSet_eq_degree V G v i₁).symm
    _ = @Fintype.card (G.neighborSet v) i₂ :=
      @Fintype.card_congr _ _ i₁ i₂ (Equiv.refl _)
    _ = @SimpleGraph.degree V G v i₂ := @SimpleGraph.card_neighborSet_eq_degree V G v i₂

set_option maxHeartbeats 1000000 in
/-- Standard vertex peeling: a hereditary low-degree bound gives at most
`k * |V|` edges.  The hypothesis is a degree property of actual subgraphs. -/
theorem edges_le_of_hereditary_low_degree (G : SimpleGraph V) (k : ℕ)
    (hlow : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G → H.support.Nonempty →
      ∃ v ∈ H.support, H.degree v ≤ k) :
    G.edgeFinset.card ≤ k * Fintype.card V := by
  classical
  have haux : ∀ m : ℕ, ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H ≤ G →
      H.edgeFinset.card = m → H.edgeFinset.card ≤ k * Fintype.card H.support := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H inst hle he
      by_cases hs : H.support.Nonempty
      · obtain ⟨v, hv, hd⟩ := hlow H hle hs
        let J := H.deleteIncidenceSet v
        have hJle : J ≤ G := (H.deleteIncidenceSet_le v).trans hle
        have hedges : J.edgeFinset.card = H.edgeFinset.card - H.degree v :=
          H.card_edgeFinset_deleteIncidenceSet v
        have hdpos : 0 < H.degree v := (H.degree_pos_iff_mem_support v).mpr hv
        have hdle : H.degree v ≤ H.edgeFinset.card := H.degree_le_card_edgeFinset v
        have hJlt : J.edgeFinset.card < m := by omega
        have hrec := ih J.edgeFinset.card hJlt J hJle rfl
        have hdrop : Fintype.card J.support ≤ Fintype.card H.support - 1 :=
          H.card_support_deleteIncidenceSet hv
        have hpos : 0 < Fintype.card H.support := Fintype.card_pos_iff.mpr ⟨⟨v,hv⟩⟩
        have hdrop' : Fintype.card J.support + 1 ≤ Fintype.card H.support := by omega
        calc
          H.edgeFinset.card = J.edgeFinset.card + H.degree v := by omega
          _ ≤ k * Fintype.card J.support + k := Nat.add_le_add hrec hd
          _ = k * (Fintype.card J.support + 1) := by ring
          _ ≤ k * Fintype.card H.support := Nat.mul_le_mul_left k hdrop'
      · have hempty : H.support = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
        have hH : H = ⊥ := H.support_eq_bot_iff.mp hempty
        subst H
        simp
  exact (haux G.edgeFinset.card G le_rfl rfl).trans
    (Nat.mul_le_mul_left k (Fintype.card_subtype_le _))

/-- The finite-power-free host edge bound at any admissible integer threshold. -/
theorem edges_le_threshold_of_no_power (T : SimpleGraph W) (htree : T.IsTree)
    (G : SimpleGraph V) (R : Finset W) (p q : ℕ)
    (hfree : ¬ E571Rooted.HasRootedPower T G Rᶜ (p+1))
    (hlarge : p * (Fintype.card V)^(R.card-1) < q^T.edgeFinset.card) :
    G.edgeFinset.card ≤ (Fintype.card W + q) * Fintype.card V := by
  classical
  apply edges_le_of_hereditary_low_degree G (Fintype.card W + q)
  intro H inst hle hs
  have hfreeH : ¬ E571Rooted.HasRootedPower T H Rᶜ (p+1) := by
    intro h
    exact hfree (hasPower_map T H G (SimpleGraph.Copy.ofLE H G hle) Rᶜ (p+1) h)
  obtain ⟨v, hv, hd⟩ := exists_low_degree_of_no_power T htree H R p q hfreeH hlarge hs
  refine ⟨v, hv, ?_⟩
  convert hd using 1
  apply degree_fintype_irrel

/-- An explicit, all-finite-host threshold, using the integer `b`th root. -/
theorem edges_le_nthRoot_of_no_power (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (G : SimpleGraph V) (R : Finset W) (p : ℕ)
    (hfree : ¬ E571Rooted.HasRootedPower T G Rᶜ (p+1)) :
    G.edgeFinset.card ≤
      (Fintype.card W + (Nat.nthRoot T.edgeFinset.card
        (p * (Fintype.card V)^(R.card-1)) + 1)) * Fintype.card V := by
  apply edges_le_threshold_of_no_power T htree G R p _ hfree
  exact Nat.lt_pow_nthRoot_add_one hb _

/-- The same edge bound for graphs avoiding every member of the actual finite
family of `p+1` distinct labelled overlap unions. -/
theorem edges_le_nthRoot_of_family_free (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (G : SimpleGraph V) (R : Finset W) (p : ℕ)
    (hfree : ∀ K ∈ overlapUnionFamily T R (p+1), K.2.Free G) :
    G.edgeFinset.card ≤
      (Fintype.card W + (Nat.nthRoot T.edgeFinset.card
        (p * (Fintype.card V)^(R.card-1)) + 1)) * Fintype.card V :=
  edges_le_nthRoot_of_no_power T htree hb G R p
    ((family_free_iff_no_power T G R (p+1) (by omega)).mp hfree)

/-- The extremal number of the finite overlap-union family, as the maximum over
all `n`-vertex graphs avoiding every member.  This is the same construction as
mathlib's single-forbidden-graph `SimpleGraph.extremalNumber`. -/
noncomputable def overlapExtremalNumber (T : SimpleGraph W) (R : Finset W)
    (p n : ℕ) : ℕ :=
  ({G : SimpleGraph (Fin n) | ∀ K ∈ overlapUnionFamily T R p, K.2.Free G} :
    Finset (SimpleGraph (Fin n))).sup (fun G => G.edgeFinset.card)

/-- Kernel-checked finite-family extremal upper bound with no minimum-degree
hypothesis. -/
theorem overlapExtremalNumber_le_nthRoot (T : SimpleGraph W) (htree : T.IsTree)
    (hb : T.edgeFinset.card ≠ 0) (R : Finset W) (p n : ℕ) :
    overlapExtremalNumber T R (p+1) n ≤
      (Fintype.card W + (Nat.nthRoot T.edgeFinset.card (p * n^(R.card-1)) + 1)) * n := by
  classical
  unfold overlapExtremalNumber
  apply Finset.sup_le
  intro G hG
  have hfree : ∀ K ∈ overlapUnionFamily T R (p+1), K.2.Free G := by simpa using hG
  simpa using edges_le_nthRoot_of_family_free T htree hb G R p hfree

end E571TreeCount

#print axioms E571TreeCount.hasPower_map
#print axioms E571TreeCount.edges_le_of_hereditary_low_degree
#print axioms E571TreeCount.edges_le_nthRoot_of_family_free
#print axioms E571TreeCount.overlapExtremalNumber_le_nthRoot
