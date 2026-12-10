import Submission.FlagPeel713
import Submission.FlagLower

/-! # Finite edge bound for a recovered blowup base

All pruning is done on the original labels. In particular, neither deletion of
low-degree stars nor comparison with the extremal family requires the base of a
recovered blowup to have exactly the prescribed comparison order.
-/

namespace FlagBaseBound
open SimpleGraph Finset FlagGraph713

open scoped Classical in
/-- Hereditary peeling in edge-finset units. `exists_peel` deletes the incidence
set of one nonisolated vertex of degree `< b` at each step. This removes at most
`b` edges and strictly shrinks the support, without changing the vertex type.
Any property known for the spanning subgraphs of `D` survives the iteration. -/
theorem prune_hereditary {M : ℕ} (D : SimpleGraph (Fin M)) [Fintype D.edgeSet] (b : ℕ)
    {P : SimpleGraph (Fin M) → Prop} (hP : ∀ R ≤ D, P R) :
    ∃ R : SimpleGraph (Fin M), R ≤ D ∧ P R ∧
      (∀ v, ¬ R.IsIsolated v → b ≤ R.degree v) ∧
      #D.edgeFinset ≤ #R.edgeFinset + b * M := by
  obtain ⟨R, hsub, hdeg, hcost⟩ := exists_peel D b
  refine ⟨R, hsub, hP R hsub, hdeg, ?_⟩
  rwa [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Fintype.card_fin] at hcost

open scoped Classical in
/-- At the exact capacity the remaining high-degree core avoids both ordinary
obstructions that define `Family713.g`, including with their original labels. -/
theorem family_free_core (k : ℕ) {M : ℕ} (D : SimpleGraph (Fin M)) [Fintype D.edgeSet]
    (hfree : (H k).Free (blow D (cap k))) :
    ∃ R : SimpleGraph (Fin M), R ≤ D ∧
      (∀ v, ¬ R.IsIsolated v → converseDegree k ≤ R.degree v) ∧
      (cycleGraph 4).Free R ∧ Fano713.J.Free R ∧
      #D.edgeFinset ≤ #R.edgeFinset + converseDegree k * M := by
  have hered (R : SimpleGraph (Fin M)) (sub : R ≤ D) : (H k).Free (blow R (cap k)) :=
    fun h => hfree (h.mono_right fun _ _ e => sub e)
  obtain ⟨R, sub, fr, deg, cost⟩ := prune_hereditary D (converseDegree k) hered
  have avoid (bad : J ⊑ R ∨ cycleGraph 4 ⊑ R) : False :=
    fr (contained_blow_of_nonisolated_degree k R deg bad)
  have hj : J.Free R := fun h => avoid (.inl h)
  exact ⟨R, sub, deg, fun h => avoid (.inr h), hj.congr_left FlagLower.jIso.symm, cost⟩

/-- Padding the host by isolated vertices cannot create an ordinary copy of a
pattern with a neighbor at every vertex. Indeed the entire image of any copy
lies in the old labels, so it lifts back through the embedding. -/
theorem free_map_of_forall_exists_adj {U V W : Type*} {F : SimpleGraph U}
    {D : SimpleGraph V} (e : V ↪ W) (hF : ∀ u, ∃ v, F.Adj u v) (h : F.Free D) :
    F.Free (D.map e) := by
  rintro ⟨c⟩
  have hit (x : U) : ∃ a, e a = c x := by
    obtain ⟨y, hxy⟩ := hF x
    obtain ⟨a, _, _, ha, _⟩ := (map_adj e D _ _).mp (c.toHom.map_adj hxy)
    exact ⟨a, ha⟩
  choose f hf using hit
  apply h
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro x y hxy
    apply (map_adj_apply (f := e)).mp
    rw [hf, hf]
    exact c.toHom.map_adj hxy
  · intro x y hxy
    exact c.injective ((hf x).symm.trans ((congrArg e hxy).trans (hf y)))

end FlagBaseBound

namespace Family713
open SimpleGraph Finset

/-- Simultaneous ordinary freeness from `C₄` and `J` survives isolate padding,
so the extremal number of this family is monotone even at order zero. -/
theorem g_mono : Monotone g := by
  intro M N hMN
  obtain ⟨D, h4, hJ, ed⟩ := extrema M
  let e := Fin.castLEEmb hMN
  have hc := FlagBaseBound.free_map_of_forall_exists_adj e
    (by decide : ∀ u, ∃ v, (cycleGraph 4).Adj u v) h4
  have hj := FlagBaseBound.free_map_of_forall_exists_adj e
    (by decide : ∀ u, ∃ v, Fano713.J.Adj u v) hJ
  classical
  have hu := bound hc hj
  rw [Fintype.card_fin] at hu
  calc
    g M = #D.edgeFinset := ed.symm
    _ = #(D.map e).edgeFinset := by convert! (card_edgeFinset_map e D).symm
    _ ≤ g N := hu

/-- The family bound at any larger comparison order, with no edge loss. -/
theorem bound_fin_of_le {M N : ℕ} {D : SimpleGraph (Fin M)} [Fintype D.edgeSet] (hMN : M ≤ N)
    (h4 : (cycleGraph 4).Free D) (hJ : Fano713.J.Free D) : #D.edgeFinset ≤ g N := by
  classical
  apply le_trans _ (g_mono hMN)
  have hb := bound h4 hJ
  rw [Fintype.card_fin] at hb
  convert! hb

end Family713

namespace FlagBaseBound
open SimpleGraph Finset FlagGraph713

/-- For bases already peeled by `FlagInverse.Recovered` no linear error term is
needed. The two freeness hypotheses are in that interface's label system. -/
theorem edgeFinset_le_of_family_free {M N : ℕ} (D : SimpleGraph (Fin M)) [Fintype D.edgeSet] (hMN : M ≤ N)
    (hJ : J.Free D) (h4 : (cycleGraph 4).Free D) : #D.edgeFinset ≤ Family713.g N :=
  Family713.bound_fin_of_le hMN h4 (hJ.congr_left FlagLower.jIso.symm)

/-- Finite base bound for an arbitrary free blowup, with possibly too few base
labels and no degree requirement on the input graph. The edge-finset instance
can be the caller’s own or the classical finite one. -/
theorem edgeFinset_le_of_free_blow (k : ℕ) {M N : ℕ} (D : SimpleGraph (Fin M)) [Fintype D.edgeSet] (hMN : M ≤ N)
    (hfree : (H k).Free (blow D (cap k))) :
    #D.edgeFinset ≤ Family713.g N + converseDegree k * N := by
  classical
  obtain ⟨R, _, _, h4, hJ, cost⟩ := family_free_core k D hfree
  exact cost.trans (Nat.add_le_add (Family713.bound_fin_of_le hMN h4 hJ)
    (Nat.mul_le_mul_left _ hMN))

/-- Inverse-facing form: the entire blowup need only occur as an ordinary
subgraph of the original singleton-free host, on any vertex type. -/
theorem edgeFinset_le_of_contained_blow (k : ℕ) {M N : ℕ} {W : Type*} {G : SimpleGraph W}
    (D : SimpleGraph (Fin M)) [Fintype D.edgeSet] (hMN : M ≤ N) (hsub : blow D (cap k) ⊑ G)
    (hfree : (H k).Free G) : #D.edgeFinset ≤ Family713.g N + converseDegree k * N :=
  edgeFinset_le_of_free_blow k D hMN fun bad => hfree (bad.trans hsub)

/-- For a host on `cap k * N` labels the copy itself implies `M ≤ N`. -/
theorem edgeFinset_le_in_mul_order (k : ℕ) {M N : ℕ} (D : SimpleGraph (Fin M)) [Fintype D.edgeSet]
    {G : SimpleGraph (Fin (cap k * N))} (hsub : blow D (cap k) ⊑ G) (hfree : (H k).Free G) :
    #D.edgeFinset ≤ Family713.g N + converseDegree k * N := by
  have hc := Fintype.card_le_of_embedding hsub.some.toEmbedding
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  rw [Nat.mul_comm M] at hc
  exact edgeFinset_le_of_contained_blow k D (Nat.le_of_mul_le_mul_left hc (FlagLower.cap_pos k)) hsub hfree

end FlagBaseBound
