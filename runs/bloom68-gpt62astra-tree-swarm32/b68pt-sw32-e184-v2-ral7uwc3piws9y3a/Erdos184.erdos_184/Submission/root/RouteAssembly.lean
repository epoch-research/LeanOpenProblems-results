import Submission.RoutePiece
import Submission.TraceSteps
import Submission.PortalAssignment
import Submission.SupplySchedule

/-! # Deterministic routing of the monochrome path forest -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Stitching law for any family of return-walk segments, with possibly repeated interior vertices.
The return walk may be shortened before closing the main path. -/
def StitchingLaw (G : SimpleGraph V) : Prop :=
  ∀ {x y : V} (p : G.Walk x y), p.IsPath → x ≠ y →
    ∀ (m : ℕ) (a b : Fin m → V), (∀ i, G.Adj (a i) (b i)) →
      ∀ (Y : (j : Fin (m+1)) → G.Walk (Fin.cases x b j) (Fin.lastCases y a j)),
        (∀ j z, z ∈ (Y j).support → z ∈ p.support → z = x ∨ z = y) →
        (∀ j, Disjoint (Y j).edgeSet p.edgeSet) → (∀ i, s(a i,b i) ∉ p.edgeSet) →
        ∃ C : G.Walk x x, C.IsCycle ∧ p.edgeSet ⊆ C.edgeSet ∧
          (∀ e ∈ C.edgeSet, e ∈ p.edgeSet ∨ (∃ i, e = s(a i,b i)) ∨ ∃ j, e ∈ (Y j).edgeSet)

private lemma color_three {t a b : Fin 5}
    (h : (a=t+1 ∧ b=t+2) ∨ (a=t+2 ∧ b=t+1)) : a ≠ b ∧ a ≠ t ∧ b ≠ t := by decide +revert

/-- Turn a bounded-endpoint path cover of the ordinary monochrome graph into edge-disjoint cycles.
This uses only the local router and the portal certificate, not the choice of the random sets. -/
theorem routed_from_pathPack {G : SimpleGraph V} {bad : Finset V} {col : V → Fin 5} {k n R : ℕ}
    {cl : V → Fin k} {U : Fin k → Finset V} {wCap eCap lCap : Fin k → ℕ}
    (law : StitchingLaw G) (P : PathPack (mainGraph G bad col) n) (np : n ≤ 12 * Fintype.card V)
    (space : PortalSpace G bad col cl R) (supplies : LocalSupply G bad cl U wCap eCap lCap)
    (hbad : ∀ r, U r ⊆ bad) (hcl : ∀ r v, v ∈ U r → cl v = r)
    (hw : ∀ i, 2*(12+R) ≤ wCap i) (he : ∀ i, (12*Fintype.card V)*lCap i ≤ eCap i) :
    Nonempty (MainCycles G bad col n) := by
  classical
  let S (j : Fin n) := TraceSteps.ofWalk cl (P.walk j)
  let T : RouteShape n k := ⟨fun j ↦ (S j).len, fun j ↦ (S j).node, fun j ↦ (S j).injective⟩
  let x : T.Job → V := fun z ↦ (S z.1).x z.2
  let y : T.Job → V := fun z ↦ (S z.1).y z.2
  have hxNode (z : T.Job) : cl (x z) = T.node z.1 z.2.castSucc := (S _).xNode _
  have hyNode (z : T.Job) : cl (y z) = T.node z.1 z.2.succ := (S _).yNode _
  have hwit (z : T.Job) : s(x z,y z) ∈ (P.walk z.1).edgeSet := (S _).witness _
  obtain ⟨Z⟩ := exists_jobPortals space P np (fun z : T.Job ↦ z.1) x y
    (fun z e ↦ by
      have hi := T.injective _ ((hxNode z).symm.trans (e.trans (hyNode z)))
      exact (Nat.ne_of_lt (Nat.lt_succ_self z.2.val)) (congrArg Fin.val hi))
    hwit (fun z ↦ walk_col _ ((P.walk z.1).fst_mem_support_of_mem_edges (hwit z)))
    (fun z ↦ walk_col _ ((P.walk z.1).snd_mem_support_of_mem_edges (hwit z)))
    (fun z z' h e ↦ by
      rcases z with ⟨p,i⟩; rcases z' with ⟨p',i'⟩
      dsimp at h; subst p'
      apply congrArg (Sigma.mk p)
      apply (S p).nodupEdge
      change s(T.node p i.castSucc, T.node p i.succ) = s(T.node p i'.castSucc, T.node p i'.succ)
      simpa only [hxNode,hyNode] using e)
  let A := T.enter P.src Z.right
  let B := T.leave P.dst Z.left
  have aCl : ∀ z, cl (A z) = T.whereAt z :=
    T.enter_cl _ _ cl (fun j ↦ (S j).start.symm) (fun z ↦ (Z.clRight z).trans (hyNode z))
  have bCl : ∀ z, cl (B z) = T.whereAt z :=
    T.leave_cl _ _ cl (fun j ↦ (S j).stop.symm) (fun z ↦ (Z.clLeft z).trans (hxNode z))
  have oldReg (j : Fin n) (v : V) (hv : v ∈ (P.walk j).support) : v ∉ bad :=
    ordinary_of_main_walk _ (P.nondeg j) hv
  have aOrd (z : T.Stop) : A z ∉ bad := by
    rcases T.enter_cases P.src Z.right z with e | ⟨i,hi⟩
    · exact (show A z = _ from e) ▸ oldReg _ _ (P.walk _).start_mem_support
    · exact (show A z = _ from hi) ▸ (Z.ordinary ⟨z.1,i⟩).2
  have bOrd (z : T.Stop) : B z ∉ bad := by
    rcases T.leave_cases P.dst Z.left z with e | ⟨i,hi⟩
    · exact (show B z = _ from e) ▸ oldReg _ _ (P.walk _).end_mem_support
    · exact (show B z = _ from hi) ▸ (Z.ordinary ⟨z.1,i⟩).1
  have hLoad (v : V) : ((Finset.univ : Finset T.Stop).filter fun z ↦ A z = v ∨ B z = v).card ≤ 12+R := by
    refine (T.terminal_load _ _ _ _ cl aCl bCl v).trans <| Nat.add_le_add (P.load v) ?_
    simpa only [Fintype.card_subtype] using Z.load v
  obtain ⟨Y, hY, Ydisj⟩ := supplies.scheduleAll hbad hcl T.whereAt A B aOrd bOrd aCl bCl
    (12+R) hLoad hw (fun i ↦ (Nat.mul_le_mul_right (lCap i) ((T.clusterCount i).trans np)).trans (he i))
  have touch (z : T.Stop) (e : Sym2 V) (he : e ∈ (Y z).edgeSet) : ∃ v ∈ bad, v ∈ e := by
    obtain ⟨v,hv,hve⟩ := (hY z).2.2.2 e he
    exact ⟨v,hbad _ hv,hve⟩
  have hdiff (z : T.Job) := color_three (Z.colors z)
  apply build_main_cycles P T Z.left Z.right (fun j ↦ (Z.ordinary j).1) (fun j ↦ (Z.ordinary j).2)
    (fun j ↦ (hdiff j).1) Z.inj (fun z ↦ (Y z).edgeSet) Ydisj touch
  intro j
  let p := (P.walk j).mapLe (main_le G bad col)
  have hsup : p.support = (P.walk j).support := Walk.support_mapLe_eq_support ..
  have hEdges : p.edgeSet = (P.walk j).edgeSet := Walk.edgeSet_mapLe_eq_edgeSet ..
  have hdisc (m : Fin (T.len j+1)) : Disjoint (Y ⟨j,m⟩).edgeSet p.edgeSet := by
    rw [Set.disjoint_left,hEdges]
    intro e he hp
    obtain ⟨v,hv,hve⟩ := touch _ e he
    exact ordinary_of_on_main_edge _ hp hve hv
  have hguard (m : Fin (T.len j+1)) (v : V) (hy : v ∈ (Y ⟨j,m⟩).support) (hp : v ∈ p.support) :
      v = P.src j ∨ v = P.dst j := by
    rw [hsup] at hp
    have hvcol := walk_col (P.walk j) hp
    rcases (hY ⟨j,m⟩).2.2.1 v hy with e|e|e
    · rcases T.enter_cases P.src Z.right ⟨j,m⟩ with e' | ⟨i,hi⟩
      · exact Or.inl (e.trans e')
      · exact ((hdiff ⟨j,i⟩).2.2 <| (congrArg col (e.trans hi)).symm.trans hvcol).elim
    · rcases T.leave_cases P.dst Z.left ⟨j,m⟩ with e' | ⟨i,hi⟩
      · exact Or.inr (e.trans e')
      · exact ((hdiff ⟨j,i⟩).2.1 <| (congrArg col (e.trans hi)).symm.trans hvcol).elim
    · exact (oldReg j v hp (hbad _ e)).elim
  have hpd (i : Fin (T.len j)) : s(Z.left ⟨j,i⟩,Z.right ⟨j,i⟩) ∉ p.edgeSet := by
    rw [hEdges]; intro e
    exact (hdiff ⟨j,i⟩).1 ((P.walk j).adj_of_mem_edges e).2.2.2
  obtain ⟨C,hc,hle,hcases⟩ := (law p ((P.simple j).mapLe _) (P.nondeg j) (T.len j)
    (fun i ↦ Z.left ⟨j,i⟩) (fun i ↦ Z.right ⟨j,i⟩) (fun i ↦ Z.edge ⟨j,i⟩)
    (fun m ↦ Y ⟨j,m⟩) hguard hdisc hpd)
  rw [hEdges] at hle hcases
  refine ⟨C,hc,hle,?_⟩
  intro e he
  exact hcases e he

end EG184
