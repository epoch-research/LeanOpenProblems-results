import Submission.RouteStops

/-! # Edge-disjointness certificates for routed pieces -/
namespace EG184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {bad : Finset V} {col : V → Fin 5}

lemma walk_col {u v z : V} (p : (mainGraph G bad col).Walk u v) (hz : z ∈ p.support) :
    col z = col u := by
  induction p with
  | nil => simpa using congrArg col (show z = _ by simpa using hz)
  | cons he p ih =>
    rcases List.mem_cons.mp hz with rfl | hh
    · rfl
    · exact (ih hh).trans he.2.2.2.symm

lemma ordinary_of_on_main_edge {u v : V} (p : (mainGraph G bad col).Walk u v)
    {e : Sym2 V} (he : e ∈ p.edgeSet) {z : V} (hz : z ∈ e) : z ∉ bad := by
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hz
  exact (p.adj_of_mem_edges he).2.1

lemma ordinary_of_main_walk {u v z : V} (p : (mainGraph G bad col).Walk u v) (hn : u ≠ v)
    (hz : z ∈ p.support) : z ∉ bad := by
  obtain ⟨e,he,hze⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
    (show ¬p.Nil from fun h ↦ hn h.eq)).mp hz
  exact ordinary_of_on_main_edge p he hze

/-- A packaged proof that the auxiliary edges assigned to different main paths do not collide.
Portals have distinct endpoint colors, ordinary edges have equal ones, and connectors touch `bad`. -/
theorem build_main_cycles {n k : ℕ} (P : PathPack (mainGraph G bad col) n) (T : RouteShape n k)
    (a b : T.Job → V) (ha : ∀ j, a j ∉ bad) (hb : ∀ j, b j ∉ bad)
    (hc : ∀ j, col (a j) ≠ col (b j)) (hi : Function.Injective (fun j ↦ s(a j,b j)))
    (F : T.Stop → Set (Sym2 V)) (hF : Pairwise fun z w ↦ Disjoint (F z) (F w))
    (hbad : ∀ z e, e ∈ F z → ∃ v ∈ bad, v ∈ e)
    (hmake : ∀ j : Fin n, ∃ C : G.Walk (P.src j) (P.src j),
      C.IsCycle ∧ (P.walk j).edgeSet ⊆ C.edgeSet ∧
        (∀ e ∈ C.edgeSet, e ∈ (P.walk j).edgeSet ∨
          (∃ i : Fin (T.len j), e = s(a ⟨j,i⟩,b ⟨j,i⟩)) ∨
          ∃ m : Fin (T.len j+1), e ∈ F ⟨j,m⟩)) : Nonempty (MainCycles G bad col n) := by
  classical
  choose C hC hle hcase using hmake
  have h1 {j : Fin n} {z : T.Job} : s(a z, b z) ∉ (P.walk j).edgeSet := by
    intro h
    exact hc z ((P.walk j).adj_of_mem_edges h).2.2.2
  have h2 {j : Fin n} {z : T.Stop} : Disjoint (P.walk j).edgeSet (F z) := by
    rw [Set.disjoint_left]
    intro e he hfe
    obtain ⟨v,hv,hve⟩ := hbad _ _ hfe
    exact ordinary_of_on_main_edge (P.walk j) he hve hv
  have h3 {z : T.Job} {r : T.Stop} : s(a z,b z) ∉ F r := by
    intro h
    obtain ⟨v,hv,hve⟩ := hbad _ _ h
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ha _ hv
    · exact hb _ hv
  refine ⟨{root := P.src, cyc := C, simple := hC, disj := ?_, missing := ?_}⟩
  · intro j m hjm
    rw [Set.disjoint_left]
    intro e he he'
    rcases hcase j e he with x | ⟨i,h⟩ | ⟨i,h⟩ <;>
      rcases hcase m e he' with y | ⟨l,h'⟩ | ⟨l,h'⟩
    · exact Set.disjoint_left.mp (P.disj hjm) x y
    · exact h1 (h' ▸ x)
    · exact Set.disjoint_left.mp h2 x h'
    · exact h1 (h ▸ y)
    · exact hjm (congrArg Sigma.fst (hi (h.symm.trans h')))
    · exact h3 (h ▸ h')
    · exact Set.disjoint_left.mp h2 y h
    · exact h3 (h' ▸ h)
    · exact Set.disjoint_left.mp (hF (show (⟨j,i⟩ : T.Stop) ≠ ⟨m,l⟩ from fun eq ↦
          hjm (congrArg Sigma.fst eq))) h h'
  · refine (Finset.card_mono ?_).trans P.missing
    intro e he
    obtain ⟨hG,hno⟩ := Finset.mem_sdiff.mp he
    refine Finset.mem_sdiff.mpr ⟨hG, fun h ↦ hno ?_⟩
    rcases Finset.mem_biUnion.mp h with ⟨j,hj,hj'⟩
    exact Finset.mem_biUnion.mpr ⟨j,hj,List.mem_toFinset.mpr (hle j (List.mem_toFinset.mp hj'))⟩

end EG184
