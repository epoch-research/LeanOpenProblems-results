import Submission.Compiler713.PinnedCount

/-! # From good helper endpoints to the actual pinned bus

The first corner touches the helper. If a prescribed square does not extend
uniformly over forbidden sets of size `B`, then at most `B+4` of the first
corner's neighbors can escape its charge to bad, simple three-paths.
-/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Pinned

variable {V : Type*} {G : SimpleGraph V}

/-- Reserve both terminals and both corners as well as the user's labels. -/
private noncomputable def reserve (F : Finset V) (h p r s : V) : Finset V :=
  insert h (insert p (insert r (insert s F)))

private lemma card_reserve (F : Finset V) (h p r s : V) :
    (reserve F h p r s).card ≤ F.card + 4 := by
  classical
  unfold reserve
  have := card_insert_le h (insert p (insert r (insert s F)))
  have := card_insert_le p (insert r (insert s F))
  have := card_insert_le r (insert s F)
  have := card_insert_le s F
  omega

private def route {u : ℕ} (r s w : V) (L M : Fin u → V) : Bus u → V
  | .corner false => r
  | .corner true => s
  | .helper => w
  | .midL i => L i
  | .midP i => M i

private lemma route_inj {u : ℕ} {r s w : V} {L M : Fin u ↪ V}
    (hrs : r ≠ s) (hwr : w ≠ r) (hws : w ≠ s)
    (hL : ∀ i, L i ≠ r ∧ L i ≠ s ∧ L i ≠ w) (hM : ∀ i, M i ≠ r ∧ M i ≠ s ∧ M i ≠ w)
    (sep : ∀ i j, L i ≠ M j) : Function.Injective (route r s w L M) := by
  intro x y he
  cases x <;> cases y
  all_goals try casesm* Bool
  all_goals simp only [route] at he
  all_goals first | rfl | exact congrArg Bus.midL (L.injective he) | exact congrArg Bus.midP (M.injective he) | grind only

/-- Construct a literal bus, at the specified corners, when `w` is a fresh
neighbor of `r` and `w,s` have enough internally disjoint simple pins. -/
theorem bus_of_hasPins {u k : ℕ} {h p r s w : V} (q : PinnedSquare G h p r s)
    (F : Finset V) (fr : r ∉ F) (fs : s ∉ F) (fw : w ∉ F)
    (wh : w ≠ h) (wp : w ≠ p) (ws : w ≠ s) (wr : G.Adj w r)
    (hpins : HasPins G k w s) (hk : u + F.card + 4 ≤ k) :
    ∃ f : Bus u → V, BusFlags G h p f ∧ Function.Injective f ∧
      f (.corner false) = r ∧ f (.corner true) = s ∧ ∀ i, f i ∉ F ∧ f i ≠ h ∧ f i ≠ p := by
  classical
  obtain ⟨L,M,path,fresh,sep⟩ := hpins.avoid (reserve F h p r s) (u:=u) (by
    have := card_reserve F h p r s
    omega)
  have cleanL i : L i ≠ h ∧ L i ≠ p ∧ L i ≠ r ∧ L i ≠ s ∧ L i ∉ F := by
    simpa [reserve,not_or] using (fresh i).1
  have cleanM i : M i ≠ h ∧ M i ≠ p ∧ M i ≠ r ∧ M i ≠ s ∧ M i ∉ F := by
    simpa [reserve,not_or] using (fresh i).2
  refine ⟨route r s w L M, ?_, ?_, rfl, rfl, ?_⟩
  · exact ⟨fun b => by cases b <;> first | exact q.hr | exact q.hs,
      fun b => by cases b <;> first | exact q.pr | exact q.ps,
      wr,fun i => (path i).wr,fun i => (path i).rh.symm,fun i => (path i).hs⟩
  · exact route_inj q.rs wr.ne ws
      (fun i => ⟨(cleanL i).2.2.1,(cleanL i).2.2.2.1,(path i).wr.ne.symm⟩)
      (fun i => ⟨(cleanM i).2.2.1,(cleanM i).2.2.2.1,(path i).wh.symm⟩) sep
  · rintro (b|_|i|i)
    · cases b
      · exact ⟨fr,q.hr.ne.symm,q.pr.ne.symm⟩
      · exact ⟨fs,q.hs.ne.symm,q.ps.ne.symm⟩
    · exact ⟨fw,wh,wp⟩
    · exact ⟨(cleanL i).2.2.2.2,(cleanL i).1,(cleanL i).2.1⟩
    · exact ⟨(cleanM i).2.2.2.2,(cleanM i).1,(cleanM i).2.1⟩

variable [Fintype V] (G : SimpleGraph V)

/-- The paths charged by a fixed `(r,h,s)`, indexed by their first vertex. -/
noncomputable def badHelpers (k : ℕ) (r h s : V) : Finset V :=
  univ.filter fun w => ThreePath G w r h s ∧ ¬HasPins G k w s

@[simp] theorem mem_badHelpers {k : ℕ} {w r h s : V} : w ∈ badHelpers G k r h s ↔
    ThreePath G w r h s ∧ ¬HasPins G k w s := by simp [badHelpers]

/-- A nonopen **specified** kernel supplies many bad helper paths, regardless
of the degree or codegree of its terminal pair. -/
theorem le_badHelpers_of_not_open [DecidableRel G.Adj] {h p r s : V} {u B k : ℕ}
    (q : PinnedSquare G h p r s) (hk : u+B+4 ≤ k) (hn : ¬OpenKernel G u B h p r s) :
    G.degree r - (B+4) ≤ (badHelpers G k r h s).card := by
  classical
  by_contra! small
  apply hn
  refine ⟨q.hp,?_⟩
  intro F hF hr hs
  let Z := reserve F h p r s
  have hZ : Z.card ≤ B+4 := (card_reserve ..).trans (by omega)
  have avail : ∃ w ∈ G.neighborFinset r, w ∉ Z ∧ w ∉ badHelpers G k r h s := by
    by_contra! covered
    have sub : G.neighborFinset r ⊆ Z ∪ badHelpers G k r h s := by
      intro w hw
      exact mem_union.mpr (or_iff_not_imp_left.mpr (covered w hw))
    have b := (card_le_card sub).trans (card_union_le ..)
    rw [card_neighborFinset_eq_degree] at b
    omega
  obtain ⟨w,hw,hf,good⟩ := avail
  have fresh : w ≠ h ∧ w ≠ p ∧ w ≠ r ∧ w ≠ s ∧ w ∉ F := by simpa [Z,reserve,not_or] using hf
  have wr : G.Adj w r := ((G.mem_neighborFinset _ _).mp hw).symm
  have path : ThreePath G w r h s := ⟨wr,q.hr.symm,q.hs,fresh.1,q.rs,fresh.2.2.2.1⟩
  have pins : HasPins G k w s := by
    by_contra hp
    exact good ((mem_badHelpers G).mpr ⟨path,hp⟩)
  exact bus_of_hasPins q F hr hs fresh.2.2.2.2 fresh.1 fresh.2.1 fresh.2.2.2.1 wr pins (by omega)

end Compiler713.Pinned
