import Submission.StarWindowBridgeScheduleData

/-! # Every positive adaptive history is a valid family of physical bridges -/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
open scoped BigOperators Classical
noncomputable section
namespace StarWindowBridgeSchedule
open SimpleGraph StarWindow StarWindowRouting StarWindowInduced StarWindowBridge
open StarWindowTaboo StarWindowPuncture StarWindowFiniteKernel FiniteLaw StarWindowLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]
variable {U T : Finset V} {rdeg : V → ℝ} {N d g : ℝ} {cap n : ℕ}

/-- Literal supported physical information. The bounds concern the ENTIRE
loop-erased path and not just the two ends of its bulk trace. -/
structure PathData (U : Finset V) (x y : V) (L : ℕ) (p : PathAlphabet H) : Prop where
  first : p.1 = x
  last : p.2.1 = y
  length : 2 ≤ p.2.2.val.length
  small : (alphabetInterior H p).card ≤ L + 1
  interior : ∀ z ∈ alphabetInterior H p, z ∈ U
  origin : ∀ e ∈ alphabetEdges H p,
    (∃ u ∈ U, e = s(x,u)) ∨ (∃ u ∈ U, e = s(y,u)) ∨
      ∃ u ∈ U, ∃ v ∈ U, H.Adj u v ∧ e = s(u,v)

variable (B : BulkData H U T rdeg N d g cap) (S : Slots T n)

lemma draw_supported {j : ℕ} (h : History (PathAlphabet H) j) (hj : j ≤ cap)
    (hs : Small (N := N) (g := g) (d := d) h) (i : Fin n) (p : PathAlphabet H)
    (hp : 0 < ((request B S h hj hs i).alphabetLaw (mixing B h hj hs)).weight p) :
    PathData U (S.left i) (S.right i) (ell N g d) p ∧
      ∀ l, Disjoint (alphabetInterior H p) (alphabetInterior H (h l)) := by
  obtain ⟨q, rfl, hq⟩ := ((request B S h hj hs i).pathLaw (mixing B h hj hs)).map_pos_iff
    (fun q => (⟨S.left i, S.right i, q⟩ : PathAlphabet H)) p |>.mp hp
  have hpq := (request B S h hj hs i).pathLaw_supported (mixing B h hj hs) q hq
  refine ⟨⟨rfl, rfl, bridge_length_two _ _ q hq, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [alphabetInterior, mixing_length] using hpq.2.1
  · intro z hz
    obtain ⟨v, rfl⟩ := hpq.2.2 z hz
    exact v.val.property
  · intro e he
    rcases bridge_edge_origin (request B S h hj hs i) (mixing B h hj hs) q hq he
      with ⟨u, _, he⟩ | ⟨u, _, he⟩ | ⟨u, v, ha, he⟩
    · exact Or.inl ⟨u.val.val, u.val.property, he⟩
    · exact Or.inr (Or.inl ⟨u.val.val, u.val.property, he⟩)
    · exact Or.inr (Or.inr ⟨u.val.val, u.val.property, v.val.val, v.val.property, ha, he⟩)
  · intro l
    exact new_law_avoids_history (graph H U) (baseRequest B S i)
      (fun l => alphabetInterior H (h l))
      (B.access_alive h hj hs (S.left_mem i)) (B.access_alive h hj hs (S.right_mem i))
      (mixing B h hj hs) q hq l

/-- The complete geometric invariant of a positive prefix. -/
structure Good {j : ℕ} (h : History (PathAlphabet H) j) : Prop where
  small : Small (N := N) (g := g) (d := d) h
  paths : ∀ i : Fin j, ∀ hi : i.val < n,
    PathData U (S.left ⟨i.val,hi⟩) (S.right ⟨i.val,hi⟩) (ell N g d) (h i)
  disjoint : Pairwise fun i l => Disjoint (alphabetInterior H (h i)) (alphabetInterior H (h l))

/-- Induction on the ORIGINAL history law. No future event is conditioned on;
no failed-history graph margin is required. -/
theorem supported (hn : n ≤ cap) : ∀ j, j ≤ n → ∀ h,
    0 < (historyLaw (kernel B S hn) j).weight h → Good (U := U) (N := N) (d := d) (g := g) S h := by
  intro j
  induction j with
  | zero =>
    intro hj h hh
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ j ih =>
    intro hj h hh
    obtain ⟨hprev, hlast⟩ := historyLaw_pos_init (kernel B S hn) j h hh
    have hgood := ih (Nat.le_of_succ_le hj) (Fin.init h) hprev
    have hjn : j < n := hj
    have hsmall := hgood.small
    rw [kernel, dif_pos hjn, dif_pos hsmall] at hlast
    have hnew := draw_supported B S (Fin.init h) (hjn.le.trans hn) hsmall ⟨j,hjn⟩
      (h (Fin.last j)) hlast
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases hnew.1.small (fun l => hgood.small l) i
    · intro i hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
      · exact hgood.paths i hi
      · exact hnew.1
    · intro i l hil
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last l with ⟨l, rfl⟩ | rfl
      · exact hgood.disjoint (fun he => hil (congrArg Fin.castSucc he))
      · exact (hnew.2 i).symm
      · exact hnew.2 l
      · exact (hil rfl).elim

/-- The advertised full-taboo budget is proved at EVERY supported live past. -/
theorem supported_taboo (hn : n ≤ cap) {j : ℕ} (hj : j ≤ n)
    (h : History (PathAlphabet H) j) (hh : 0 < (historyLaw (kernel B S hn) j).weight h) :
    (taboo (U := U) h).card ≤ j * (ell N g d + 1) :=
  taboo_card h (supported B S hn j hj h hh).small

/-- Forgetting endpoint witnesses never changes an actual walk or edge. -/
def typedPath {x y : V} {L : ℕ} {p : PathAlphabet H} (hp : PathData U x y L p) : H.Path x y :=
  ⟨p.2.2.val.copy hp.first hp.last, by simpa only [Walk.isPath_copy] using p.2.2.property⟩

lemma typedPath_edges {x y : V} {L : ℕ} {p : PathAlphabet H} (hp : PathData U x y L p) :
    (typedPath hp).val.edges = alphabetEdges H p := Walk.edges_copy _ _ _

lemma typedPath_interior {x y : V} {L : ℕ} {p : PathAlphabet H} (hp : PathData U x y L p) :
    pathInterior (typedPath hp) = alphabetInterior H p := by
  simp only [typedPath, pathInterior, alphabetInterior, Walk.support_copy, hp.first, hp.last]

lemma typedPath_length {x y : V} {L : ℕ} {p : PathAlphabet H} (hp : PathData U x y L p) :
    2 ≤ (typedPath hp).val.length := by
  simpa only [typedPath, Walk.length_copy] using hp.length

end StarWindowBridgeSchedule
