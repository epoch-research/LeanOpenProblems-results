import Submission.Proof713.AliasFillB

/-! Completion of a preliminary loose placement in the actual 86-role graph.
The two maps `seat` and `oldVertex` use the role and row conventions of
`Alias713`; `copyOfPlacement_keeps` proves preservation of all 44 old labels. -/
open Finset Function SimpleGraph
open scoped Classical
noncomputable section
namespace Erdos713.AliasFill
open Alias Erdos713.Seq AliasLow

abbrev Seats := Mid ⊕ I × Slot

def pointSeat : Point → Seats
  | .a i => .inl (.inl (oa i))
  | .x i => .inl (.inl (ox i))
  | .y i => .inl (my i)
  | .b i => .inr (i,.b)

def lineSeat : Line → Seats
  | .w i => .inl (.inl (ow i))
  | .s i => .inl (.inl (os i))
  | .t i => .inl (mt i)
  | .r i d => .inr (i,.r d)
  | .u i => .inr (i,.u)
  | .row j d => .inl (.inl (orow j d))

def seat : Vertex → Seats := Sum.elim pointSeat lineSeat

def oldVertex : Old → Vertex
  | .inl (.inl i) => pt (.a i)
  | .inl (.inr i) => pt (.x i)
  | .inr (.inl i,d) => if d = 0 then ln (.w i) else ln (.s i)
  | .inr (.inr j,d) => ln (.row j d)

/-- Decoding the disjoint-sum indexing certifies that no role on either
side has been conflated. -/
def decode : Seats → Vertex
  | .inl (.inl o) => oldVertex o
  | .inl (.inr (.inl i)) => pt (.y i)
  | .inl (.inr (.inr i)) => ln (.t i)
  | .inr (i,.b) => pt (.b i)
  | .inr (i,.r d) => ln (.r i d)
  | .inr (i,.u) => ln (.u i)
theorem decode_seat : LeftInverse decode seat := by decide
theorem seat_decode : RightInverse decode seat := by
  rintro ((o|q)|⟨i,s⟩)
  · rcases o with (i|i)|⟨i|j,d⟩
    · rfl
    · rfl
    · fin_cases d <;> rfl
    · rfl
  · cases q <;> rfl
  · cases s <;> rfl

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {P : GoodPlacement G}

def combined (M : Middle P) (B : BLabels M) : Seats ↪ V :=
  ⟨Sum.elim M.lab B.lab,Sum.elim_injective.mpr ⟨M.lab.injective,B.lab.injective,B.fresh⟩⟩

private lemma flags (M : Middle P) (B : BLabels M) (p : Point) (l : Line) (h : flag p l) :
    G.Adj (combined M B (pointSeat p)) (combined M B (lineSeat l)) := by
  have ws (i : I) : G.Adj (P.lab (oa i)) (P.lab (ow i)) ∧ G.Adj (P.lab (ox i)) (P.lab (ow i)) :=
    mem_common.mp (by rw [P.sock]; simp)
  have ss (i : I) : G.Adj (P.lab (oa i)) (P.lab (os i)) ∧ G.Adj (P.lab (ox i)) (P.lab (os i)) :=
    mem_common.mp (by rw [P.sock]; simp)
  cases l with
  | w i =>
    rcases (flag_w ..).mp h with rfl|rfl|rfl <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,M.keep]
    exacts [(ws i).1,(ws i).2,M.wy i]
  | s i =>
    rcases (flag_s ..).mp h with rfl|rfl <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,M.keep]
    exacts [(ss i).1,(ss i).2]
  | t i =>
    rcases (flag_t ..).mp h with rfl|rfl <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,M.keep]
    exacts [M.atFlag i,M.yt i]
  | r i d =>
    rcases (flag_r ..).mp h with rfl|rfl <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,M.keep]
    exacts [(mem_common.mp ((B.flags i).r d)).1,(mem_common.mp ((B.flags i).r d)).2]
  | u i =>
    rcases (flag_u ..).mp h with rfl|rfl <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr]
    exacts [(mem_common.mp (B.flags i).u).1,(mem_common.mp (B.flags i).u).2]
  | row j d =>
    rcases (flag_row ..).mp h with rfl|rfl|⟨rfl,i,hi,rfl⟩ <;>
      simp only [pointSeat,lineSeat,combined,Embedding.coeFn_mk,Sum.elim_inl,M.keep]
    exacts [(mem_common.mp (P.row j d)).1,(mem_common.mp (P.row j d)).2,P.childFlag j i hi]

/-- From the disjoint assignments to an ordinary graph copy (extra edges in
the host are irrelevant). -/
def assemble (M : Middle P) (B : BLabels M) : H.Copy G where
  toHom := ⟨fun v => combined M B (seat v),by
    rintro (p|l) (q|k) h
    · exact h.elim
    · exact flags M B p k h
    · exact (flags M B q l h).symm
    · exact h.elim⟩
  injective' := (combined M B).injective.comp decode_seat.injective

/-- Deterministic completion interface, without degree/distribution hypotheses. -/
def copy (P : GoodPlacement G) (space : BRoom G) : H.Copy G :=
  assemble (middle P) (bLabels (middle P) space)

theorem copy_keeps (P : GoodPlacement G) (space : BRoom G) (o : Old) :
    copy P space (oldVertex o) = P.lab o := by
  have hs : seat (oldVertex o) = .inl (.inl o) := seat_decode (.inl (.inl o))
  change combined _ _ (seat (oldVertex o)) = _; rw [hs]; exact (middle P).keep _

/-- Finite completion of the mixing agent's placement. Any local `BRoom`
certificate works; `bRoom_of_degree` is the direct large-order test. -/
def copyOfPlacement {δ room} (P : Placement G δ room) (hr : 122 ≤ room) (space : BRoom G) :
    H.Copy G := copy (ofPlacement P hr) space

/-- Includes every alternate macro join, as well as both labels of each
remaining row and socket pair. -/
theorem copyOfPlacement_keeps {δ room} (P : Placement G δ room) (hr : 122 ≤ room) (space : BRoom G)
    (o : Old) : copyOfPlacement P hr space (oldVertex o) = placementLabels P o :=
  copy_keeps _ _ _

end Erdos713.AliasFill
