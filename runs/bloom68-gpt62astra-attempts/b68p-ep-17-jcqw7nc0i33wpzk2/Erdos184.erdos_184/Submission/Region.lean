import Submission.CoreGap
import Submission.Reserve
import Submission.Frames

namespace EG184
noncomputable section

structure Region where
  S : Finset ℕ
  F : Finset Edge
  W : Finset ℕ
  Z : Finset ℕ
  T : Finset ℕ
  R : Finset ℕ
  us : Finset (Finset ℕ)
  p : ℕ
  hp : 100000 ≤ p
  valid : Valid S F
  core : DenseCoreGap S F p W Z
  cls : DenseClasses S F p W (S \ (W ∪ Z)) T us
  res : DenseReserve S.card p F W us R

namespace Region
variable (g : Region)
abbrev m := g.S.card
abbrev s := g.W.card
abbrev X := g.S \ (g.W ∪ g.Z)
abbrev D := g.m / g.p^16
abbrev K := g.D + g.us.card + 1
abbrev inner := inside g.F g.W
abbrev outer := g.F \ g.inner

def Thick (U V : Finset ℕ) : Prop := U ≠ V ∧ g.m^2 / g.p^48 < (between g.F U V).card
noncomputable def part (v : ℕ) : Finset ℕ :=
  open scoped Classical in
  if h : ∃ U ∈ g.us, v ∈ U then h.choose else ∅

theorem part_eq {U : Finset ℕ} (hu : U ∈ g.us) {v : ℕ} (hv : v ∈ U) : g.part v = U := by
  classical
  have h : ∃ V ∈ g.us, v ∈ V := ⟨U, hu, hv⟩
  rw [part, dif_pos h]
  by_contra ne
  exact Finset.disjoint_left.mp (g.cls.pairwiseDisjoint h.choose_spec.1 hu ne) h.choose_spec.2 hv

theorem part_spec {v : ℕ} (hv : v ∈ g.W \ g.T) : g.part v ∈ g.us ∧ v ∈ g.part v := by
  rw [← g.cls.cover] at hv
  obtain ⟨U,hU,hu⟩ := Finset.mem_biUnion.mp hv
  rw [g.part_eq hU hu]; exact ⟨hU,hu⟩

def pairLayer (U V : Finset ℕ) : Finset Edge :=
  open scoped Classical in
  if U ≠ V ∧ (between g.F U V).card ≤ g.m^2 / g.p^48 then between g.F U V else ∅
noncomputable def thin : Finset Edge := g.us.biUnion fun U => g.us.biUnion (g.pairLayer U)
noncomputable def bad : Finset ℕ := g.T ∪ g.R ∪ g.W.filter (fun v => g.D < (N g.thin g.W v).card)
abbrev clean := g.W \ g.bad
abbrev offBad := inside g.F g.clean
abbrev thinClean := g.offBad ∩ g.thin
abbrev backbone := g.offBad \ g.thinClean

end Region

/-- One small or large frame with its closed-connector budgets, before routing. -/
structure LocalFrame (g : Region) (f : Frame) : Prop where
  size_ok : 3 ≤ f.verts.length ∨ f.gaps.Nonempty
  same_class : ∀ i : f.Gap, ∃ U ∈ g.us, f.src i ∈ U ∧ f.dst i ∈ U
  gap_count : f.gaps.card ≤ g.K
  inner_forbidden : ∀ U ∈ g.us, ((g.R ∩ U) ∩ f.verts.toFinset).card ≤ 8*g.K
  forbidden : (g.R ∩ f.verts.toFinset).card ≤ g.T.card + 8*g.K

def Frame.load (f : Frame) (v : ℕ) : ℕ :=
  ∑ i : f.Gap, ((if f.src i = v then 1 else 0) + (if f.dst i = v then 1 else 0))

structure Framing (E : Multiset Edge) where
  fs : List Frame
  paid : Multiset Edge
  units : ℕ
  pay : Cost paid units
  account : paid + (fs.map Frame.fixedEdges).sum = E

namespace Framing
variable {E E' : Multiset Edge}
def price (P : Framing E) := P.units + P.fs.length
def load (P : Framing E) (v : ℕ) := (P.fs.map (Frame.load · v)).sum
structure OK (g : Region) (P : Framing E) (L : ℕ) : Prop where
  local_ok : ∀ f ∈ P.fs, LocalFrame g f
  ends : ∀ v ∈ g.W, P.load v ≤ L

def add (P : Framing E) (Q : Framing E') : Framing (E+E') where
  fs := P.fs ++ Q.fs
  paid := P.paid + Q.paid
  units := P.units + Q.units
  pay := P.pay.add Q.pay
  account := by simp only [List.map_append, List.sum_append]; exact Eq.trans (by ac_rfl) (congrArg₂ (· + ·) P.account Q.account)
@[simp] theorem price_add (P : Framing E) (Q : Framing E') : (P.add Q).price = P.price+Q.price := by simp [price, add]; omega
@[simp] theorem load_add (P : Framing E) (Q : Framing E') (v : ℕ) : (P.add Q).load v = P.load v + Q.load v := by simp [load, add]
theorem OK.add {g : Region} {P : Framing E} {Q : Framing E'} {L L' : ℕ} (hp : P.OK g L) (hq : Q.OK g L') : (P.add Q).OK g (L+L') := by
  constructor
  · intro f h; exact (List.mem_append.mp h).elim (hp.local_ok f) (hq.local_ok f)
  · intro v hv; simpa using Nat.add_le_add (hp.ends v hv) (hq.ends v hv)

def ofCost {k : ℕ} (h : Cost E k) : Framing E := ⟨[],E,k,h,by simp⟩
@[simp] theorem price_ofCost {k : ℕ} (h : Cost E k) : (ofCost h).price = k := by simp [ofCost,price]
theorem ok_ofCost {k : ℕ} (h : Cost E k) (g : Region) : (ofCost h).OK g 0 := ⟨by simp [ofCost],by simp [ofCost,load]⟩
end Framing
end
end EG184
