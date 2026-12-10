import Submission.StaticFrontInput
import Submission.MarkStart

/-!
# The actual fixed-role marked germ frontend

Use the authentic sequence of split records, without replacing the marked site
array by independent points. Both moving endpoints have seven witness circles
with a row-global opposite site and a truly static site. Their coordinate
fields use the same fourteen seed sites. The unary projections and all later
predicates are projections of one and the same retained-mark ultrafilter.
-/
noncomputable section
namespace Erdos104.StaticSeedInput
open Filter Finset Function
open StaticFront MarkRows SplitGerms
open scoped Erdos104.StaticFront Erdos104.SplitGerms

variable (P : Sequence)
abbrev RowMark (n : ℕ) := (P.row n).E
abbrev Scale (n : ℕ) := (P.row n).width
abbrev Choice := Selected (fun n => (P.row n).b) (fun n => (P.row n).c) 7

/-- A chosen two-sided seed family, together with its **one** mark filter. -/
structure Sample where
  sel : Choice P
  lim : sel.Limit (Scale P)
  substantial : ∀n, Scale P n^2 ≤ SevenSeeds.densityLoss 2 P.D 7 * (sel.H n).card
  generic : (lim.V : Filter _) ≤ MarkGeneric.densityFilter fun n => ↥(sel.H n)

theorem capped (R : Row) (r s:Fin 3) (hrs:r≠s) :
    Capped univ (fun e:R.E => R.flag e r) (fun e:R.E => R.flag e s) 2 := by
  classical
  intro i j
  convert R.cap r s hrs i j using 1
  congr 1; ext e; simp

/-- No genericity or circle data supplied by hand: generate from the literal
static input obtained by failing the single absolute static quota. -/
theorem sample : Nonempty (Sample P) := by
  classical
  obtain ⟨s,hs,t,ht⟩ := startup (fun n => (P.row n).b) (fun n => (P.row n).c) P.atTop_width
    2 P.D 7 (by decide) P.pos (fun n => (P.row n).sites_le 0) (fun n => (P.row n).sites_le 1)
    (fun n => capped (P.row n) 0 1 (by decide)) P.dense (fun n => by simpa only [mul_comm 8] using P.room n)
  exact ⟨⟨s,t,hs,ht⟩⟩

abbrev base := kPlane.conj
abbrev bar := LPlane.conj
@[simp] theorem bar_ground (x:kC) : bar (algebraMap kC LC x)=algebraMap kC LC (base x) := rfl

def onPair {R S : Type*} [Semiring R] [Semiring S] (f:R→+*S) (p:R×R) : S×S := (f p.1,f p.2)
abbrev inc := onPair (algebraMap kC LC)
def hit (p q : LC×LC) : Prop := (q.1-p.1)*(q.2-p.2)=1

theorem hit_rev {p q : LC×LC} (h : hit p q) : (p.1-q.1)*(p.2-q.2)=1 := by
  rw [←h]; ring

namespace RowData
variable (R:Row)

/-- Original split site and center tuples, with exact coordinatewise conjugation. -/
def point (r:Fin 3) (j:R.Sites r) : LC×LC := (R.split.z ⟨r,j⟩,R.split.w ⟨r,j⟩)
def center (e:R.E) : LC×LC := (R.split.Z e,R.split.W e)
def anchor (j:R.Sites 2) : kC×kC := let u := (R.split.fixed j).choose; (u,base u)

@[simp] theorem const_anchor (j:R.Sites 2) : inc (anchor R j)=point R 2 j := by
  obtain ⟨h₁,h₂⟩ := (R.split.fixed j).choose_spec
  exact Prod.ext h₁.symm h₂.symm

theorem point_real (r) (i:R.Sites r) : bar (point R r i).1=(point R r i).2 := R.split.conjSite _
theorem anchor_real (i:R.Sites 2) : base (anchor R i).1=(anchor R i).2 := rfl
theorem center_real (e) : bar (center R e).1=(center R e).2 := R.split.conjCenter _
theorem incident (e) (r:Fin 3) : hit (point R r (R.flag e r)) (center R e) := R.split.hit e r

theorem inj_z (r:Fin 3) : Injective fun i => (point R r i).1 := by
  intro i j h; exact Sigma.mk.inj_iff.mp (R.split.inj_z h) |>.2 |> eq_of_heq

theorem diff_z {r s:Fin 3} (h : r≠s) (i:R.Sites r) (j:R.Sites s) :
    (point R r i).1≠(point R s j).1 := fun he => h (congrArg Sigma.fst (R.split.inj_z he))

theorem inj_anchor : Injective fun i => (inc (anchor R i)).1 := by simpa only [const_anchor] using inj_z R 2

theorem moving {r:Fin 3} (hr:r≠2) (j:R.Sites r) : Transcendental kC (point R r j).1 ∧
    Transcendental kC (point R r j).2 := R.split.moving r hr j

theorem moving_off {r:Fin 3} (hr:r≠2) (j:R.Sites r) : (point R r j).1 ∉ (algebraMap kC LC).fieldRange :=
  (transcendental_iff_outside _).mp (moving R hr j).1

/-- These are the same centers as in the original tile, with no repetitions. -/
def centers : R.E ↪ LC×LC := ⟨center R,fun _ _ h => R.split.inj_Z (congrArg Prod.fst h)⟩
end RowData

namespace Sample
open RowData
variable {P} (S:Sample P)
abbrev Mark := S.sel.Mark
abbrev Left := S.sel.Left
abbrev Right := S.sel.Right
abbrev V := S.lim.V
abbrev VB := S.lim.VB
abbrev VC := S.lim.VC
abbrev πB := S.sel.πB
abbrev πC := S.sel.πC

def A (m:S.Mark) : kC×kC := anchor (P.row m.1) ((P.row m.1).a m.2.1)
def B (i:S.Left) : LC×LC := point (P.row i.1) 0 i.2.1
def C (i:S.Right) : LC×LC := point (P.row i.1) 1 i.2.1
def Q (m:S.Mark) : LC×LC := center (P.row m.1) m.2.1

/-- Row-global arrays of fourteen true seed sites. Each seed is independent of
which mark, which unary endpoint, and which test is eventually considered. -/
def seedB (n:ℕ) (j:Fin 7) : LC×LC := point (P.row n) 0 (S.sel.seedB n j)
def seedC (n:ℕ) (j:Fin 7) : LC×LC := point (P.row n) 1 (S.sel.seedC n j)

/-- The other end at each unary witness comes from the genuine static roster. -/
def AB (i:S.Left) (j:Fin 7) : kC×kC := anchor (P.row i.1) ((P.row i.1).a (S.sel.witnessB i.1 i.2 j))
def AC (i:S.Right) (j:Fin 7) : kC×kC := anchor (P.row i.1) ((P.row i.1).a (S.sel.witnessC i.1 i.2 j))
def QB (i:S.Left) (j:Fin 7) : LC×LC := center (P.row i.1) (S.sel.witnessB i.1 i.2 j)
def QC (i:S.Right) (j:Fin 7) : LC×LC := center (P.row i.1) (S.sel.witnessC i.1 i.2 j)

variable {S}
/-- Actual noncollapse and digit conditions for all seven witnesses. -/
theorem shapeB (i:S.Left) : Injective (S.QB i) ∧ ∀j,
    inc (S.AB i j) ≠ S.seedC i.1 j ∧ hit (S.B i) (S.QB i j) ∧
    hit (inc (S.AB i j)) (S.QB i j) ∧ hit (S.seedC i.1 j) (S.QB i j) := by
  refine ⟨(centers (P.row i.1)).injective.comp (S.sel.witnessB i.1 i.2).injective,?_⟩
  intro j
  let t := S.sel.witnessB i.1 i.2 j
  have h := S.sel.nearB i.1 i.2 j
  dsimp only [B,AB,seedC,QB]; rw [const_anchor]
  refine ⟨fun eq => (diff_z (P.row i.1) (by decide : (2:Fin 3)≠1) _ _ (congrArg Prod.fst eq)), ?_,
    incident (P.row i.1) t 2, ?_⟩
  · rw [←h.1]; exact incident (P.row i.1) t 0
  · rw [←h.2]; exact incident (P.row i.1) t 1

theorem shapeC (i:S.Right) : Injective (S.QC i) ∧ ∀j,
    inc (S.AC i j) ≠ S.seedB i.1 j ∧ hit (S.C i) (S.QC i j) ∧
    hit (inc (S.AC i j)) (S.QC i j) ∧ hit (S.seedB i.1 j) (S.QC i j) := by
  refine ⟨(centers (P.row i.1)).injective.comp (S.sel.witnessC i.1 i.2).injective,?_⟩
  intro j
  let t := S.sel.witnessC i.1 i.2 j
  have h := S.sel.nearC i.1 i.2 j
  dsimp only [C,AC,seedB,QC]; rw [const_anchor]
  refine ⟨fun eq => (diff_z (P.row i.1) (by decide : (2:Fin 3)≠0) _ _ (congrArg Prod.fst eq)), ?_,
    incident (P.row i.1) t 2, ?_⟩
  · rw [←h.1]; exact incident (P.row i.1) t 1
  · rw [←h.2]; exact incident (P.row i.1) t 0

theorem marked (m:S.Mark) : hit (inc (S.A m)) (S.Q m) ∧ hit (S.B (S.πB m)) (S.Q m) ∧
    hit (S.C (S.πC m)) (S.Q m) := by
  dsimp only [A]; rw [const_anchor]
  exact ⟨incident _ _ 2,incident _ _ 0,incident _ _ 1⟩

theorem distinct (m:S.Mark) : (inc (S.A m)).1≠(S.B (S.πB m)).1 ∧
    (inc (S.A m)).1≠(S.C (S.πC m)).1 ∧ (S.B (S.πB m)).1≠(S.C (S.πC m)).1 := by
  dsimp only [A]; rw [const_anchor]
  exact ⟨diff_z _ (by decide : (2:Fin 3)≠0) _ _,diff_z _ (by decide : (2:Fin 3)≠1) _ _,
    diff_z _ (by decide : (0:Fin 3)≠1) _ _⟩

theorem realA (m:S.Mark) : base (S.A m).1=(S.A m).2 := rfl
theorem realB (i:S.Left) : bar (S.B i).1=(S.B i).2 := point_real ..
theorem realC (i:S.Right) : bar (S.C i).1=(S.C i).2 := point_real ..
theorem realQ (m:S.Mark) : bar (S.Q m).1=(S.Q m).2 := center_real ..
theorem realSeedB (n j) : bar (S.seedB n j).1=(S.seedB n j).2 := point_real ..
theorem realSeedC (n j) : bar (S.seedC n j).1=(S.seedC n j).2 := point_real ..

theorem movingB (i:S.Left) : (S.B i).1 ∉ (algebraMap kC LC).fieldRange := moving_off _ (by decide : (0:Fin 3)≠2) _
theorem movingC (i:S.Right) : (S.C i).1 ∉ (algebraMap kC LC).fieldRange := moving_off _ (by decide : (1:Fin 3)≠2) _

/-- The static abscissa in the joint germ cannot be predicted from a B-site,
including from arbitrary changing (not only definable) predicted values. -/
theorem avoidB (f:S.Left→LC) : ¬∀ᶠm in S.V,(algebraMap kC LC (S.A m).1) = f (S.πB m) := by
  apply Ultrafilter.eventually_not.mp
  apply S.lim.diffuseB P.atTop_width (fun n => (P.row n).a) (fun n a => (inc (anchor (P.row n) a)).1)
      (fun n => inj_anchor _) (K:=2) (fun n => capped (P.row n) 2 0 (by decide))
  intro n
  exact (Fintype.card_coe _).le.trans ((card_le_univ _).trans ((P.row n).sites_le 0))

theorem avoidC (f:S.Right→LC) : ¬∀ᶠm in S.V,(algebraMap kC LC (S.A m).1) = f (S.πC m) := by
  apply Ultrafilter.eventually_not.mp
  apply S.lim.diffuseC P.atTop_width (fun n => (P.row n).a) (fun n a => (inc (anchor (P.row n) a)).1)
      (fun n => inj_anchor _) (K:=2) (fun n => capped (P.row n) 2 1 (by decide))
  intro n
  exact (Fintype.card_coe _).le.trans ((card_le_univ _).trans ((P.row n).sites_le 1))

end Sample
end Erdos104.StaticSeedInput
