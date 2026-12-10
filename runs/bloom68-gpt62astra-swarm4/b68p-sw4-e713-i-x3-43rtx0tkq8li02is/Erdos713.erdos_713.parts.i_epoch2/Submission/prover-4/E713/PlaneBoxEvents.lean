import Submission.E713.PlaneBoxBasic

/-! Codes for individual defects of the tested corner of an ordered pencil box. -/

open Finset
open scoped Classical
namespace E713.Pencil.PlaneBoxDetail
noncomputable section

variable {V : Type*} {G : SimpleGraph V} (A : Axis G)

/-- Either no occupant, or the sole occupant violates the corner-label exclusion. -/
def BadCell (x : A.Row × A.Col) : Prop := ¬ ∃ p, A.cell x.1 x.2 = some p ∧ A.CornerOK p

/-- The opposite occupied corners do not have an eligible diagonal. -/
def MissDiag (I : Finset V) (z : A.Box) : Prop :=
  ∃ p q, A.cell z.1 z.2.2.1 = some p ∧ A.cell z.2.1 z.2.2.2 = some q ∧ ¬ A.DiagOK I p q

/-- Both side-neighbors of the upper-left occupant are adjacent to it in the graph. -/
def ForkAt (z : A.Box) (p : V) : Prop :=
  A.cell z.1 z.2.2.1 = some p ∧ ∃ b e, A.cell z.1 z.2.2.2 = some b ∧
    A.cell z.2.1 z.2.2.1 = some e ∧ G.Adj p b ∧ G.Adj p e

/-- The center of a fork fixes its cell. The two other occupants are individually
forced common neighbors, so their cells fix the entire ordered box. -/
theorem fork_unique (hG : Linear G) {x y : A.Box} {p : V} (hx : ForkAt A x p)
    (hy : ForkAt A y p) : x = y := by
  rcases x with ⟨r,s,c,t⟩
  rcases y with ⟨r',s',c',t'⟩
  obtain ⟨ha,b,e,hb,he,hab,hae⟩ := hx
  obtain ⟨ha',b',e',hb',he',hab',hae'⟩ := hy
  obtain ⟨rfl,rfl⟩ := cell_unique A hG ha ha'
  obtain rfl := hG (cell_adj ha).1.ne (cell_adj hb).1 hab (cell_adj hb').1 hab'
  obtain rfl := hG (cell_adj ha).2.ne (cell_adj he).2 hae (cell_adj he').2 hae'
  obtain rfl := (cell_unique A hG hb hb').2
  obtain rfl := (cell_unique A hG he he').1
  rfl

variable [Fintype V]

/-- No loss of a factor of the pencil size: an ordered pair of opposite occupants
specifies both row/column pairs. -/
theorem count_missDiag (hG : Linear G) (I : Finset V) : count (MissDiag A I) ≤ A.badD I := by
  unfold Axis.badD
  apply count_codes _ (fun z w => A.cell z.1 z.2.2.1 = some w.1 ∧ A.cell z.2.1 z.2.2.2 = some w.2)
  · rintro z ⟨p,q,hp,hq,hno⟩
    exact ⟨(p,q), mem_filter.mpr ⟨mem_univ _, hno⟩, hp,hq⟩
  · rintro ⟨r,s,c,t⟩ ⟨r',s',c',t'⟩ w ⟨ha,hd⟩ ⟨ha',hd'⟩
    obtain ⟨rfl,rfl⟩ := cell_unique A hG ha ha'
    obtain ⟨rfl,rfl⟩ := cell_unique A hG hd hd'
    rfl

theorem count_fork (hG : Linear G) : count (fun z => ∃ p, ForkAt A z p) ≤ Fintype.card V := by
  rw [← card_univ]
  apply count_codes _ (ForkAt A) _ (fork_unique A hG)
  rintro z ⟨p,hp⟩
  exact ⟨p,mem_univ _,hp⟩

/-- Non-holes with a bad corner inject into the infinity line and the two neighborhoods:
no single point can be the occupant of two distinct cells. -/
theorem count_badCell [DecidableRel G.Adj] (hG : Linear G) (D : ℕ) (hD : ∀ v, G.degree v ≤ D) :
    count (BadCell A) ≤ A.holeCells + (2*D+1) := by
  let hole := fun x : A.Row × A.Col => A.cell x.1 x.2 = none
  let ill := fun x : A.Row × A.Col => ∃ p, A.cell x.1 x.2 = some p ∧ ¬ A.CornerOK p
  have cover : count (BadCell A) ≤ count (fun x => hole x ∨ ill x) := by
    apply count_mono
    intro x hx
    cases hp : A.cell x.1 x.2 with
    | none => exact Or.inl hp
    | some p => exact Or.inr ⟨p,hp,fun hok => hx ⟨p,hp,hok⟩⟩
  have hh : count hole = A.holeCells := count_eq_filter _
  let t := insert A.l (G.neighborFinset A.h ∪ G.neighborFinset A.v)
  have ht : t.card ≤ 2*D+1 := by
    have hi := card_insert_le A.l (G.neighborFinset A.h ∪ G.neighborFinset A.v)
    have hu := card_union_le (G.neighborFinset A.h) (G.neighborFinset A.v)
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hu
    have hh' := hD A.h
    have hv' := hD A.v
    dsimp [t]
    omega
  have hi : count ill ≤ t.card := by
    apply count_codes _ (fun x p => A.cell x.1 x.2 = some p)
    · rintro x ⟨p,hp,hbad⟩
      refine ⟨p,?_,hp⟩
      simp only [t, mem_insert, mem_union, SimpleGraph.mem_neighborFinset]
      unfold Axis.CornerOK at hbad
      tauto
    · intro x y p hx hy
      obtain ⟨hr,hc⟩ := cell_unique A hG hx hy
      exact Prod.ext hr hc
  exact cover.trans (count_or_le hh.le (hi.trans ht))

end
end E713.Pencil.PlaneBoxDetail
