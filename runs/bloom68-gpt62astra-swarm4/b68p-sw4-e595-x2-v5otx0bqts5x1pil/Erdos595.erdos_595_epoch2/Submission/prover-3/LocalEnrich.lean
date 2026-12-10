import Submission.LayerStep
import Submission.Enriched

/-! Construction of a lexicographic host from arbitrarily large ordered shift layers. -/
namespace Erdos595.Solution
namespace EStack
universe u
open SimpleGraph

structure Kit {U : Type u} (R : SimpleGraph U) (C : Type u) where
  D : Type u
  lay : Layer R D C

variable {U I C : Type u} {R : SimpleGraph U} [LinearOrder I]

structure Stack (R : SimpleGraph U) (I C : Type u) [LinearOrder I] where
  D : I → Type u
  lay : ∀ i, Layer R (D i) C
  enc : ∀ i : I, ((j : I) → j < i → (lay j).L → C) ↪ D i

private noncomputable def stepKit (src : ∀ D : Type u, Nonempty (Layer R D C))
    (i : I) (p : ∀ j : I, j < i → Kit R C) : Kit R C :=
  let D := (j : I) → (hj : j < i) → (p j hj).lay.L → C
  ⟨D,(src D).some⟩

noncomputable def buildStack [WellFoundedLT I]
    (src : ∀ D : Type u, Nonempty (Layer R D C)) : Stack R I C := by
  let k := wellFounded_lt.fix (C := fun _ : I => Kit R C) (stepKit src)
  have ke (i : I) : k i = stepKit src i (fun j _ ↦ k j) := wellFounded_lt.fix_eq _ _
  refine { D := fun i => (k i).D, lay := fun i => (k i).lay, enc := fun i => ?_ }
  exact (Equiv.cast (congrArg Kit.D (ke i)).symm).toEmbedding

variable (S : Stack R I C)
abbrev Stack.Row := Lex (∀ i, (S.lay i).L)

@[implicit_reducible] noncomputable def rowOrder [WellFoundedLT I] : LinearOrder S.Row := by
  letI (i : I) : LinearOrder (S.lay i).L := (S.lay i).ord
  exact inferInstanceAs (LinearOrder (Lex (∀ i, (S.lay i).L)))

def rowGraph : SimpleGraph S.Row where
  Adj x y := ∃ i, (∀ j < i, ofLex x j = ofLex y j) ∧ (S.lay i).G.Adj (ofLex x i) (ofLex y i)
  symm.symm _ _ h := h.elim fun i ⟨he,ha⟩ => ⟨i, fun j hj => (he j hj).symm, ha.symm⟩
  loopless.irrefl _ h := h.elim fun _ ⟨_,ha⟩ => ha.ne rfl

private def Prefix (i : I) (p : ∀ j, j < i → (S.lay j).L) (x : S.Row) : Prop :=
  ∀ j (hj : j < i), ofLex x j = p j hj
private def Fiber (i : I) (p : ∀ j, j < i → (S.lay j).L) (s : (S.lay i).L) : Set S.Row :=
  { x | Prefix S i p x ∧ ofLex x i = s }

private structure Data (i : I) where
  main : (S.lay i).L
  y : (S.lay i).L → S.Row
  l : S.D i → C → U → (S.lay i).L
  w : S.D i → C → U → S.Row

private def fiberD (i : I) (p : ∀ j : I, j < i → Data S j) :=
  Fiber S i (fun j hj => (p j hj).main)

private def profile (col : S.Row → S.Row → C) (i : I) (p : ∀ j : I, j < i → Data S j)
    (x : S.Row) : S.D i := S.enc i (fun j hj s => col ((p j hj).y s) x)

private structure Good (col : S.Row → S.Row → C) (i : I)
    (p : ∀ j : I, j < i → Data S j) (e : Data S i) : Prop where
  y_mem : ∀ s, e.y s ∈ fiberD S i p s
  good : ∀ z ∈ fiberD S i p e.main, ∃ s : (S.lay i).L,
    (S.lay i).ord.lt s e.main ∧ (S.lay i).G.Adj s e.main ∧
      profile S col i p (e.y s) = profile S col i p z ∧
      let d := profile S col i p z
      let m := col (e.y s) z
      LayerCopySpec R (S.lay i) S.Row (fiberD S i p) (profile S col i p) col d m
        (e.l d m) (e.w d m)

private theorem neL (hR : ∃ a b, R.Adj a b) (i : I) : Nonempty (S.lay i).L := by
  classical
  by_contra hn
  have : IsEmpty (S.lay i).L := not_nonempty_iff.mp hn
  obtain ⟨a,b,h⟩ := hR
  obtain ⟨k,_⟩ := (S.lay i).rich (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  exact isEmptyElim (k a)

private theorem existsGood (hR : ∃ a b, R.Adj a b) (col : S.Row → S.Row → C) (i : I)
    (p : ∀ j : I, j < i → Data S j) : ∃ e, Good S col i p e := by
  classical
  have hf (s : (S.lay i).L) : (fiberD S i p s).Nonempty := by
    let x : S.Row := toLex fun j => if hj : j = i then hj ▸ s else
      if hj' : j < i then (p j hj').main else (neL S hR j).some
    refine ⟨x, ?_, ?_⟩
    · intro j hj; simp only [x, ofLex_toLex, dif_neg hj.ne, dif_pos hj]
    · simp [x]
  let e := selectLayer R hR (S.lay i) S.Row (fiberD S i p) hf (profile S col i p) col
  exact ⟨⟨e.r,e.y,e.l,e.w⟩, e.y_mem, e.good⟩

variable [WellFoundedLT I]

private noncomputable def archived (hR : ∃ a b, R.Adj a b) (col : S.Row → S.Row → C) :
    ∀ i, Data S i := wellFounded_lt.fix fun i p => (existsGood S hR col i p).choose

private theorem archived_good (hR : ∃ a b, R.Adj a b) (col : S.Row → S.Row → C) (i : I) :
    Good S col i (fun j _ => archived S hR col j) (archived S hR col i) := by
  have he : archived S hR col i = (existsGood S hR col i (fun j _ => archived S hR col j)).choose := by
    unfold archived; rw [WellFounded.fix_eq]
  rw [he]; exact (existsGood S hR col i _).choose_spec

/-- Reading off the chosen branch, with one pole and one rim at each level. -/
noncomputable def make (hR : ∃ a b, R.Adj a b) : Enriched R I C := by
  classical
  letI childOrd (i : I) : LinearOrder (S.lay i).L := (S.lay i).ord
  letI Xord : LinearOrder S.Row := rowOrder S
  refine { X := S.Row, lex := Xord, G := rowGraph S, comb := ?_ }
  dsimp only
  intro col
  let e := archived S hR col
  let prev (i : I) := fun j (_ : j < i) => e j
  have good (i : I) : Good S col i (prev i) (e i) := archived_good S hR col i
  let z : S.Row := toLex fun i => (e i).main
  have hz (i : I) : z ∈ fiberD S i (prev i) (e i).main := ⟨fun _ _ => rfl,rfl⟩
  choose s hslt hsadj hprof hcp using fun i => (good i).good z (hz i)
  let d i := profile S col i (prev i) z
  let y i := (e i).y (s i)
  let m i := col (y i) z
  let w i := (e i).w (d i) (m i)
  let l i := (e i).l (d i) (m i)
  have cp (i : I) : LayerCopySpec R (S.lay i) S.Row (fiberD S i (prev i))
      (profile S col i (prev i)) col (d i) (m i) (l i) (w i) := hcp i
  have py (i : I) : y i ∈ fiberD S i (prev i) (s i) := (good i).y_mem (s i)
  -- Any later entry from the same profile sits beyond the earlier pole, with the same ray color.
  have pole {i j : I} (hij : i < j) {t : S.Row} {a : (S.lay j).L}
      (ht : t ∈ fiberD S j (prev j) a) (hpr : profile S col j (prev j) t = d j) :
      y i < t ∧ (rowGraph S).Adj (y i) t ∧ col (y i) t = m i := by
    have past (k : I) (hki : k < i) : ofLex (y i) k = ofLex t k :=
      ((py i).1 k hki).trans ((ht.1 k (hki.trans hij)).symm)
    have ht0 : ofLex t i = (e i).main := ht.1 i hij
    have hy0 : ofLex (y i) i = s i := (py i).2
    have lt0 : ofLex (y i) i < ofLex t i := by rw [hy0,ht0]; exact hslt i
    have adj0 := hsadj i
    rw [← hy0, ← ht0] at adj0
    have he := (S.enc j).injective hpr
    exact ⟨⟨i,past,lt0⟩, ⟨i,past,adj0⟩, congrFun (congrFun (congrFun he i) hij) (s i)⟩
  refine ⟨y,w,m,fun i j hij => pole hij (py j) (hprof j),
    fun i j hij a => pole hij ((cp j).mem a) ((cp j).profile a), ?_, ?_⟩
  · intro i a b
    have ha := (cp i).mem a
    have hb := (cp i).mem b
    have past (j : I) (hj : j < i) : ofLex (w i a) j = ofLex (w i b) j :=
      (ha.1 j hj).trans (hb.1 j hj).symm
    constructor
    · rintro ⟨j,hpre,hadj⟩
      rcases lt_trichotomy j i with hji|rfl|hij
      · exact (hadj.ne (past j hji)).elim
      · rw [ha.2,hb.2] at hadj; exact ((cp j).adj a b).mp hadj
      · have he := (cp i).consistent a b (ha.2.symm.trans ((hpre i hij).trans hb.2))
        exact (hadj.ne (congrArg (fun x : S.Row => ofLex x j) he)).elim
    · intro hab
      exact ⟨i,past,ha.2.symm ▸ hb.2.symm ▸ ((cp i).adj a b).mpr hab⟩
  · intro i a b hab hlt
    have ha := (cp i).mem a
    have hb := (cp i).mem b
    apply (cp i).mono a b hab
    obtain ⟨j,hpre,hlt'⟩ := hlt
    rcases lt_trichotomy j i with hji|rfl|hij
    · exact (hlt'.ne ((ha.1 j hji).trans (hb.1 j hji).symm)).elim
    · change ofLex (w j a) j < ofLex (w j b) j at hlt'
      rwa [ha.2,hb.2] at hlt'
    · exact (((cp i).adj a b).mpr hab).ne (ha.2.symm.trans ((hpre i hij).trans hb.2)) |>.elim

end EStack
end Erdos595.Solution
