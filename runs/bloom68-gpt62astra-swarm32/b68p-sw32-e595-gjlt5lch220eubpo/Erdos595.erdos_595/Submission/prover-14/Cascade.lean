import Submission.Combo

/-! A two-stage split graph. At a split with source index `i` and target index `j`, the left
slot is fixed; all right slots lie in a selected set whose pairwise splitting index is `j`.
This prevents a tetrahedron. Color synchronization uses a second, independent comb of slots. -/
open Set Function SimpleGraph
namespace Erdos595.Cascade
open Erdos595.Comb
universe u

abbrev Cut {A K : Type u} [Preorder A] [LinearOrder K] (x y : A → K) (a : A) :=
  SplitAt (fun _ : A ↦ (· < ·) : A → K → K → Prop) x y a

theorem cut_ne {A K : Type u} [Preorder A] [LinearOrder K]
    {x y : A → K} {a : A} (h : Cut x y a) : x ≠ y := by
  rintro rfl; exact h.arc.false

-- The unique first disagreement along the secondary coordinates, tagged by their source index.
noncomputable def tag {L I B : Type u} [LinearOrder L] [WellFoundedLT L]
    (src : L → I) (f g : L → B) : Option I := by
  classical
  exact if h : ({i | f i ≠ g i} : Set L).Nonempty then some (src (wellFounded_lt.min _ h)) else none

@[simp] theorem tag_self {L I B : Type u} [LinearOrder L] [WellFoundedLT L]
    (src : L → I) (f : L → B) : tag src f f = none := by classical simp [tag]

theorem tag_comm {L I B : Type u} [LinearOrder L] [WellFoundedLT L]
    (src : L → I) (f g : L → B) : tag src f g = tag src g f := by
  classical
  simp_rw [tag, ne_comm (a := g _) (b := f _)]

theorem tag_of_cut {L I B : Type u} [LinearOrder L] [WellFoundedLT L] [LinearOrder B]
    (src : L → I) {f g : L → B} {a : L} (hc : Cut f g a) : tag src f g = some (src a) := by
  classical
  have h : ({i | f i ≠ g i} : Set L).Nonempty := ⟨a,hc.arc.ne⟩
  have e : wellFounded_lt.min _ h = a := le_antisymm (wellFounded_lt.min_le hc.arc.ne)
    (le_of_not_gt (fun hi ↦ (wellFounded_lt.min_mem _ h) (hc.eq_prior _ hi)))
  simp [tag, h, e]

/-- Data that can be chosen at one primary split. -/
structure Port (I F : Type u) where
  dest : I
  sourceSlot : F
  rightSlots : Set F

noncomputable instance portOrd (I F : Type u) : LinearOrder (Port I F) := by classical exact linearOrderOfSTO WellOrderingRel
instance (I F : Type u) : WellFoundedLT (Port I F) := by
  refine ⟨?_⟩
  change WellFounded (@WellOrderingRel (Port I F))
  exact WellOrderingRel.isWellOrder.wf
abbrev Level (I F : Type u) := I ×ₗ Port I F
abbrev SlotPair (Q K F : Type u) := (Q → K) × F

def Pure {I F : Type u} (tag : F → F → Option I) (j : I) (T : Set F) :=
  ∀ f ∈ T, ∀ g ∈ T, f ≠ g → tag f g = some j

variable {I F K : Type u} [LinearOrder I] [LinearOrder K]

structure Acts (b : F → F → Option I) (x y : SlotPair (Level I F) K F) (q : Level I F) : Prop where
  cuts : Cut x.1 y.1 q
  inc : (ofLex q).1 < (ofLex q).2.dest
  slot : x.2 = (ofLex q).2.sourceSlot
  right : y.2 ∈ (ofLex q).2.rightSlots
  pure : Pure b (ofLex q).2.dest (ofLex q).2.rightSlots
  tag_eq : b x.2 y.2 = some (ofLex q).1

def Goes (b : F → F → Option I) (x y : SlotPair (Level I F) K F) := ∃ q, Acts b x y q

def graph (b : F → F → Option I) : SimpleGraph (SlotPair (Level I F) K F) where
  Adj x y := Goes b x y ∨ Goes b y x
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun x h ↦ by
    obtain ⟨q,hq⟩ := h.elim id id
    exact hq.cuts.arc.false⟩

private theorem align {Q W : Type u} [LinearOrder Q] [LinearOrder W]
    {x y : Q → W} {q r} (h : Cut x y q) (h' : Cut x y r) : q = r := by
  rcases lt_trichotomy q r with hqr|eq|hrq
  · exact False.elim (h.arc.ne (h'.eq_prior q hqr))
  · exact eq
  · exact False.elim (h'.arc.ne (h.eq_prior r hrq))

-- In a transitive triangle only its least vertex can be on the left of the first split.
private theorem tri_align {b : F → F → Option I} (hirr : ∀ f, b f f = none)
    {x y z : SlotPair (Level I F) K F} {q r s}
    (hxy : Acts b x y q) (hxz : Acts b x z r) (hyz : Acts b y z s) :
    q = r ∧ (ofLex q).2.dest = (ofLex s).1 := by
  have hne : x.2 ≠ y.2 := fun eq ↦ by simpa [eq,hirr] using hxy.tag_eq
  have hne' : y.2 ≠ z.2 := fun eq ↦ by simpa [eq,hirr] using hyz.tag_eq
  have hqs : q < s := by
    by_contra h
    have hrs : r = s := by
      apply align hxz.cuts
      by_cases hs : s < q
      · refine ⟨fun j hj ↦ (hxy.cuts.eq_prior _ (hj.trans hs)).trans (hyz.cuts.eq_prior _ hj),?_⟩
        rw [hxy.cuts.eq_prior _ hs]; exact hyz.cuts.arc
      · have eq : q = s := le_antisymm (le_of_not_gt hs) (le_of_not_gt h)
        subst s
        exact ⟨fun j hj ↦ (hxy.cuts.eq_prior _ hj).trans (hyz.cuts.eq_prior _ hj),hxy.cuts.arc.trans hyz.cuts.arc⟩
    subst r
    exact hne (hxz.slot.trans hyz.slot.symm)
  have eq : q = r := by
    apply align _ hxz.cuts
    refine ⟨fun j hj ↦ (hxy.cuts.eq_prior _ hj).trans (hyz.cuts.eq_prior _ (hj.trans hqs)),?_⟩
    rw [← hyz.cuts.eq_prior q hqs]; exact hxy.cuts.arc
  subst r
  exact ⟨rfl,Option.some_inj.mp ((hxy.pure _ hxy.right _ hxz.right hne').symm.trans hyz.tag_eq)⟩

private theorem graph_fourFree [WellFoundedLT I]
    (b : F → F → Option I) (hb : ∀ f, b f f = none) : (graph (K:=K) b).CliqueFree 4 := by
  classical
  -- Sort by the lexicographic order of the primary branches.
  let X := Level I F → K
  let : LinearOrder F := linearOrderOfSTO WellOrderingRel
  let Key := Lex X ×ₗ F
  let key (v : SlotPair (Level I F) K F) : Key := toLex (toLex v.1,v.2)
  let e : SlotPair (Level I F) K F ≃ Key :=
    ⟨key, (fun k ↦ (ofLex (ofLex k).1,(ofLex k).2)), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have forward {x y : SlotPair (Level I F) K F} (h : key x < key y)
      (ha : (graph (K:=K) b).Adj x y) : Goes b x y := by
    apply ha.resolve_right
    rintro ⟨q,hq⟩
    have h' : toLex y.1 < toLex x.1 := ⟨q,hq.cuts.eq_prior,hq.cuts.arc⟩
    have hkey : key y < key x := Prod.Lex.left _ _ h'
    exact (lt_asymm h hkey)
  intro s hs
  let s' := s.map e.toEmbedding
  have hcard : s'.card = 4 := by simpa [s'] using hs.card_eq
  let t := s'.orderEmbOfFin hcard
  let v (i : Fin 4) := e.symm (t i)
  have mem (i : Fin 4) : v i ∈ s := by
    obtain ⟨x,hx,he⟩ := Finset.mem_map.mp (s'.orderEmbOfFin_mem hcard i)
    change e x = t i at he
    simpa [v,←he] using hx
  have hv {i j : Fin 4} (hij : i < j) : Goes b (v i) (v j) := by
    have h : key (v i) < key (v j) := t.strictMono hij
    exact forward h (hs.isClique (mem i) (mem j) (fun he ↦ h.ne (congrArg key he)))
  obtain ⟨q01,h01⟩ := hv (i:=0) (j:=1) (by decide)
  obtain ⟨q02,h02⟩ := hv (i:=0) (j:=2) (by decide)
  obtain ⟨q03,h03⟩ := hv (i:=0) (j:=3) (by decide)
  obtain ⟨q12,h12⟩ := hv (i:=1) (j:=2) (by decide)
  obtain ⟨q13,h13⟩ := hv (i:=1) (j:=3) (by decide)
  obtain ⟨q23,h23⟩ := hv (i:=2) (j:=3) (by decide)
  obtain ⟨e,d₁⟩ := tri_align hb h01 h02 h12
  have d₂ := (tri_align hb h02 h03 h23).2
  have d₃ := (tri_align hb h12 h13 h23).2
  subst q02
  exact h12.inc.ne (d₁.symm.trans (d₂.trans d₃.symm))

/-! Two basic infinite pigeonhole principles. The first is the vertex chromatic
bound for the ordinary shift graph, with palette `Set ℕ`. The second provides many
copies of an index that have the very same palette. -/
private structure ShiftIndex : Type u where
  val : ULift.{u} (Set (Set (Set ℕ)))

private theorem shift_param : ∃ (I : Type u) (_ : LinearOrder I) (_ : WellFoundedLT I),
    ∀ p : I → I → Set ℕ, ∃ i j k, i < j ∧ j < k ∧ p i j = p j k := by
  classical
  let I := ShiftIndex.{u}
  obtain ⟨l,wf⟩ := exists_wellFoundedLT I
  letI := l
  refine ⟨I,l,wf,?_⟩
  intro p
  let A (i : I) : Set (Set ℕ) := {s | ∃ j, j < i ∧ p j i = s}
  let inject (t : Set (Set (Set ℕ))) : I := ⟨ULift.up t⟩
  have inj : Injective inject := fun x y h ↦ congrArg (fun t : I ↦ t.val.down) h
  have hn : ¬ Injective A := fun ha ↦ cantor_injective (A ∘ inject) (ha.comp inj)
  obtain ⟨i,j,he,hij⟩ := not_injective_iff.mp hn
  have aux {a b} (hab : a < b) (h : A a = A b) : ∃ i j k, i < j ∧ j < k ∧ p i j = p j k := by
    have hm : p a b ∈ A b := ⟨a,hab,rfl⟩
    obtain ⟨d,hd,heq⟩ := (show p a b ∈ A a from h ▸ hm)
    exact ⟨d,a,b,hd,hab,heq⟩
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ aux h he) (fun h ↦ aux h he.symm)

private theorem clone_param : ∃ (E : Type u) (_ : LinearOrder E) (_ : WellFoundedLT E),
    ∀ p : E → Set ℕ, ∃ d : Set ℕ, ∀ c : E → ℕ,
      ∃ u v, u < v ∧ p u = d ∧ p v = d ∧ c u = c v := by
  classical
  let E := ULift.{u} (Set (Set ℕ × ℕ))
  obtain ⟨l,wf⟩ := exists_wellFoundedLT E
  letI := l
  refine ⟨E,l,wf,?_⟩
  intro p
  by_contra! h
  choose f hf using h
  let g (e : E) : Set ℕ × ℕ := (p e,f (p e) e)
  have hg : Injective g := by
    intro e e' he
    have hd := congrArg Prod.fst he
    have hn := congrArg Prod.snd he
    change p e = p e' at hd
    change f (p e) e = f (p e') e' at hn
    by_contra hne
    rw [← hd] at hn
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact hf (p e) _ _ hlt rfl hd.symm hn
    · exact hf (p e) _ _ hlt hd.symm rfl hn.symm
  exact cantor_injective (g ∘ ULift.up) (hg.comp ULift.up_injective)

theorem solution : ∃ (V : Type u) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ col : V → V → ℕ, ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      col x y = col x z ∧ col x y = col y z := by
  classical
  obtain ⟨I,ilo,iwf,hI⟩ := shift_param.{u}
  letI := ilo
  letI := iwf
  obtain ⟨E,elo,ewf,hE⟩ := clone_param.{u}
  letI := elo
  letI := ewf
  let L := I ×ₗ E
  let src (t : L) := (ofLex t).1
  let pos (i : I) (a : E) : L := toLex (i,a)
  obtain ⟨B,blo,hB⟩ := alphabet L (I → I → Set ℕ)
  letI := blo
  let F := L → B
  let b := tag (B := B) src
  let Q := Level I F
  let make (i j : I) (f : F) (T : Set F) : Q := toLex (i,⟨j,f,T⟩)
  obtain ⟨K,klo,hK⟩ := alphabet Q (F → F → ℕ)
  letI := klo
  let V := SlotPair Q K F
  let G : SimpleGraph V := graph b
  refine ⟨V,G,graph_fourFree b (tag_self _),?_⟩
  intro col
  let cm (x y : Q → K) (f g : F) := col (x,f) (y,g)
  obtain ⟨z,x,hxz,hm⟩ := hK cm
  let D (q : Q) (f g : F) := cm (x q) z f g
  let P (f g : F) (i j : I) : Set ℕ := {n | ∃ T : Set F, Pure b j T ∧ g ∈ T ∧ D (make i j f T) f g = n}
  obtain ⟨zf,f,hf,hh⟩ := hB P
  let d (i j : I) (e : E) := P (f (pos i e)) zf i j
  have matchP {s t : L} (hst : s < t) (i j : I) : P (f s) (f t) i j = P (f s) zf i j :=
    congrFun (congrFun (hh s t hst) i) j
  have toothTag {s t : L} (hst : s < t) : b (f s) (f t) = some (src s) :=
    tag_of_cut _ ((hf s).tooth (hf t) hst)
  choose S hS using fun i j : I ↦ hE (d i j)
  obtain ⟨i,j,k,hij,hjk,hp⟩ := hI S
  obtain ⟨a,_,_,ha,_⟩ := hS i j (fun _ ↦ 0)
  let ft := f (pos i a)
  let fb (u : E) := f (pos j u)
  let domain := {u : E | d j k u = S j k}
  let T := fb '' domain
  have pureT : Pure b j T := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hne
    by_cases h : u = v
    · exact (hne (congrArg fb h)).elim
    · rcases lt_or_gt_of_ne h with huv | hvu
      · exact toothTag (s:=pos j u) (t:=pos j v) (Prod.Lex.right _ huv)
      · rw [show b (fb u) (fb v) = b (fb v) (fb u) from tag_comm _ _ _]
        exact toothTag (s:=pos j v) (t:=pos j u) (Prod.Lex.right _ hvu)
  let q := make i j ft T
  obtain ⟨u,v,huv,hu,hv,he⟩ := hS j k (fun w ↦ D q ft (fb w))
  have uT : fb u ∈ T := ⟨u,hu,rfl⟩
  have vT : fb v ∈ T := ⟨v,hv,rfl⟩
  have cross (e : E) : pos i a < pos j e := Prod.Lex.left _ _ hij
  have mS : D q ft (fb u) ∈ S i j := by
    have hmem : D q ft (fb u) ∈ P ft (fb u) i j := ⟨T,pureT,uT,rfl⟩
    exact (show P ft (fb u) i j = S i j from (matchP (cross u) i j).trans ha) ▸ hmem
  have main : D q ft (fb u) ∈ P (fb u) (fb v) j k := by
    rw [show P (fb u) (fb v) j k = d j k u from matchP (Prod.Lex.right _ huv) j k,hu,←hp]
    exact mS
  obtain ⟨T',hTT',hTv,hn⟩ := main
  let r := make j k (fb u) T'
  have hqr : q < r := Prod.Lex.left _ _ hij
  refine ⟨(x q,ft),(x r,fb u),(z,fb v),?_,?_,?_,?_,?_⟩
  · exact Or.inl ⟨q,(hxz q).tooth (hxz r) hqr,hij,rfl,uT,pureT,toothTag (cross u)⟩
  · exact Or.inl ⟨q,hxz q,hij,rfl,vT,pureT,toothTag (cross v)⟩
  · exact Or.inl ⟨r,hxz r,hjk,rfl,hTv,hTT',toothTag (s:=pos j u) (t:=pos j v) (Prod.Lex.right _ huv)⟩
  · exact (congrFun (congrFun (hm q r hqr) ft) (fb u)).trans he
  · exact (congrFun (congrFun (hm q r hqr) ft) (fb u)).trans hn.symm

end Erdos595.Cascade
