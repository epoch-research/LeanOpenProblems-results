import Submission.Erdos571RootPower
import Submission.Erdos571Route
import Submission.AnchorGraph

/-! # The power of the rooted anchored subdivision fits in a routed layout

For each edge of each old copy the private interiors get the same copy tag.
The only newly shared vertices are the two anchors. Root independence makes
old tagged edges genuinely distinct edges in the old power.
-/

namespace Erdos571.AnchorPower

open SimpleGraph Function AnchorGraph Route

variable {R A V X : Type*}

abbrev PV (R A : Type*) (p : ℕ) := R ⊕ Fin p × A

/-- Forget the copy tag and apply the old coloring. -/
def powColor (c : R ⊕ A → Bool) (p : ℕ) : PV R A p → Bool :=
  Sum.elim (fun r ↦ c (.inl r)) (fun ia ↦ c (.inr ia.2))

@[simp] theorem powColor_vertexMap (c : R ⊕ A → Bool) (p : ℕ) (i : Fin p) (v : R⊕A) :
    powColor c p (RootPower.vertexMap i v) = c v := by cases v <;> rfl

theorem proper_powColor {T : SimpleGraph (R⊕A)} {c : R⊕A→Bool} (hc : Proper T c) (p : ℕ) :
    Proper (RootPower.graph T p) (powColor c p) := by
  intro _ _ he
  obtain ⟨i,x,y,h,rfl,rfl⟩ := RootPower.graph_adj.mp he
  simpa using hc h

variable (T : SimpleGraph (R⊕A)) (c : R⊕A→Bool) (p : ℕ)

def tagSrc (q : Fin p × OE T c) : PV R A p := RootPower.vertexMap q.1 q.2.1.1
def tagDst (q : Fin p × OE T c) : PV R A p := RootPower.vertexMap q.1 q.2.1.2

/-- An edge in a tagged copy defines an oriented edge in the power. -/
def tagOE (q : Fin p × OE T c) : OE (RootPower.graph T p) (powColor c p) :=
  ⟨(tagSrc T c p q, tagDst T c p q), RootPower.graph_adj.mpr
    ⟨q.1, _, _, q.2.2.1, rfl, rfl⟩, by simpa [tagSrc] using q.2.2.2⟩

private def forget : PV R A p → R⊕A := Sum.map id Prod.snd

private theorem forget_tag (i : Fin p) (v : R⊕A) :
    forget p (RootPower.vertexMap i v) = v := by cases v <;> rfl

theorem tagOE_injective (hR : ∀ r s : R, ¬ T.Adj (.inl r) (.inl s)) :
    Injective (tagOE T c p) := by
  rintro ⟨i,e⟩ ⟨j,f⟩ he
  let Q := OE (RootPower.graph T p) (powColor c p)
  have h₁ : RootPower.vertexMap i e.1.1 = RootPower.vertexMap j f.1.1 :=
    congrArg (fun w : Q ↦ w.1.1) he
  have h₂ : RootPower.vertexMap i e.1.2 = RootPower.vertexMap j f.1.2 :=
    congrArg (fun w : Q ↦ w.1.2) he
  have ef : e = f := by
    apply Subtype.ext; apply Prod.ext
    · simpa only [forget_tag] using congrArg (forget p) h₁
    · simpa only [forget_tag] using congrArg (forget p) h₂
  subst f
  have ij : i = j := by
    obtain ⟨⟨u,v⟩,h,hc⟩ := e
    cases u with
    | inr a => exact congrArg Prod.fst (Sum.inr.inj h₁)
    | inl r => cases v with
               | inr a => exact congrArg Prod.fst (Sum.inr.inj h₂)
               | inl s => exact (hR r s h).elim
  rw [ij]

/-- Merely reassociate the tags: old copies keep their tag; each tagged interior
remembers the very same tag on its old edge in the layout. -/
private def rewire (t : ℕ) :
    PV (NewRoot R) (NewFree T c t) p ↪ Slot (PV R A p) (Fin p × OE T c) t where
  toFun
    | .inl (.inl b) => .inl b
    | .inl (.inr r) => .inr (.inl (.inl r))
    | .inr (i,.inl a) => .inr (.inl (.inr (i,a)))
    | .inr (i,.inr (e,l)) => .inr (.inr ((i,e),l))
  inj' := by
    rintro ((b | r) | ⟨i, a | ⟨e,l⟩⟩) ((b' | r') | ⟨j, a' | ⟨e',l'⟩⟩) h <;> simp_all

private theorem rewire_old (t : ℕ) (i : Fin p) (v : R⊕A) :
    rewire T c p t (RootPower.vertexMap i (old T c t v)) =
      .inr (.inl (RootPower.vertexMap i v)) := by cases v <;> rfl

private theorem rewire_step (t : ℕ) (i : Fin p) (e : OE T c) (j : Fin (t+2)) :
    rewire T c p t (RootPower.vertexMap i (atStep T c t e j)) =
      pt (tagSrc T c p) (tagDst T c p) t (i,e) j := by
  refine Fin.cases ?_ (fun l ↦ ?_) j
  · rw [atStep_zero, pt_zero]; exact rewire_old T c p t i e.1.1
  · refine Fin.lastCases ?_ (fun z ↦ ?_) l
    · rw [Fin.succ_last, atStep_last, pt_last]; exact rewire_old T c p t i e.1.2
    · rw [pt_int,show z.castSucc.succ = z.succ.castSucc by rfl,atStep_inner]; rfl

variable {T c p}

/-- A layout with the tagged old edges explicitly labelled realizes the new power. -/
def copy_of_tag_layout {t : ℕ} {G : SimpleGraph X}
    (L : Layout G (powColor c p) (tagSrc T c p) (tagDst T c p) t) :
    Copy (RootPower.graph (graph T c t) p) G := by
  let q := (rewire T c p t).trans L.lab
  refine ⟨⟨q,?_⟩, q.injective⟩
  intro u v huv
  obtain ⟨i,x,y,h,rfl,rfl⟩ := RootPower.graph_adj.mp huv
  obtain ⟨e,he⟩ := (adj_iff T c t).mp h
  rcases e with a | ⟨e,l⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact L.spoke (.inr (i,a))
    · exact (L.spoke (.inr (i,a))).symm
  · have hstep : G.Adj (q (RootPower.vertexMap i (atStep T c t e l.castSucc)))
                       (q (RootPower.vertexMap i (atStep T c t e l.succ))) := by
      simpa only [q,Function.Embedding.trans_apply,rewire_step] using L.step (i,e) l
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hstep
    · exact hstep.symm

/-- A standard edge-indexed layout of the old power realizes the new power. -/
def copy_of_layout {t : ℕ} {G : SimpleGraph X} (hR : ∀ r s : R, ¬T.Adj (.inl r) (.inl s))
    (L : Layout G (powColor c p)
      (fun e : OE (RootPower.graph T p) (powColor c p) => e.1.1)
      (fun e : OE (RootPower.graph T p) (powColor c p) => e.1.2) t) :
    Copy (RootPower.graph (graph T c t) p) G :=
  copy_of_tag_layout (L.pullback (.refl Bool) (.refl (PV R A p))
    ⟨_,tagOE_injective T c p hR⟩ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))

/-- A routed complete bipartite graph contains any routed ordered bipartite
pattern having at most `h` branch vertices. Used after the heavy case. -/
noncomputable def layout_of_complete [Fintype V] {H : SimpleGraph V} {col : V → Bool}
    (hc : Proper H col) {h k : ℕ} (hh : Fintype.card V ≤ h) {G : SimpleGraph X}
    (L : Layout G (Sum.elim (fun _ : Fin h ↦ false) (fun _ : Fin h ↦ true))
      (fun e : Fin h × Fin h ↦ Sum.inl e.1) (fun e ↦ Sum.inr e.2) k) :
    Layout G col (fun e : OE H col ↦ e.val.1) (fun e ↦ e.val.2) k := by
  let g : V ↪ Fin h := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hh)
  let f : V ↪ Fin h ⊕ Fin h := {
    toFun := fun v ↦ if col v then Sum.inr (g v) else Sum.inl (g v)
    inj' := by intro u v hv; dsimp only at hv; split_ifs at hv <;> simp_all }
  let q : OE H col ↪ Fin h × Fin h := {
    toFun := fun e ↦ (g e.val.1, g e.val.2)
    inj' := by
      intro e d he
      exact Subtype.ext (Prod.ext (g.injective (congrArg Prod.fst he))
        (g.injective (congrArg Prod.snd he))) }
  refine L.pullback (.refl Bool) f q ?_ ?_ ?_
  · intro v
    change Sum.elim _ _ (if col v then Sum.inr (g v) else Sum.inl (g v)) = col v
    cases col v <;> rfl
  · intro e
    change Sum.inl (g e.1.1) = if col e.1.1 then Sum.inr _ else Sum.inl _
    simp [e.property.2]
  · intro e
    have hd := hc e.property.1
    rw [e.property.2] at hd
    change Sum.inr (g e.1.2) = if col e.1.2 then Sum.inr _ else Sum.inl _
    cases h' : col e.val.2 <;> simp_all

end Erdos571.AnchorPower
