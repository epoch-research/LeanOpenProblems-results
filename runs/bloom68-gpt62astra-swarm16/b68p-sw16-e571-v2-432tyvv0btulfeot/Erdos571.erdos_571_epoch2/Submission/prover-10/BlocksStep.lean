import Submission.ApexGraph
import Submission.Blocks
import Submission.Incidence

/-! Construct disjoint dense petals inside apex-subdivisions. -/

namespace Erdos571.Blocks

open SimpleGraph
variable {X Y L A B C : Type} {R : X → Y → Prop} {k : ℕ}

/-- Height on a subdividing chain (unused value at an apex). -/
private def ht : Step.Vertex R k → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr _) => k+1
  | .inr (.inl _) => k+2
  | .inr (.inr (_,i)) => i.val+1

private lemma ht_node (e : Step.Edge R) (i : Fin (k+2)) : ht (Step.node e i) = i.val := by
  induction i using Fin.cases with
  | zero => rw [Step.node_zero]; rfl
  | succ i =>
    induction i using Fin.lastCases with
    | last => rw [show (Fin.last k).succ = Fin.last (k+1) from rfl,Step.node_last]; rfl
    | cast i => rw [Step.node_mid]; rfl

private lemma node_ne_apex (e : Step.Edge R) (i : Fin (k+2)) (z : Bool) :
    Step.node e i ≠ Step.apex z := by
  intro h
  have he := congrArg ht h
  rw [ht_node] at he
  change i.val = k+2 at he; omega

private lemma stepRecover (e f : Step.Edge R) (i : Fin (k+1))
    (h : Step.node e i.castSucc = Step.node f i.castSucc)
    (h' : Step.node e i.succ = Step.node f i.succ) : e = f := by
  cases k with
  | zero =>
    have hi : i=0 := Fin.ext (by omega)
    subst i
    change Step.node e (0:Fin 2) = Step.node f (0:Fin 2) at h
    change Step.node e (Fin.last 1) = Step.node f (Fin.last 1) at h'
    rw [Step.node_zero,Step.node_zero] at h
    rw [Step.node_last,Step.node_last] at h'
    apply Subtype.ext; exact Prod.ext (by simpa only [Step.old,Sum.inl.injEq] using h)
      (by simpa only [Step.old,Sum.inr.injEq,Sum.inl.injEq] using h')
  | succ k =>
    induction i using Fin.lastCases with
    | last =>
      change Step.node e (Fin.last k).castSucc.succ = Step.node f (Fin.last k).castSucc.succ at h
      simp only [Step.node_mid,Step.middle,Sum.inr.injEq,Prod.mk.injEq,and_true] at h
      exact h
    | cast i =>
      simp only [Step.node_mid,Step.middle,Sum.inr.injEq,Prod.mk.injEq,and_true] at h'
      exact h'

private def segment (k : ℕ) (z : Step.Edge R × Fin (k+1)) : Sym2 (Step.Vertex R k) :=
  s(Step.node z.1 z.2.castSucc, Step.node z.1 z.2.succ)

private lemma segment_inj (k : ℕ) : Function.Injective (segment (R:=R) k) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h,h'⟩ | ⟨h,h'⟩
  · have hi := congrArg ht h; simp only [ht_node,Fin.val_castSucc] at hi
    have : i = j := Fin.ext hi
    subst j
    exact Prod.ext (stepRecover _ _ _ h h') rfl
  · have h₁ := congrArg ht h; have h₂ := congrArg ht h'
    simp only [ht_node,Fin.val_castSucc,Fin.val_succ] at h₁ h₂; omega

private def spoke (w : X ⊕ Y) : Sym2 (Step.Vertex R k) := s(Step.old w,Step.apex w.isLeft)

private lemma spoke_inj : Function.Injective (spoke (R:=R) (k:=k)) := by
  intro w w' h
  rcases Sym2.eq_iff.mp h with ⟨h,_⟩|⟨h,_⟩
  · exact Sum.inl.inj h
  · contradiction

private lemma segment_ne_spoke (ei : Step.Edge R × Fin (k+1)) (w:X⊕Y) :
    segment k ei ≠ spoke w := by
  rintro eq; rcases Sym2.eq_iff.mp eq with ⟨_,h⟩|⟨h,_⟩ <;> exact node_ne_apex _ _ _ h

private lemma choose_ends (b : Blocks (incidenceGraph R) L A B C) (i : L) (j : C) :
    ∃ (e : Step.Edge R) (p q : A⊕B), b.label (site i p)=.inl e.val.1 ∧
      b.label (site i q)=.inr e.val.2 ∧ s(p,q)=s(b.u i j,b.v i j) := by
  have h := b.adj i j
  cases h₁ : b.label (site i (b.u i j)) with
  | inl x =>
    cases h₂ : b.label (site i (b.v i j)) with
    | inl y => simp [h₁,h₂] at h
    | inr y => exact ⟨⟨(x,y),by simpa only [h₁,h₂,incidenceGraph.inl_inr] using h⟩,_,_,h₁,h₂,rfl⟩
  | inr y =>
    cases h₂ : b.label (site i (b.v i j)) with
    | inl x => exact ⟨⟨(x,y),by simpa only [h₁,h₂,incidenceGraph.inr_inl] using h⟩,_,_,h₂,h₁,Sym2.eq_swap⟩
    | inr x => simp [h₁,h₂] at h

/-- The lower certificate after subdivision with `k` internal vertices per edge,
and adjoining an apex neighboring each old class. -/
noncomputable def step (b : Blocks (incidenceGraph R) L A B C) (k : ℕ) :
    Blocks (Step.graph R k) L (A⊕Bool) (B⊕(C×Fin k)) ((C×Fin (k+1))⊕B) := by
  classical
  choose e p q hp hq he using choose_ends b
  have hei : Function.Injective (fun z : L×C => e z.1 z.2) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    apply b.edge_inj
    have hleft := congrArg (fun z : Step.Edge R => (Sum.inl z.val.1 : X⊕Y)) h
    have hright := congrArg (fun z : Step.Edge R => (Sum.inr z.val.2 : X⊕Y)) h
    change s(b.label (site i (b.u i j)),b.label (site i (b.v i j))) =
      s(b.label (site i' (b.u i' j')),b.label (site i' (b.v i' j')))
    calc _ = s(b.label (site i (p i j)),b.label (site i (q i j))) :=
                congrArg (Sym2.map (b.label ∘ site i)) (he i j).symm
         _ = s(b.label (site i' (p i' j')),b.label (site i' (q i' j'))) := by rw [hp,hp,hq,hq,hleft,hright]
         _ = _ := congrArg (Sym2.map (b.label ∘ site i')) (he i' j')
  let f : (A⊕Bool) ⊕ (L × (B⊕C×Fin k)) → Step.Vertex R k
    | .inl (.inl a) => Step.old (b.label (.inl a))
    | .inl (.inr z) => Step.apex z
    | .inr (i,.inl v) => Step.old (b.label (.inr (i,v)))
    | .inr (i,.inr (j,t)) => Step.middle (e i j) t
  have hf : Function.Injective f := by
    rintro ((a|z)|⟨i,(v|⟨j,t⟩)⟩) ((a'|z')|⟨i',(v'|⟨j',t'⟩)⟩) h <;>
      simp only [f,Step.old,Step.apex,Step.middle, Sum.inl.injEq,Sum.inr.injEq,
        Sum.inl_ne_inr,Sum.inr_ne_inl, Prod.mk.injEq,b.label.injective.eq_iff] at h ⊢ <;> first | exact h | contradiction | skip
    exact ⟨(Prod.ext_iff.mp (hei (a₁:=(i,j)) (a₂:=(i',j')) h.1)).1,
      (Prod.ext_iff.mp (hei (a₁:=(i,j)) (a₂:=(i',j')) h.1)).2,h.2⟩
  let inc (w : A⊕B) : (A⊕Bool)⊕(B⊕C×Fin k) := Sum.map Sum.inl Sum.inl w
  have hinc (i : L) (w : A⊕B) : f (site i (inc w)) = Step.old (b.label (site i w)) := by cases w <;> rfl
  let vtx (i:L) (j:C) (t:Fin (k+2)) : (A⊕Bool) ⊕ (B⊕C×Fin k) :=
    if h0 : t.val=0 then inc (p i j) else if h:t.val≤k then .inr (.inr (j,⟨t.val-1,by omega⟩)) else inc (q i j)
  have hloc (i j) (t : Fin (k+2)) : f (site i (vtx i j t)) = Step.node (e i j) t := by
    induction t using Fin.cases with
    | zero => simp [vtx,hinc,hp]
    | succ t =>
      induction t using Fin.lastCases with
      | last => rw [show (Fin.last k).succ = Fin.last (k+1) from rfl,Step.node_last]; simp [vtx,hinc,hq]
      | cast t => rw [Step.node_mid]; simp [vtx,Nat.succ_le_of_lt t.isLt,site,f,Step.middle]
  let u (i:L) : (C × Fin (k+1))⊕B → (A⊕Bool)⊕(B⊕C×Fin k)
    | .inl (j,t) => vtx i j t.castSucc
    | .inr v => .inr (.inl v)
  let v (i:L) : (C × Fin (k+1))⊕B → (A⊕Bool)⊕(B⊕C×Fin k)
    | .inl (j,t) => vtx i j t.succ
    | .inr v => .inl (.inr (b.label (.inr (i,v))).isLeft)
  refine ⟨⟨f,hf⟩,u,v,?_,?_⟩
  · rintro i (⟨j,t⟩|w)
    · simpa only [u,v,Function.Embedding.coeFn_mk,hloc] using Step.adj_node (e i j) t
    · exact Step.adj_old_apex _
  · rintro ⟨i,(⟨j,t⟩|w)⟩ ⟨i',(⟨j',t'⟩|w')⟩ h
    · change s(f (site i (vtx i j t.castSucc)), f (site i (vtx i j t.succ))) =
        s(f (site i' (vtx i' j' t'.castSucc)),f (site i' (vtx i' j' t'.succ))) at h
      simp only [hloc] at h
      have heq := segment_inj k (a₁:=(e i j,t)) (a₂:=(e i' j',t')) h
      have heq' := hei (a₁:=(i,j)) (a₂:=(i',j')) (Prod.ext_iff.mp heq).1
      simp only [Prod.mk.injEq] at heq'
      simp only [Prod.mk.injEq,Sum.inl.injEq]
      exact ⟨heq'.1,heq'.2,(Prod.ext_iff.mp heq).2⟩
    · exfalso
      apply segment_ne_spoke (e i j,t) (b.label (.inr (i',w')))
      change s(f (site i (vtx i j t.castSucc)), f (site i (vtx i j t.succ))) = spoke (b.label (.inr (i',w'))) at h
      simpa only [segment,hloc] using h
    · exfalso
      apply segment_ne_spoke (e i' j',t') (b.label (.inr (i,w)))
      change spoke (b.label (.inr (i,w))) = s(f (site i' (vtx i' j' t'.castSucc)),f (site i' (vtx i' j' t'.succ))) at h
      simpa only [segment,hloc] using h.symm
    · have eq := b.label.injective (spoke_inj (k:=k) (a₁:=b.label (.inr (i,w))) (a₂:=b.label (.inr (i',w'))) h)
      simp only [Sum.inr.injEq,Prod.mk.injEq] at eq; simp [eq]

end Erdos571.Blocks
