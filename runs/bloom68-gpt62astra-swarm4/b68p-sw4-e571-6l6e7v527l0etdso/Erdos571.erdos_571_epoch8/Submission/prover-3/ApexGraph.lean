import FormalConjecturesUtil

/-! A bipartite skeleton and the graph obtained by subdividing its edges and
attaching one apex to each class of original vertices. -/

open SimpleGraph Function

namespace Erdos571.Apex

structure Skel (V : Type) where
  G : SimpleGraph V
  side : V → Bool
  proper : ∀ {x y}, G.Adj x y → side x ≠ side y

variable {V W : Type} (S : Skel V)

abbrev Skel.Edge := {p : V × V // S.G.Adj p.1 p.2 ∧ S.side p.1 = false}

lemma Skel.right_side (e : S.Edge) : S.side e.1.2 = true := by
  have h := S.proper e.2.1
  rw [e.2.2] at h
  cases q : S.side e.1.2 <;> simp_all

abbrev Skel.ConeV (m : ℕ) := Bool ⊕ (V ⊕ (S.Edge × Fin m))
variable {S} {m : ℕ}

abbrev ax (b : Bool) : S.ConeV m := Sum.inl b
abbrev tip (x : V) : S.ConeV m := .inr (.inl x)
abbrev mid (e : S.Edge) (i : Fin m) : S.ConeV m := .inr (.inr (e,i))

variable (S)

def Skel.pos (m : ℕ) (e : S.Edge) : Fin (m+2) → S.ConeV m :=
  Fin.cases (tip e.1.1) (Fin.lastCases (tip e.1.2) (mid e))

@[simp] lemma Skel.pos_zero (e : S.Edge) : S.pos m e 0 = tip e.1.1 := rfl
@[simp] lemma Skel.pos_last (e : S.Edge) : S.pos m e (Fin.last _) = tip e.1.2 := by
  rw [← Fin.succ_last, Skel.pos, Fin.cases_succ, Fin.lastCases_last]
@[simp] lemma Skel.pos_mid (e : S.Edge) (i : Fin m) : S.pos m e i.castSucc.succ = mid e i := by
  simp [Skel.pos]

lemma Skel.pos_injective (e : S.Edge) : Injective (S.pos m e) := by
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases (fun _ => rfl) (fun j => ?_) j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Fin.succ_last, Skel.pos_zero, Skel.pos_last, tip, Sum.inr.injEq, Sum.inl.injEq]
      exact fun h => (e.2.1.ne h).elim
    · simp [tip, mid]
  · refine Fin.lastCases ?_ (fun p => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.succ_last, Skel.pos_last, Skel.pos_zero, tip, Sum.inr.injEq, Sum.inl.injEq]
        exact fun h => (e.2.1.ne h.symm).elim
      · refine Fin.lastCases (fun _ => rfl) (fun j => ?_) j
        simp [tip, mid]
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp [tip, mid]
      · refine Fin.lastCases ?_ (fun q => ?_) j
        · simp [tip, mid]
        · simp [tip, mid]

/-- Forward-listed generating edges. The optional predicate controls which
original vertices receive an apex edge. -/
def Skel.forward (m : ℕ) (attach : V → Prop) (u v : S.ConeV m) : Prop :=
  (∃ x, attach x ∧ u = ax (S.side x) ∧ v = tip x) ∨
  ∃ (e : S.Edge) (i : Fin (m+1)), u = S.pos m e i.castSucc ∧ v = S.pos m e i.succ

def Skel.coneOn (m : ℕ) (attach : V → Prop) : SimpleGraph (S.ConeV m) where
  Adj u v := S.forward m attach u v ∨ S.forward m attach v u
  symm.symm _ _ := Or.symm
  loopless.irrefl x := by
    suffices ¬ S.forward m attach x x by exact not_or.mpr ⟨this,this⟩
    rintro (⟨x,_,rfl,h⟩|⟨e,i,rfl,h⟩)
    · contradiction
    · exact (Fin.ne_of_val_ne (by simp) : i.castSucc ≠ i.succ) (S.pos_injective e h)

abbrev Skel.cone (m : ℕ) := S.coneOn m (fun _ => True)

lemma Skel.apex_adj (attach : V → Prop) {x : V} (hx : attach x) :
    (S.coneOn m attach).Adj (ax (S.side x)) (tip x) := Or.inl <| Or.inl ⟨_,hx,rfl,rfl⟩

lemma Skel.step_adj (attach : V → Prop) (e : S.Edge) (i : Fin (m+1)) :
    (S.coneOn m attach).Adj (S.pos m e i.castSucc) (S.pos m e i.succ) :=
  Or.inl <| Or.inr ⟨e,i,rfl,rfl⟩

lemma Skel.coneOn_map {attach : V → Prop} {G' : SimpleGraph W} (f : S.ConeV m → W)
    (ha : ∀ x, attach x → G'.Adj (f (ax (S.side x))) (f (tip x)))
    (he : ∀ e (i : Fin (m+1)), G'.Adj (f (S.pos m e i.castSucc)) (f (S.pos m e i.succ))) :
    ∀ {u v}, (S.coneOn m attach).Adj u v → G'.Adj (f u) (f v) := by
  have h {u v} : S.forward m attach u v → G'.Adj (f u) (f v) := by
    rintro (⟨x,hx,rfl,rfl⟩|⟨e,i,rfl,rfl⟩)
    · exact ha x hx
    · exact he e i
  exact fun {u v} h' => h'.elim h (fun hh => (h hh).symm)

theorem Skel.cone_le_of {G' : SimpleGraph W} (f : S.ConeV m ↪ W)
    (ha : ∀ x, G'.Adj (f (ax (S.side x))) (f (tip x)))
    (he : ∀ e (i : Fin (m+1)), G'.Adj (f (S.pos m e i.castSucc)) (f (S.pos m e i.succ))) :
    S.cone m ⊑ G' := ⟨⟨⟨f, S.coneOn_map _ (fun x _ => ha x) he⟩, f.injective⟩⟩

end Erdos571.Apex
