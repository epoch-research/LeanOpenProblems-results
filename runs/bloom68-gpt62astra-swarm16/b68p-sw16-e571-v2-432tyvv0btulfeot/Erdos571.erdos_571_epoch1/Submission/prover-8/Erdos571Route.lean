import FormalConjecturesUtil

/-! # Routings of a subdivision with two distinguished anchors

`Layout` records all vertex disjointness at once. Edge labels are arbitrary: the
constructor can be used for a rectangular link or the complete bipartite graph.
The parameter `t` counts interior vertices, so a route has `t+1` edges.
-/

namespace Erdos571.Route

open SimpleGraph Function

variable {V W E I X : Type*}

abbrev Slot (V E : Type*) (t : ℕ) := Bool ⊕ (V ⊕ (E × Fin t))

def pt (src dst : E → V) (t : ℕ) (e : E) : Fin (t+2) → Slot V E t :=
  Fin.cases (.inr (.inl (src e))) (Fin.lastCases (.inr (.inl (dst e)))
    (fun i ↦ .inr (.inr (e, i))))

@[simp] lemma pt_zero (src dst : E → V) (t : ℕ) (e : E) :
    pt src dst t e 0 = .inr (.inl (src e)) := by simp [pt]

@[simp] lemma pt_last (src dst : E → V) (t : ℕ) (e : E) :
    pt src dst t e (Fin.last (t+1)) = .inr (.inl (dst e)) := by
  change pt src dst t e (Fin.last t).succ = _; simp only [pt, Fin.cases_succ, Fin.lastCases_last]

@[simp] lemma pt_int (src dst : E → V) (t : ℕ) (e : E) (i : Fin t) :
    pt src dst t e i.castSucc.succ = .inr (.inr (e,i)) := by simp [pt]

structure Layout (G : SimpleGraph X) (c : V → Bool) (src dst : E → V) (t : ℕ) where
  lab : Slot V E t ↪ X
  spoke : ∀ v, G.Adj (lab (.inl (c v))) (lab (.inr (.inl v)))
  step : ∀ e (i : Fin (t+1)), G.Adj (lab (pt src dst t e i.castSucc))
                                      (lab (pt src dst t e i.succ))

/-- Restrict branches, edges, and (possibly globally flipped) anchor labels. -/
def Layout.pullback {G : SimpleGraph X} {d : W → Bool} {s' t' : I → W} {n : ℕ}
    (B : Layout G d s' t' n) (q : Bool ↪ Bool) (f : V ↪ W) (g : E ↪ I)
    {c : V → Bool} {s t : E → V} (hd : ∀ v, d (f v) = q (c v))
    (hs : ∀ e, s' (g e) = f (s e)) (ht : ∀ e, t' (g e) = f (t e)) :
    Layout G c s t n := by
  let h : Slot V E n ↪ Slot W I n := q.sumMap (f.sumMap (g.prodMap (.refl (Fin n))))
  have hh (e : E) (i : Fin (n+2)) : h (pt s t n e i) = pt s' t' n (g e) i := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [h, hs]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · simp [h, ht]
      · simp [h]
  exact {
    lab := h.trans B.lab
    spoke := fun v ↦ by simpa [h, hd] using B.spoke (f v)
    step := fun e i ↦ by simpa only [Embedding.trans_apply, hh] using B.step (g e) i }

/-- Package an ordinary family of paths into a single global injective layout. -/
def Layout.ofPaths {G : SimpleGraph X} {c : V → Bool} {s t : E → V} {n : ℕ}
    (ap : Bool ↪ X) (f : V ↪ X) (p : E → Fin (n+2) ↪ X)
    (hapf : ∀ b v, ap b ≠ f v)
    (hapi : ∀ b e (i : Fin n), ap b ≠ p e i.castSucc.succ)
    (hfi : ∀ v e (i : Fin n), f v ≠ p e i.castSucc.succ)
    (hii : ∀ e e' (i j : Fin n), p e i.castSucc.succ = p e' j.castSucc.succ → e = e')
    (h0 : ∀ e, p e 0 = f (s e)) (hN : ∀ e, p e (Fin.last (n+1)) = f (t e))
    (hsp : ∀ v, G.Adj (ap (c v)) (f v))
    (hstep : ∀ e (i : Fin (n+1)), G.Adj (p e i.castSucc) (p e i.succ)) :
    Layout G c s t n := by
  let lab : Slot V E n → X := Sum.elim ap (Sum.elim f (fun z ↦ p z.1 z.2.castSucc.succ))
  have hi : Injective lab := by
    rintro (b | v | ⟨e,i⟩) (b' | v' | ⟨e',i'⟩) he
    · exact congrArg Sum.inl (ap.injective he)
    · exact (hapf b v' he).elim
    · exact (hapi b e' i' he).elim
    · exact (hapf b' v he.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (f.injective he)
    · exact (hfi v e' i' he).elim
    · exact (hapi b' e i he.symm).elim
    · exact (hfi v' e i he.symm).elim
    · have ee : e = e' := hii _ _ _ _ he
      subst e'
      have hval : i.1 = i'.1 := by
        have h0 := congrArg Fin.val ((p e).injective he)
        simpa using h0
      rw [Fin.ext hval]
  have hh (e : E) (i : Fin (n+2)) : lab (pt s t n e i) = p e i := by
    refine Fin.cases (by simpa [lab] using (h0 e).symm) (fun j ↦ ?_) i
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simpa [lab] using (hN e).symm
    · simp [lab]
  exact { lab := ⟨lab, hi⟩, spoke := hsp,
          step := fun e i ↦ by change G.Adj (lab _) (lab _); rw [hh, hh]; exact hstep e i }

/-- Read every route backwards, preserving branch vertices and anchor incidences. -/
def Layout.reverse {G : SimpleGraph X} {c : V → Bool} {s t : E → V} {n : ℕ}
    (B : Layout G c s t n) : Layout G c t s n := by
  let h : Slot V E n ↪ Slot V E n := (Function.Embedding.refl Bool).sumMap ((Function.Embedding.refl V).sumMap
    ((Function.Embedding.refl E).prodMap Fin.revPerm.toEmbedding))
  have hh (e : E) (i : Fin (n+2)) : h (pt t s n e i) = pt s t n e i.rev := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [h]
    · refine Fin.lastCases ?_ (fun l ↦ ?_) j
      · simp [h]
      · have he : l.castSucc.succ.rev = l.rev.castSucc.succ := by
          rw [Fin.rev_succ, Fin.rev_castSucc]; rfl
        rw [he]; simp [h]
  exact {
    lab := h.trans B.lab
    spoke := B.spoke
    step := fun e i ↦ by
      change G.Adj (B.lab (h _)) (B.lab (h _))
      rw [hh, hh, Fin.rev_castSucc, Fin.rev_succ]
      exact (B.step e i.rev).symm }

end Erdos571.Route
