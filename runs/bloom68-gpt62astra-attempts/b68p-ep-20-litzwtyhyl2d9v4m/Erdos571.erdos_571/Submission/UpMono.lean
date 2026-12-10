import Submission.UpRoute

/-! Monotonicity of two-apex expansion for colored (not necessarily connected) copies. -/
namespace E571.Up
noncomputable section
open Finset Function SimpleGraph
open scoped Classical

theorem pat_adj (P : Pattern) (e : P.E) : P.graph.Adj (P.src e) (P.dst e) := by
  apply (fromRel_adj ..).mpr; refine ⟨?_,Or.inl ⟨e,rfl,rfl⟩⟩
  intro h; have := congrArg P.side h; simp [P.src_side,P.dst_side] at this

theorem pat_edges (P : Pattern) : Fintype.card P.E ≤ P.graph.edgeFinset.card := by
  change (univ : Finset P.E).card ≤ _
  refine card_le_card_of_injOn (fun e => s(P.src e,P.dst e)) (fun e _ => mem_edgeFinset.mpr (pat_adj P e)) ?_
  intro e _ e' _ hh; rcases Sym2.eq_iff.mp hh with ⟨hl,hr⟩|⟨hl,hr⟩
  · exact P.distinct (Prod.ext hl hr)
  · have := congrArg P.side hl; simp [P.src_side,P.dst_side] at this

theorem pat_col (P : Pattern) ⦃x z⦄ (h : P.graph.Adj x z) : P.side x ≠ P.side z := by
  obtain ⟨_,⟨e,rfl,rfl⟩|⟨e,rfl,rfl⟩⟩ := (fromRel_adj ..).mp h <;> simp [P.src_side,P.dst_side]

private theorem qadj (B : Pattern) (k) (e : B.QE k) (h : B.qfrom k e ≠ B.qto k e) :
    (B.qgraph k).Adj (B.qfrom k e) (B.qto k e) :=
  (fromRel_adj ..).mpr ⟨h,Or.inl ⟨e,rfl,rfl⟩⟩

private theorem along (B : Pattern) (k) (e : B.E) (i : ℕ) (hi : i ≤ k) :
    (B.qgraph k).Adj (B.pos k e i) (B.pos k e (i+1)) := by
  apply qadj B k (.inr (e,⟨i,by omega⟩)); change B.pos k e i ≠ B.pos k e (i+1)
  simp only [Pattern.pos,Nat.add_one_ne_zero, ↓reduceDIte,hi,if_true]; split_ifs with h0 h1 h1 <;> simp_all
  · exact (pat_adj B e).ne
  · omega

theorem qmono (P B : Pattern) (k : ℕ) (f : Copy P.graph B.graph) (h : Bool)
    (hf : ∀ v, B.side (f v) = (P.side v ^^ h)) : P.qgraph k ⊑ B.qgraph k := by
  let flip (z : B.V × B.V) := if h then z.swap else z
  have he (e : P.E) : ∃ g : B.E, flip (B.src g,B.dst g) = (f (P.src e),f (P.dst e)) := by
    have hh : B.graph.Adj (f (P.src e)) (f (P.dst e)) := f.toHom.map_rel' (pat_adj P e)
    obtain ⟨_,⟨g,h₁,h₂⟩|⟨g,h₁,h₂⟩⟩ := (fromRel_adj ..).mp hh
    · refine ⟨g,?_⟩; have ha := hf (P.src e); rw [← h₁,B.src_side,P.src_side] at ha
      have hz : h = false := by simpa using ha.symm
      subst h; exact Prod.ext h₁ h₂
    · refine ⟨g,?_⟩; have ha := hf (P.src e); rw [← h₂,B.dst_side,P.src_side] at ha
      have hz : h = true := by simpa using ha.symm
      subst h; exact Prod.ext h₂ h₁
  choose g hg using he
  have hgi : Injective g := by
    intro e e' he; have hh := (hg e).symm.trans ((congrArg (fun g => flip (B.src g,B.dst g)) he).trans (hg e'))
    exact P.distinct (Prod.ext (f.injective (congrArg Prod.fst hh)) (f.injective (congrArg Prod.snd hh)))
  let u : Bool ⊕ P.V → B.QV k := Sum.elim (fun b => .inl (b ^^ h)) (fun v => .inr (.inl (f v)))
  have hu : Injective u := inj_elim (fun a b eq => by simpa using Sum.inl.inj eq)
    (fun a b eq => f.injective (Sum.inl.inj (Sum.inr.inj eq))) (by simp)
  let r (e : P.E) : Word (B.QV k) (k+1) := fun i => B.pos k (g e) (if h then k+1-i.val else i.val)
  have hr (e : P.E) (i : ℕ) (hi : i ≤ k+1) : val (r e) i = B.pos k (g e) (if h then k+1-i else i) := by simp [r,val,min_eq_left hi]
  have hi (z : P.E × Fin k) : inside r z = Sum.inr (.inr (g z.1,if h then z.2.rev else z.2)) := by
    rcases z with ⟨e,j⟩; dsimp only [inside]; rw [hr _ _ (by omega)]; cases h
    · simp [Pattern.pos,show j.val+1 ≤ k by omega]
    · simp [Pattern.pos,show k-j.val ≠ 0 by omega,Fin.ext_iff,Fin.val_rev] <;> omega
  apply lift_routes u hu r
  · intro e i hh; rw [hr _ _ (by omega),hr _ _ (by omega)]; cases h
    · simp only [Bool.false_eq_true,if_false]; exact along B k _ _ (by omega)
    · simp only [if_true]; have H := (along B k (g e) (k+1-(i+1)) (by omega)).symm
      rwa [show k+1-(i+1)+1 = k+1-i by omega] at H
  · intro e; have hh := hg e; dsimp only [ends]; rw [hr _ _ (by omega),hr _ _ (by omega)]
    cases h <;> simpa [flip,Pattern.pos,u] using congrArg (Prod.map (fun v => (.inr (.inl v) : B.QV k)) (fun v => (.inr (.inl v) : B.QV k))) hh
  · intro v; simpa [u,← hf,Pattern.qfrom,Pattern.qto] using qadj B k (.inl (f v)) (by simp [Pattern.qfrom,Pattern.qto])
  · rintro z w eq; rw [hi,hi] at eq; have hh := Sum.inr.inj (Sum.inr.inj eq)
    refine Prod.ext (hgi (congrArg Prod.fst hh)) ?_; have h2 := congrArg Prod.snd hh
    cases h <;> simp_all
  · rintro (b|v) z <;> rw [hi] <;> simp [u]
end
end E571.Up
