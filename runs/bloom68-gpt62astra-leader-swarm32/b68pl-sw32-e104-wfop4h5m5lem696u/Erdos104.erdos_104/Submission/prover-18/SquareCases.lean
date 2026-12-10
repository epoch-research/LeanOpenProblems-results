import Submission.FlipCircles

/-! A true static mark in two individual degree-at-most-two site fields.
The single and double root alternatives carry witnesses in the prescribed
intermediate fields themselves. The latter also records specific transported
unary witnesses, even when their fields and their data types differ by role. -/
namespace Erdos104.SquareCases
noncomputable section
open IntermediateField Module
open CartesianCircleFields (Pt onPt)
open FlipCircles (Mark Outcome ofI ofF act split other)
open QuadraticFlips (flip)
open scoped IntermediateField

variable {k L:Type*} [Field k] [CharZero k] [Field L] [Algebra k L]

/-- This is finite dimension as well as a numeric `finrank` bound: an
infinite-dimensional subfield would also have numeric `finrank` zero. -/
abbrev RankAtMostTwo (A:IntermediateField k L) : Prop :=
  FiniteDimensional k A ∧ finrank k A≤2

omit [CharZero k] in
private theorem quadratic {A:IntermediateField k L} (h:RankAtMostTwo A) (hne:A≠⊥) :
    Algebra.IsQuadraticExtension k A := by
  let := h.1
  have H : 0 < finrank k A := Module.finrank_pos
  have J : finrank k A ≠ 1 := fun he=> hne (finrank_eq_one_iff.mp he)
  exact ⟨by have := h.2;omega⟩

def RootIn (A:IntermediateField k L) (x:L) : Prop := ∃u:A,(u:L)^2=x

theorem mark_of_flags {a b c q:Pt L}
    (h₁:a.1≠b.1) (h₂:a.1≠c.1) (h₃:b.1≠c.1)
    (h₄:(q.1-a.1)*(q.2-a.2)=1) (h₅:(q.1-b.1)*(q.2-b.2)=1)
    (h₆:(q.1-c.1)*(q.2-c.2)=1) : Mark (split L) a b c q :=
  ⟨fun e=>h₁ (congrArg Prod.fst e),fun e=>h₂ (congrArg Prod.fst e),fun e=>h₃ (congrArg Prod.fst e),
    SplitCircleFields.hit_symm h₄,SplitCircleFields.hit_symm h₅,SplitCircleFields.hit_symm h₆⟩

/-- `PB, PC` can encode membership in *different unary fields*, the
actual conjugations there, star reality, and noncollision. Each unary
transport need only handle a nontrivial automorphism of the joint site
field, as supplied by the degree-two normality argument. No initial
quadratic instances, predetermined flips, or a comparability hypothesis. -/
theorem alternatives (A B:IntermediateField k L)
    (hA:RankAtMostTwo A) (hB:RankAtMostTwo B)
    {a:Pt k} {b:Pt A} {c:Pt B} {q:Pt L} (m:Mark (split L) (ofF a) (ofI A b) (ofI B c) q)
    {U V:Type*} (l:U→Pt L) (r:V→Pt L) (PB:U→Prop) (PC:V→Prop)
    (tb:∀ g:Gal(A/k),g≠1→∃x,PB x ∧ l x=ofI A (act g b))
    (tc:∀ g:Gal(B/k),g≠1→∃y,PC y ∧ r y=ofI B (act g c))
    (mb:∀x, PB x→¬ SplitCircleFields.hit (l x) q)
    (mc:∀y, PC y→¬ SplitCircleFields.hit (r y) q) :
    RootIn A (SplitCircleFields.disc (ofF a) (ofI A b)) ∨
    RootIn B (SplitCircleFields.disc (ofF a) (ofI B c)) ∨
    ∃x y,PB x ∧ PC y ∧ Outcome (split L) (algebraMap k L) q (ofF a) (ofI A b) (ofI B c) (l x) (r y) := by
  by_cases h:B≤A
  · exact Or.inl (FlipCircles.comparable_split h
      ⟨m.ac,m.ab,m.bc.symm,m.ha,m.hc,m.hb⟩)
  by_cases h':A≤B
  · exact Or.inr (Or.inl (FlipCircles.comparable_split h' m))
  let := quadratic hA (fun e=> h' (e ▸ bot_le))
  let := quadratic hB (fun e=> h (e ▸ bot_le))
  obtain ⟨x,px,ex⟩ := tb (flip k A) (QuadraticFlips.flip_ne_one k A)
  obtain ⟨y,py,ey⟩ := tc (flip k B) (QuadraticFlips.flip_ne_one k B)
  change l x=other A b at ex; change r y=other B c at ey
  refine Or.inr (Or.inr ⟨x,y,px,py,?_⟩)
  have miss := mb x px; have miss' := mc y py
  rw [ex] at miss ⊢;rw [ey] at miss' ⊢
  exact FlipCircles.joint_split A B (fun e=> h' (le_of_eq e)) m miss miss'

/-- These definitions are reducible to the `adjoin F {p.1,p.2}` and tagged
points appearing in both the seven-witness degree and unary carrier APIs. -/
abbrev fieldOf (k:Type*) [Field k] [Algebra k L] (p:Pt L) : IntermediateField k L := adjoin k {p.1,p.2}

def tagged (k:Type*) [Field k] [Algebra k L] (p:Pt L) : Pt (fieldOf k p) :=
  (⟨p.1,subset_adjoin k _ (Set.mem_insert ..)⟩,⟨p.2,subset_adjoin k _ (by simp)⟩)

omit [CharZero k] in
@[simp] theorem ofI_tagged (b:Pt L) : ofI (fieldOf k b) (tagged k b) = b := rfl

/-- Like `alternatives`, but with the *actual* two untagged joint sites and
the actual coordinate adjoins; the points do not need to be rewritten. -/
theorem points (a:Pt k) (b c q:Pt L)
    (hb:RankAtMostTwo (fieldOf k b)) (hc:RankAtMostTwo (fieldOf k c))
    (m:Mark (split L) (ofF a) b c q)
    {U V:Type*} (l:U→Pt L) (r:V→Pt L) (PB:U→Prop) (PC:V→Prop)
    (tb:∀ g:Gal((fieldOf k b)/k),g≠1→∃x,PB x ∧ l x=ofI (fieldOf k b) (act g (tagged k b)))
    (tc:∀ g:Gal((fieldOf k c)/k),g≠1→∃y,PC y ∧ r y=ofI (fieldOf k c) (act g (tagged k c)))
    (mb:∀x, PB x→¬ SplitCircleFields.hit (l x) q)
    (mc:∀y, PC y→¬ SplitCircleFields.hit (r y) q) :
    RootIn (fieldOf k b) (SplitCircleFields.disc (ofF a) b) ∨
    RootIn (fieldOf k c) (SplitCircleFields.disc (ofF a) c) ∨
    ∃x y,PB x ∧ PC y ∧ Outcome (split L) (algebraMap k L) q (ofF a) b c (l x) (r y) :=
  alternatives (fieldOf k b) (fieldOf k c) hb hc (b:=tagged k b) (c:=tagged k c) m l r PB PC tb tc mb mc

end
end Erdos104.SquareCases
