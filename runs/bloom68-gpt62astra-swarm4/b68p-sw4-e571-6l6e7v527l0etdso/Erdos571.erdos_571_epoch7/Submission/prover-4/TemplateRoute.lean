import Submission.TemplateSubdivision
import Submission.TemplateBip

/-! # Lifting an ordinary copy of a rooted power through a routing certificate -/

namespace E571.Template
open SimpleGraph Function

variable (F : Template)

/-- Classify the actual vertices in the new power as apices, old powered vertices, or private
positions indexed by a tagged old edge. -/
private def splitPower (s t : ℕ) :
    (F.SRoot ⊕ Fin t × F.SFree s) ↪ (Bool ⊕ F.PVertex t) ⊕ (Fin t × F.Edge) × Fin s where
  toFun
    | .inl (.inl r) => .inl (.inr (.inl r))
    | .inl (.inr c) => .inl (.inl c)
    | .inr (i,.inl a) => .inl (.inr (.inr (i,a)))
    | .inr (i,.inr (e,d)) => .inr ((i,e),d)
  inj' := by
    rintro ((r|c)|⟨i,a|⟨e,d⟩⟩) ((r'|c')|⟨i',a'|⟨e',d'⟩⟩) h <;> simp_all [and_assoc]

private theorem sideEdge {S T : Type*} {B : S → T → Prop} {v w : S ⊕ T}
    (h : (bipGraph B).Adj v w) (hv : v.isRight = false) (hw : w.isRight = true) :
    ∃ e : BEdge B, v = .inl e.1.1 ∧ w = .inr e.1.2 := by
  cases v <;> cases w <;> simp_all [bipGraph,BEdge,Subtype.exists]

private theorem lift_oriented {t s : ℕ} {S T V : Type*} {B : S → T → Prop} {G : SimpleGraph V}
    (r : Routed G (s+1) B) (h : (F.power t).Copy (bipGraph B))
    (ha : ∀ (i : Fin t) (v : F.Vertex), (h (pasteEmb i v)).isRight = F.color v) :
    (F.stepSuc s).power t ⊑ G := by
  classical
  have index (z : Fin t × F.Edge) : ∃ e : BEdge B,
      h (pasteEmb z.1 (F.l z.2)) = .inl e.1.1 ∧ h (pasteEmb z.1 (F.r z.2)) = .inr e.1.2 :=
    sideEdge (h.toHom.map_rel (paste_adj F.graph t z.1 z.2.2.1))
      ((ha _ _).trans (F.color_l _)) ((ha _ _).trans (F.color_r _))
  choose key hL hR using index
  have hinj : Injective key := by
    intro z w eq
    apply F.pasteEnds_injective
    exact Prod.ext (h.injective ((hL z).trans (eq ▸ (hL w).symm)))
      (h.injective ((hR z).trans (eq ▸ (hR w).symm)))
  let pick := ((Function.Embedding.refl Bool).sumMap h.toEmbedding).sumMap
    ((⟨key,hinj⟩ : Fin t × F.Edge ↪ BEdge B).prodMap (Function.Embedding.refl (Fin s)))
  let g : (F.stepSuc s).PVertex t ↪ V := ((F.splitPower s t).trans pick).trans r.layout
  have oldEq (i : Fin t) (v : F.Vertex) :
      g (pasteEmb i (F.old s v)) = r.nodes (.inr (h (pasteEmb i v))) := by cases v <;> rfl
  have apexEq (i : Fin t) (c : Bool) : g (pasteEmb i (F.apex s c)) = r.nodes (.inl c) := rfl
  have pointEq (i : Fin t) (e : F.Edge) (j : Fin (s+2)) :
      g (pasteEmb i (F.point s e j)) = r.path (key (i,e)) j := by
    rcases point_cases j with rfl|rfl|⟨d,rfl⟩
    · rw [F.point_zero,oldEq,r.start, hL (i,e)]
    · rw [F.point_last,oldEq,r.finish, hR (i,e)]
    · rw [F.point_inside]; rfl
  have edges (i : Fin t) (z : F.SI s) :
      G.Adj (g (pasteEmb i (F.ends s z).1)) (g (pasteEmb i (F.ends s z).2)) := by
    rcases z with ⟨e,j⟩|a
    · simpa only [ends,pointEq] using! (r.good (key (i,e))).2 j
    · change G.Adj (g (pasteEmb i (F.apex s (F.color (.inr a))))) (g (pasteEmb i (F.old s (.inr a))))
      rw [apexEq,oldEq,← ha i (.inr a)]
      cases h (pasteEmb i (.inr a)) with
      | inl l => exact r.leftAdj l
      | inr u => exact r.rightAdj u
  refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
  intro v w hp
  obtain ⟨i,x,y,hxy,rfl,rfl⟩ := (F.stepSuc s).power_adj_iff.mp hp
  rcases hxy with ⟨z,hz|hz⟩
  · simpa only [hz] using! edges i z
  · simpa only [hz] using! (edges i z).symm

/-- An un-oriented copy in the ordinary auxiliary graph suffices. This version works even for
zero copies: all vertices of that power are isolated shared roots. -/
theorem routed_step_all {k t : ℕ} {S T V : Type*} {B : S → T → Prop} {G : SimpleGraph V}
    (hk : 0 < k) (r : Routed G k B) (h : F.power t ⊑ bipGraph B) : (F.step k hk).power t ⊑ G := by
  obtain ⟨h⟩ := h
  cases k with
  | zero => omega
  | succ s =>
    change (F.stepSuc s).power t ⊑ G
    rcases Nat.eq_zero_or_pos t with rfl|ht
    · exact F.lift_oriented r h (fun i => i.elim0)
    rcases bipGraph_orient (F.power_connected ht) (F.pcolor t) F.pcolor_proper h with ha|ha
    · exact F.lift_oriented r h (fun i v => (ha _).trans (F.pcolor_paste i v))
    · exact F.lift_oriented r.flip ((bipSwapCopy B).comp h) (fun i v => (ha _).trans (F.pcolor_paste i v))

/-- Positive-power interface for both the light and heavy transfer. -/
theorem routed_step {k t : ℕ} {S T V : Type*} {B : S → T → Prop} {G : SimpleGraph V}
    (hk : 0 < k) (_ht : 0 < t) (r : Routed G k B) (h : F.power t ⊑ bipGraph B) :
    (F.step k hk).power t ⊑ G := F.routed_step_all hk r h

/-- A complete `m` by `m` routing is universal once `m` dominates the old *power's* vertex count. -/
theorem routed_complete {k t m : ℕ} {V : Type*} {G : SimpleGraph V} (hk : 0 < k)
    (hm : Fintype.card (F.PVertex t) ≤ m) (r : Routed G k (fun (_ _ : Fin m) => True)) :
    (F.step k hk).power t ⊑ G := F.routed_step_all hk r (F.power_complete hm)

end E571.Template
