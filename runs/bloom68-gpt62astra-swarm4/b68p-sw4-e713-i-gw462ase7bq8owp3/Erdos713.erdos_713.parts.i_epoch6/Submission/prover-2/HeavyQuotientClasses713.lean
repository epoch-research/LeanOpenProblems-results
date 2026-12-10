import Submission.HeavySkeleton713

/-! Assignment of the fixed role, witness, helper and private classes in §5.
Only 412 class names are used, independently of the number of pages. -/
namespace HeavyTag713.QuotientLift
open SimpleGraph Route713 NonFano Finset Core
open scoped Classical

/-- `inl m` is the root side, `inr m` the helper side. -/
abbrev SideId := Mark ⊕ Mark
/-- An endpoint class or the private class on the indicated side. -/
abbrev Site := SideId ⊕ SideId
/-- The bounded set of actual endpoints and ports, assigned before the pages. -/
abbrev Seed := SideId ⊕ Port

def seedHome : Seed → Site := Sum.elim Sum.inl (fun p => .inl (.inl (.center p.role)))

@[simp] theorem card_sideId : Fintype.card SideId = 206 := by simp [SideId]
@[simp] theorem card_site : Fintype.card Site = 412 := by simp [Site]
@[simp] theorem card_seed : Fintype.card Seed = 250 := by simp [Seed]

/-- All the block edges subsequently used for the physical labels. -/
structure Layout {C : Type*} (Q : SimpleGraph C) where
  slot : Site ↪ C
  flag : ∀ f : Flag, Q.Adj (slot (seedHome (.inr (.pt f)))) (slot (seedHome (.inr (.ln f))))
  witness : ∀ p b, Q.Adj (slot (seedHome (.inr p))) (slot (.inl (.inl (.witness p b))))
  spine : ∀ m : Mark, Q.Adj (slot (.inl (.inl m))) (slot (.inl (.inr m)))
  pool : ∀ t : SideId, Q.Adj (slot (.inl t)) (slot (.inr t))

private theorem extendNames {A D C : Type*} [Fintype A] [Fintype D] [Fintype C] [Nonempty C]
    (Q : SimpleGraph C) (f : A ↪ C) (parent : D → A)
    (hdeg : ∀ d, Fintype.card A + Fintype.card D < Q.degree (f (parent d))) :
    ∃ g : A ⊕ D ↪ C, (∀ a, g (.inl a) = f a) ∧ ∀ d, Q.Adj (f (parent d)) (g (.inr d)) := by
  classical
  let S := univ.image f
  obtain ⟨h,hi,hs,hn⟩ := chooseFresh S (fun d => Q.neighborFinset (f (parent d))) (by
    intro d
    have he : S.card = Fintype.card A := (card_image_of_injective _ f.injective).trans card_univ
    simpa only [he,card_neighborFinset_eq_degree] using hdeg d)
  refine ⟨⟨Sum.elim f h,f.injective.sumElim hi (fun a d e => hs d ?_)⟩,fun _ => rfl,?_⟩
  · exact e ▸ mem_image_of_mem f (mem_univ a)
  · exact fun d => (Q.mem_neighborFinset ..).mp (hn d)

private def markSplit : Mark ↪ Vertex ⊕ Port × Bool where
  toFun | .center a => .inl a | .witness p b => .inr (p,b)
  inj' := by intro a b; cases a <;> cases b <;> simp

theorem layout_of_copy {C : Type*} [Fintype C] (Q : SimpleGraph C)
    (hdegree : ∀ i, 0 < Q.degree i → 413 ≤ Q.degree i) (hB : NonFano.B ⊑ Q) :
    Nonempty (Layout Q) := by
  classical
  obtain ⟨f⟩ := hB
  let unitRole : Vertex := .inl .p1
  let : Nonempty C := ⟨f unitRole⟩
  let base : Vertex ↪ C := ⟨f,f.injective⟩
  have active (a : Vertex) : 413 ≤ Q.degree (base a) := by
    obtain ⟨z,hz⟩ := (by decide : ∀ a : Vertex, ∃ z, NonFano.B.Adj a z) a
    exact hdegree _ (f.toHom.map_rel' hz).degree_pos_left
  obtain ⟨g,g₀,g₁⟩ := extendNames Q base (fun d : Port × Bool => d.1.role) (by
    intro d; have hd := active d.1.role
    simp only [card_vertex,Fintype.card_prod,card_port,Fintype.card_bool]; omega)
  let root : Mark ↪ C := markSplit.trans g
  have rc (a : Vertex) : root (.center a) = base a := g₀ a
  have ra (p : Port) (b : Bool) : Q.Adj (root (.center p.role)) (root (.witness p b)) := by
    rw [rc]; exact g₁ (p,b)
  have rh (m : Mark) : 413 ≤ Q.degree (root m) := by
    cases m with
    | center a => rw [rc]; exact active a
    | witness p b => exact hdegree _ (ra p b).degree_pos_right
  obtain ⟨ends,e₀,e₁⟩ := extendNames Q root (id : Mark → Mark) (by
    intro m; have hd := rh m; simp only [card_mark]; exact lt_of_lt_of_le (by decide) hd)
  have ea (m : Mark) : Q.Adj (ends (.inl m)) (ends (.inr m)) := by rw [e₀]; exact e₁ m
  have eh (t : SideId) : 413 ≤ Q.degree (ends t) := by
    cases t with
    | inl m => rw [e₀]; exact rh m
    | inr m => exact hdegree _ (ea m).degree_pos_right
  obtain ⟨slots,s₀,s₁⟩ := extendNames Q ends (id : SideId → SideId) (by
    intro t; have hd := eh t; simp only [card_sideId]; exact lt_of_lt_of_le (by decide) hd)
  refine ⟨⟨slots,?_,?_,?_,?_⟩⟩
  · intro q
    simp only [seedHome,Sum.elim_inr,s₀,e₀,rc]
    exact f.toHom.map_rel' ((NonFano.adj_inl_inr ..).mpr q.property)
  · intro p b; simp only [seedHome,Sum.elim_inr,s₀,e₀]; exact ra p b
  · intro m; simp only [s₀]; exact ea m
  · intro t; rw [s₀]; exact s₁ t

end HeavyTag713.QuotientLift
