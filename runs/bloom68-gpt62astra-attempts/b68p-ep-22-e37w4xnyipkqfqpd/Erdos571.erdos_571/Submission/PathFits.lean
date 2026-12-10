import Submission.PivotRoute
/-! Functoriality of private routing under globally part-respecting copies,
including copies of shapes with isolated vertices. -/
namespace E571.Route
open Function Finset SimpleGraph
noncomputable section
variable {W : Type}

lemma vertexAt_zero (H : Shape) (m : ℕ) (e : H.E) : vertexAt (m := m) e 0 = .inr (.inl (H.src e)) := rfl
lemma vertexAt_last (H : Shape) (m : ℕ) (e : H.E) : vertexAt (m := m) e (Fin.last (m+1)) = .inr (.inl (H.dst e)) := by
  rw [← Fin.succ_last,vertexAt,chain,Fin.cases_succ,Fin.lastCases_last]
lemma vertexAt_inner (H : Shape) (m : ℕ) (e : H.E) (i : Fin m) : vertexAt e i.castSucc.succ = .inr (.inr (e,i)) := by
  rw [vertexAt,chain,Fin.cases_succ,Fin.lastCases_castSucc]

theorem routed_fits {H A : Shape} {m : ℕ} {G : SimpleGraph W}
    (hc : H.Fits A.graph A.side) (hA : Routed A m G) : Routed H m G := by
  obtain ⟨f,s,hf,hside,he⟩ := hc
  obtain ⟨p,hp,had⟩ := hA
  let flip (b : Bool) := if s then !b else b
  let idx {n : ℕ} (i : Fin n) := if s then i.rev else i
  have hidx {n : ℕ} : Injective (idx (n := n)) := by cases s <;> simp [idx,Injective]
  have hflip : Injective flip := by cases s <;> simp [flip,Injective]
  have hv (v : H.V) : A.side (f v) = flip (H.side v) := by rw [hside]; cases s <;> cases H.side v <;> rfl
  have hh (e) : ∃ g : A.E, (A.src g,A.dst g) = (if s then (f (H.dst e),f (H.src e)) else (f (H.src e),f (H.dst e))) := by
    obtain ⟨g,(⟨h₁,h₂⟩|⟨h₁,h₂⟩)⟩ := he e
    · have hs := congrArg A.side h₁; rw [hv,H.src_side,A.src_side] at hs
      exact ⟨g,by cases s <;> first | exact Prod.ext h₁ h₂ | simp [flip] at hs⟩
    · have hs := congrArg A.side h₁; rw [hv,H.dst_side,A.src_side] at hs
      exact ⟨g,by cases s <;> first | exact Prod.ext h₁ h₂ | simp [flip] at hs⟩
  choose g hg using hh
  have hgi : Injective g := by
    intro e e' h; have he := (hg e).symm.trans ((congrArg (fun j => (A.src j,A.dst j)) h).trans (hg e'))
    apply H.pair_inj; cases s <;> simp only [Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at he <;> exact Prod.ext (hf (by tauto)) (hf (by tauto))
  let φ (v : SV H m) : SV A m := v.map flip (Sum.map f (Prod.map g idx))
  have hφ : Injective φ := hflip.sumMap (hf.sumMap (hgi.prodMap hidx))
  refine ⟨⟨p ∘ φ,p.injective.comp hφ⟩,?_,?_⟩
  · intro v; simpa [φ,hv] using hp (f v)
  · intro e i
    have comm (j : Fin (m+2)) : φ (vertexAt e j) = vertexAt (g e) (idx j) := by
      have hh := hg e
      refine Fin.cases ?_ (fun j => ?_) j
      · cases s <;> simp_all [idx,φ,vertexAt_zero,vertexAt_last]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · cases s <;> simp_all [idx,φ,vertexAt_zero,vertexAt_last,Fin.succ_last]
        · cases s <;> simp [idx,φ,vertexAt_inner,Fin.rev_succ,Fin.rev_castSucc,← Fin.succ_castSucc]
    change G.Adj (p (φ (vertexAt e i.castSucc))) (p (φ (vertexAt e i.succ)))
    rw [comm,comm]; cases s
    · exact had (g e) i
    · simpa [idx,Fin.rev_succ,Fin.rev_castSucc] using (had (g e) i.rev).symm

lemma shape_bipartite (A : Shape) : ∀ ⦃u v⦄, A.graph.Adj u v → A.side u ≠ A.side v := by
  rintro _ _ ⟨i,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ <;> simp

lemma shape_edges_ge (A : Shape) : Fintype.card A.E ≤ edges A.graph := by
  classical
  unfold Shape.edges; rw [← card_univ]
  apply card_le_card_of_injOn (fun i : A.E => s(A.src i,A.dst i))
  · intro i _; apply mem_edgeFinset.mpr; exact ⟨i,Or.inl ⟨rfl,rfl⟩⟩
  · intro i _ j _ he; rcases Sym2.eq_iff.mp he with ⟨hs,hd⟩|⟨hs,hd⟩
    · exact A.pair_inj (Prod.ext hs hd)
    · have := congrArg A.side hs; simp at this
end
end E571.Route
