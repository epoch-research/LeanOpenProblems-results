import Submission.Lower.Pattern
namespace Erdos571.Lower.Pattern
variable {r a b t : ℕ} (P : Pattern r a b)

def ends (σ : Fin b → Bool) (j : Fin t) (e : Fin b) (c : Bool) : Fin r ⊕ Fin t × Fin a :=
  node j (if c = σ e then P.src e else P.dst e)

private def forget (v : Fin r ⊕ Fin t × Fin a) : Fin r ⊕ Fin a :=
  Sum.elim Sum.inl (fun ji ↦ Sum.inr ji.2) v

@[simp] private theorem forget_node (j : Fin t) (v : Fin r ⊕ Fin a) : forget (node j v) = v := by
  cases v <;> rfl

theorem edge_distinct (e f : Fin t × Fin b)
    (h : (node e.1 (P.src e.2) = node f.1 (P.src f.2) ∧ node e.1 (P.dst e.2) = node f.1 (P.dst f.2)) ∨
         (node e.1 (P.src e.2) = node f.1 (P.dst f.2) ∧ node e.1 (P.dst e.2) = node f.1 (P.src f.2))) :
    e = f := by
  obtain ⟨j,e⟩ := e
  obtain ⟨k,f⟩ := f
  dsimp only at h
  obtain ⟨hs,ht⟩ | ⟨hs,ht⟩ := h
  · have he : e = f := P.simple e f <| Or.inl ⟨by simpa using congrArg forget hs, by simpa using congrArg forget ht⟩
    subst f
    have hj : j = k := by
      obtain ⟨i, hh | hh⟩ := P.interior e
      · simpa [hh, node] using hs
      · simpa [hh, node] using ht
    cases hj
    rfl
  · have he : e = f := P.simple e f <| Or.inr ⟨by simpa using congrArg forget hs, by simpa using congrArg forget ht⟩
    subst f
    exact (P.loopless e (by simpa using congrArg forget hs)).elim

theorem ends_injective (σ : Fin b → Bool) :
    Function.Injective (fun je : Fin t × Fin b ↦ P.ends σ je.1 je.2) := by
  intro je kf h
  apply P.edge_distinct _ _
  have h0 := congrFun h false
  have h1 := congrFun h true
  cases he : σ je.2 <;> cases hf : σ kf.2 <;> simp [ends, he, hf] at h0 h1 <;> tauto

end Erdos571.Lower.Pattern
