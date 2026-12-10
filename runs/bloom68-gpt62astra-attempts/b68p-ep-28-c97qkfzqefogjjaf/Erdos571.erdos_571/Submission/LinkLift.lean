import Submission.PathDefs

namespace E571.Linking
open SimpleGraph Finset
open scoped Classical
noncomputable section

private def flipIdx {k : ℕ} (b : Bool) (i : Fin k) := if b then i.rev else i

private def portMap {S T : Shape} {k : ℕ} (f : S.V ↪ T.V) (h : S.E ↪ T.E) (b : Bool) :
    S.Port k ↪ T.Port k where
  toFun
    | .inl a => .inl (a ^^ b)
    | .inr (.inl v) => .inr (.inl (f v))
    | .inr (.inr (e,i)) => .inr (.inr (h e,flipIdx b i))
  inj' := by
    rintro (a|(v|⟨e,i⟩)) (c|(w|⟨e',j⟩)) eq <;> cases b <;>
      simp_all [flipIdx]

private theorem portMap_slot {S T : Shape} {k : ℕ} (f : S.V ↪ T.V) (m : S.E ↪ T.E) (b : Bool)
    (src : ∀ e, T.src (m e) = if b then f (S.dst e) else f (S.src e))
    (dst : ∀ e, T.dst (m e) = if b then f (S.src e) else f (S.dst e))
    (e : S.E) (i : ℕ) (hi : i ≤ k+1) :
    portMap f m b (S.slot k e i) = T.slot k (m e) (if b then k+1-i else i) := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true, if_false] at *
    cases i with
    | zero => simp [Shape.slot, portMap, src]
    | succ j => by_cases hj : j < k <;> simp [Shape.slot, portMap, dst, hj, flipIdx]
  | true =>
    simp only [if_true] at *
    cases i with
    | zero => simp [Shape.slot, portMap, dst]
    | succ j =>
      by_cases hj : j < k
      · have hpos : k+1-(j+1) ≠ 0 := by omega
        have hlt : k+1-(j+1)-1 < k := by omega
        simp only [Shape.slot, Nat.succ_ne_zero, if_false, Nat.add_one_sub_one,
          dif_pos hj, portMap, Function.Embedding.coeFn_mk, hpos, dif_pos hlt,
          flipIdx, if_true, Sum.inr.injEq, Prod.mk.injEq, true_and]
        apply Fin.ext
        simp only [Fin.val_rev]; omega
      · have eq : j = k := by omega
        subst j
        simp [Shape.slot, portMap, src]

/-- A mounting into the colored graph of another shape induces an embedding
of anchored patterns. A global color flip reverses every private path. -/
theorem lift_mount (S T : Shape) (k : ℕ) {W : Type} (G : SimpleGraph W)
    (hm : S.Mount T.graph T.color) (ht : T.Anchored k G) : S.Anchored k G := by
  obtain ⟨f,b,hcol,hadj⟩ := hm
  have chooseEdge (e : S.E) : ∃ q : T.E,
      T.src q = (if b then f (S.dst e) else f (S.src e)) ∧
      T.dst q = (if b then f (S.src e) else f (S.dst e)) := by
    rcases hadj e with ⟨q,h₁,h₂⟩ | ⟨q,h₁,h₂⟩
    · cases b with
      | false => exact ⟨q,h₁,h₂⟩
      | true => have h := congrArg T.color h₁; simp [hcol,T.src_color,S.src_color] at h
    · cases b with
      | true => exact ⟨q,h₁,h₂⟩
      | false => have h := congrArg T.color h₁; simp [hcol,T.src_color,S.dst_color] at h
  choose q h₁ h₂ using chooseEdge
  have hinj : Function.Injective q := by
    intro e g he
    have hs := congrArg T.src he
    have hd := congrArg T.dst he
    rw [h₁,h₁] at hs
    rw [h₂,h₂] at hd
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, EmbeddingLike.apply_eq_iff_eq] at *
    · exact S.simple (Prod.ext hs hd)
    · exact S.simple (Prod.ext hd hs)
  let m : S.E ↪ T.E := ⟨q,hinj⟩
  obtain ⟨g,hlink,hwalk⟩ := ht
  refine ⟨(portMap f m b).trans g, ?_, ?_⟩
  · intro v
    change G.Adj (g (.inl (S.color v ^^ b))) (g (.inr (.inl (f v))))
    rw [← hcol]; exact hlink _
  · intro e i hi
    change G.Adj (g (portMap f m b (S.slot k e i))) (g (portMap f m b (S.slot k e (i+1))))
    rw [portMap_slot f m b h₁ h₂ _ _ (by omega), portMap_slot f m b h₁ h₂ _ _ (by omega)]
    cases b with
    | false => exact hwalk (m e) i hi
    | true =>
      simpa only [if_true, show k+1-(i+1)=k-i by omega, show k+1-i=k-i+1 by omega]
        using (hwalk (m e) (k-i) (by omega)).symm

/-- Distinct shape edges give distinct unordered graph edges because their
order can be recovered from the bipartition. -/
theorem edges_le_graph (T : Shape) : Fintype.card T.E ≤ T.graph.edgeFinset.card := by
  classical
  rw [← card_univ]
  apply card_le_card_of_injOn (fun e => s(T.src e, T.dst e))
  · intro e _; apply mem_edgeFinset.mpr; exact Or.inl ⟨e,rfl,rfl⟩
  · intro e _ q _ he
    rcases Sym2.eq_iff.mp he with ⟨hs,hd⟩ | ⟨hs,_⟩
    · exact T.simple (Prod.ext hs hd)
    · have h := congrArg T.color hs; simp [T.src_color,T.dst_color] at h

theorem proper_graph (T : Shape) (v w : T.V) (h : T.graph.Adj v w) : T.color v ≠ T.color w := by
  rcases h with ⟨e,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ <;> simp [T.src_color,T.dst_color]

end
end E571.Linking
