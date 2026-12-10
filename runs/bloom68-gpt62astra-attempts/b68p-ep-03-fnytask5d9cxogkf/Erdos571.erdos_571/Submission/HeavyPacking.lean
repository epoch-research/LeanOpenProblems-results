import Submission.HeavyAvoid

/-! # Independent path choices for each edge index -/

namespace E571.Heavy

/-- Greedily reserve all old/special vertices and all previously used path
 interiors. Parallel edges are treated as distinct tasks. -/
theorem pack_prefixes {V E : Type} [Fintype V] [Fintype E] {G : SimpleGraph V} {k f : ℕ}
    (A : Finset (Seq V (k+1))) (hA : A ⊆ paths G (k+1)) (hb : SegBound A k f)
    (x y : E → V) (F : Finset V)
    (hr : ∀ e, (F.card + Fintype.card E * k)*k*f^2 < (endsFiber A (x e) (y e)).card) :
    ∃ p : E → Seq V (k+1), (∀ e, p e ∈ A ∧ first (p e) = x e ∧ last (p e) = y e) ∧
      (∀ e i, mid (p e) i ∉ F) ∧ Function.Injective (fun t : E × Fin k => mid (p t.1) t.2) := by
  classical
  have fill (S : Finset E) : ∃ p : E → Seq V (k+1),
      (∀ e ∈ S, p e ∈ A ∧ first (p e) = x e ∧ last (p e) = y e) ∧
      (∀ e ∈ S, ∀ i, mid (p e) i ∉ F) ∧
      ∀ e ∈ S, ∀ b ∈ S, ∀ i j, mid (p e) i = mid (p b) j → e = b ∧ i = j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun e _ => x e, by simp, by simp, by simp⟩
    | @insert a S ha ih =>
      obtain ⟨p,hp,hF,hinj⟩ := ih
      let U := (S ×ˢ (Finset.univ : Finset (Fin k))).image fun t => mid (p t.1) t.2
      have hc : (F ∪ U).card ≤ F.card + Fintype.card E * k := by
        apply (Finset.card_union_le ..).trans (Nat.add_le_add_left _ _)
        apply Finset.card_image_le.trans
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ S.card_le_univ
      obtain ⟨q,hq,hx,hy,havoid⟩ := avoid A hb (x a) (y a) (F ∪ U)
        ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans_lt (hr a))
      have hpath : IsPath G q := (Finset.mem_filter.mp (hA hq)).2
      have hqinj : Function.Injective (mid q) := hpath.1.comp ((Fin.castSucc_injective _).comp (Fin.succ_injective _))
      have hdis (i) {b} (hb : b ∈ S) (j) : mid q i ≠ mid (p b) j := by
        intro he
        apply havoid i
        rw [he]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(b,j),Finset.mem_product.mpr ⟨hb,Finset.mem_univ j⟩,rfl⟩)
      refine ⟨Function.update p a q, ?_, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | he
        · simpa using And.intro hq (And.intro hx hy)
        · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem he ha)] using hp e he
      · intro e he i
        rcases Finset.mem_insert.mp he with rfl | he
        · simpa using (fun h => havoid i (Finset.mem_union_left _ h) : mid q i ∉ F)
        · simpa only [Function.update_of_ne (ne_of_mem_of_not_mem he ha)] using hF e he i
      · intro e he b hb i j heq
        by_cases he' : e = a <;> by_cases hb' : b = a
        · subst e; subst b; exact ⟨rfl,hqinj (by simpa using heq)⟩
        · subst e
          simp only [Function.update_self, Function.update_of_ne hb'] at heq
          exact (hdis i ((Finset.mem_insert.mp hb).resolve_left hb') j heq).elim
        · subst b
          simp only [Function.update_self, Function.update_of_ne he'] at heq
          exact (hdis j ((Finset.mem_insert.mp he).resolve_left he') i heq.symm).elim
        · simp only [Function.update_of_ne he', Function.update_of_ne hb'] at heq
          exact hinj e ((Finset.mem_insert.mp he).resolve_left he') b ((Finset.mem_insert.mp hb).resolve_left hb') i j heq
  obtain ⟨p,hp,hF,hinj⟩ := fill Finset.univ
  refine ⟨p,fun e => hp e (Finset.mem_univ _),fun e => hF e (Finset.mem_univ _), ?_⟩
  rintro ⟨e,i⟩ ⟨b,j⟩ he
  exact Prod.ext (hinj _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ _ he).1
    (hinj _ (Finset.mem_univ _) _ (Finset.mem_univ _) _ _ he).2

end E571.Heavy
