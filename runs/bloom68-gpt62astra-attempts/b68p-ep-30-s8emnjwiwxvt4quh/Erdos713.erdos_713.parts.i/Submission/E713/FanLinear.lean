import Submission.E713.Core

/-! A base square lifts to a complete `10 × 10` and hence to a nine-arm fan. -/
namespace E713.Fan
open SimpleGraph
open scoped Classical
variable {V W : Type*} {G : SimpleGraph V} {B : SimpleGraph W}

private def completeFan {s : ℕ} (l r : Fin (s+1) ↪ V) (K : ∀ i j, G.Adj (l i) (r j)) : FanAt G s (l 0) (r 0) where
  adj := K 0 0
  inner := ⟨fun p => if p.2 then l p.1.succ else r p.1.succ, by
    rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h
    · exact Prod.ext (Fin.succ_injective _ (r.injective h)) rfl
    · exact ((K _ _).ne h.symm).elim
    · exact ((K _ _).ne h).elim
    · exact Prod.ext (Fin.succ_injective _ (l.injective h)) rfl⟩
  fresh := by rintro ⟨i,_|_⟩; exact ⟨(K _ _).ne.symm, r.injective.ne (Fin.succ_ne_zero _)⟩; exact ⟨l.injective.ne (Fin.succ_ne_zero _),(K _ _).ne⟩
  path := fun j => ⟨K _ _,(K _ _).symm,K _ _⟩

private noncomputable def ten (x y : W) (hn : x ≠ y) : Fin 10 ↪ W × Fin 5 :=
  let e := (Fintype.equivFinOfCardEq (α := Bool × Fin 5) (n := 10) (by decide)).symm
  e.toEmbedding.trans ⟨fun p => (if p.1 then y else x,p.2),by
    rintro ⟨(_|_),i⟩ ⟨(_|_),j⟩ h <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    · exact Prod.ext rfl h₂
    · exact (hn h₁).elim
    · exact (hn h₁.symm).elim
    · exact Prod.ext rfl h₂⟩

private theorem ten_cases {x y : W} (hn : x ≠ y) (i : Fin 10) : (ten x y hn i).1 = x ∨ (ten x y hn i).1 = y := by
  change (if _ then y else x) = x ∨ (if _ then y else x) = y; split_ifs <;> simp

theorem linear_of_blow_contained (hf : FanFree G 9) (hb : blow B 5 ⊑ G) : Linear B := by
  obtain ⟨f⟩ := hb
  intro x y a b hxa hxb hya hyb; by_contra! hn
  let l := (ten x y hn.1).trans f.toEmbedding
  let r := (ten a b hn.2).trans f.toEmbedding
  have K (i j : Fin 10) : G.Adj (l i) (r j) := by
    apply f.toHom.map_adj
    change B.Adj (ten x y hn.1 i).1 (ten a b hn.2 j).1
    rcases ten_cases hn.1 i with h|h <;> rcases ten_cases hn.2 j with h'|h' <;> rw [h,h'] <;> assumption
  exact (hf _ _).false (completeFan l r K)
end E713.Fan
