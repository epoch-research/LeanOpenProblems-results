import FormalConjecturesUtil

/-! # A labelled sunflower lemma for embeddings of boundedly many coordinates. -/

open Fintype Finset Function

namespace Erdos571.Sunflower

def endSize (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => c * endSize c k + 1

private lemma endHom {C : Type*} [Fintype C] [Nonempty C] (k : ℕ)
    (col : Fin (endSize (card C) k) → Fin (endSize (card C) k) → C) :
    ∃ g : Fin k ↪ _, ∃ tag : Fin k → C, ∀ i j, i < j → col (g i) (g j) = tag i := by
  classical
  induction k with
  | zero => exact ⟨Function.Embedding.ofIsEmpty, Fin.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    -- One row controls the head-to-tail pair colors.
    simp only [endSize] at col ⊢
    let row (j : Fin (card C * endSize (card C) k)) := col 0 j.succ
    obtain ⟨c,hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card row
      (by simp : card C * endSize (card C) k ≤ card (Fin (card C * endSize (card C) k)))
    let s := Finset.univ.filter (row · = c)
    let lift : Fin (endSize (card C) k) ↪ Fin (card C * endSize (card C) k + 1) :=
      (s.orderEmbOfCardLe hc).toEmbedding.trans (Fin.succEmb _)
    have hcol x : col 0 (lift x) = c :=
      (mem_filter.mp (s.orderEmbOfCardLe_mem hc x)).2
    obtain ⟨g,tag,hg⟩ := ih (fun i j ↦ col (lift i) (lift j))
    let g' := g.trans lift
    refine ⟨⟨Fin.cons 0 g', Fin.cons_injective_iff.mpr ⟨?_,g'.injective⟩⟩, Fin.cons c tag, ?_⟩
    · rintro ⟨i,hi⟩
      exact Fin.succ_ne_zero _ hi
    · intro i j h
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp at h ⊢
      · exact hcol _
      · exact hg _ _ h

/-- Finite directed pair Ramsey: the monochromatic pattern is for earlier–later pairs only. -/
theorem uniform_pairs {C : Type*} [Fintype C] [Nonempty C] (k : ℕ) :
    ∃ N : ℕ, ∀ col : Fin N → Fin N → C,
      ∃ g : Fin k ↪ Fin N, ∃ c : C, ∀ i j, i < j → col (g i) (g j) = c := by
  classical
  use endSize (card C) (card C * k)
  intro col
  obtain ⟨g,tag,hg⟩ := endHom (card C * k) col
  obtain ⟨c,hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := k) tag (by simp)
  let s := Finset.univ.filter (tag · = c)
  let ord := s.orderEmbOfCardLe hc
  exact ⟨ord.toEmbedding.trans g, c, fun i j hij ↦
    (hg _ _ (ord.strictMono hij)).trans (mem_filter.mp (s.orderEmbOfCardLe_mem hc i)).2⟩

/-- From any sufficiently long list of labelled vertex injections one can choose `k` whose
cross-intersections all have the same kernel and agree on every coordinate in the kernel. -/
theorem labelled {J : Type*} [Fintype J] (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ {V : Type*} (f : Fin N → J ↪ V), ∃ g : Fin k ↪ Fin N, ∃ s : Finset J,
      ∀ ⦃i j : Fin k⦄, i ≠ j → ∀ a b, (f (g i) a = f (g j) b ↔ a = b ∧ a ∈ s) := by
  classical
  obtain ⟨N,hN⟩ := uniform_pairs (C := Finset (J × J)) k
  use N
  intro V f
  let col (i j : Fin N) := univ.filter fun q : J × J ↦ f i q.1 = f j q.2
  obtain ⟨g,c,hc⟩ := hN col
  let s := univ.filter fun a : J ↦ (a,a) ∈ c
  have hmem {i j : Fin k} (hij : i < j) (a b : J) : f (g i) a = f (g j) b ↔ (a,b) ∈ c := by
    rw [←hc _ _ hij]
    simp [col]
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have diag {a b : J} (h : (a,b) ∈ c) : a=b := by
    have h₀₁ := (hmem (show i₀ < i₁ by exact Nat.zero_lt_one) a b).mpr h
    have h₀₂ := (hmem (show i₀ < i₂ by exact Nat.zero_lt_succ 1) a b).mpr h
    have h₁₂ := (hmem (show i₁ < i₂ by exact Nat.lt_succ_self 1) a b).mpr h
    exact (f (g i₁)).injective (h₁₂.trans (h₀₂.symm.trans h₀₁))
  refine ⟨g,s,?_⟩
  have key {i j : Fin k} (hlt : i<j) (a b : J) : f (g i) a = f (g j) b ↔ a=b ∧ a ∈ s := by
    rw [hmem hlt]
    constructor
    · intro h
      obtain rfl := diag h
      exact ⟨rfl, mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · rintro ⟨rfl,h⟩
      exact (mem_filter.mp h).2
  intro i j hne a b
  rcases hne.lt_or_gt with h|h
  · exact key h a b
  · rw [eq_comm, key h]
    by_cases hh : a = b
    · subst_vars; rfl
    · simp [hh, Ne.symm hh]

end Erdos571.Sunflower
