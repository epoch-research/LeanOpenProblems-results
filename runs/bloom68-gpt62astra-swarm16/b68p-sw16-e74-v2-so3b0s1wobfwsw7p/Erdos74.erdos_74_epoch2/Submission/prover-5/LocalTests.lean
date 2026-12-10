import FormalConjecturesUtil

/-! A bounded tree search either finds a single edge-deletion set that works
on all small vertex sets, or gives a bounded-size certificate of failure. -/

namespace E74
open SimpleGraph

def hitBound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | k + 1 => L + L^2 * hitBound L k

private def good {V : Type*} (G : SimpleGraph V) (D : Finset (Sym2 V)) (W : Finset V) :=
  ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ D → c x ≠ c y

private theorem witness {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L k : ℕ) (D : Finset (Sym2 V))
    (h : ¬ ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∀ W : Finset V, W.card ≤ L → good G (D ∪ F) W) :
    ∃ S : Finset V, S.card ≤ hitBound L k ∧
      ∀ F : Finset (Sym2 V), F.card ≤ k → ¬ good G (D ∪ F) S := by
  classical
  have hnode : ¬ ∀ W : Finset V, W.card ≤ L → good G D W := by
    intro hc
    exact h ⟨∅, by simp, by simpa using hc⟩
  push Not at hnode
  obtain ⟨S, hScard, hS⟩ := hnode
  induction k generalizing D S with
  | zero =>
    refine ⟨S, hScard, fun F hF ↦ ?_⟩
    have : F = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [this] using hS
  | succ k ih =>
    have children (p : V × V) : ∃ T : Finset V, T.card ≤ hitBound L k ∧
        ∀ F : Finset (Sym2 V), F.card ≤ k → ¬ good G ((insert s(p.1,p.2) D) ∪ F) T := by
      have hn : ¬ ∃ F : Finset (Sym2 V), F.card ≤ k ∧
          ∀ W : Finset V, W.card ≤ L → good G ((insert s(p.1,p.2) D) ∪ F) W := by
        rintro ⟨F, hF, hc⟩
        refine h ⟨insert s(p.1,p.2) F, ?_, ?_⟩
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · simpa [Finset.insert_union, Finset.union_insert] using hc
      have hn' : ¬ ∀ W : Finset V, W.card ≤ L → good G (insert s(p.1,p.2) D) W := by
        intro hc
        exact hn ⟨∅, by simp, by simpa using hc⟩
      push Not at hn'
      obtain ⟨W, hw1, hw2⟩ := hn'
      exact ih _ hn W hw1 hw2
    choose T hTcard hT using children
    let P := S ×ˢ S
    let U := S ∪ P.biUnion T
    refine ⟨U, ?_, ?_⟩
    · calc
        U.card ≤ S.card + (P.biUnion T).card := Finset.card_union_le _ _
        _ ≤ S.card + ∑ p ∈ P, (T p).card := Nat.add_le_add_left (Finset.card_biUnion_le) _
        _ ≤ L + ∑ _p ∈ P, hitBound L k := Nat.add_le_add hScard (Finset.sum_le_sum (fun p _ ↦ hTcard p))
        _ ≤ L + L^2 * hitBound L k := by
          simp only [Finset.sum_const, smul_eq_mul, P, Finset.card_product, pow_two]
          gcongr
        _ = hitBound L (k + 1) := rfl
    · rintro F hF ⟨c, hc⟩
      have hmono : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ s(x,y) ∉ D ∧ c x = c y := by
        by_contra! hne
        exact hS ⟨c, by aesop⟩
      obtain ⟨x, hx, y, hy, hxy, hxyn, heq⟩ := hmono
      have he : s(x,y) ∈ F := by
        by_contra hno
        exact hc (Finset.mem_union_left _ hx) (Finset.mem_union_left _ hy) hxy (by simp [hno, hxyn]) heq
      have hcard : (F.erase s(x,y)).card ≤ k := by rw [Finset.card_erase_of_mem he]; omega
      apply hT (x,y) (F.erase s(x,y)) hcard
      refine ⟨c, fun a b ha hb hab hn ↦ hc ?_ ?_ hab ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, ha⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(x,y), Finset.mem_product.mpr ⟨hx, hy⟩, hb⟩)
      · intro hmem
        apply hn
        by_cases hpair : s(a,b) = s(x,y)
        · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl hpair))
        · rcases Finset.mem_union.mp hmem with hd | hf
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hd)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hpair, hf⟩)

theorem localBipartize {V : Type*} (G : SimpleGraph V) (L k : ℕ)
    (h : ∀ W : Finset V, W.card ≤ hitBound L k →
      ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ∃ c : V → Bool, ∀ ⦃x y : V⦄,
        x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y) :
    ∃ E : Finset (Sym2 V), E.card ≤ k ∧ ∀ W : Finset V, W.card ≤ L →
      ∃ c : V → Bool, ∀ ⦃x y : V⦄, x ∈ W → y ∈ W →
        (G.deleteEdges (E : Set _)).Adj x y → c x ≠ c y := by
  classical
  have hsol : ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∀ W : Finset V, W.card ≤ L →
      good G ((∅ : Finset (Sym2 V)) ∪ F) W := by
    by_contra hn
    obtain ⟨W, hW, hwf⟩ := witness G L k ∅ hn
    obtain ⟨E, hE, hc⟩ := h W hW
    exact hwf E hE (by simpa [good] using hc)
  obtain ⟨E, hE, hc⟩ := hsol
  refine ⟨E, hE, fun W hW ↦ ?_⟩
  obtain ⟨c, hcol⟩ := hc W hW
  exact ⟨c, fun x y hx hy hadj ↦ hcol hx hy (deleteEdges_adj.mp hadj).1 (by simpa using (deleteEdges_adj.mp hadj).2)⟩

open Filter

theorem exists_slow (B : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ k n : ℕ, n ≤ B k → f n ≤ k := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ B k + k := ⟨n, Nat.le_add_left n (B n)⟩
  let f (n : ℕ) := Nat.find (ex n)
  refine ⟨f, tendsto_atTop.2 ?_, fun k n hn ↦ Nat.find_min' (ex n) (by omega : n ≤ B k + k)⟩
  intro b
  let M := (Finset.range b).sup (fun i ↦ B i + i)
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  by_contra! h
  have hs : n ≤ B (f n) + f n := Nat.find_spec (ex n)
  have hm : B (f n) + f n ≤ M := Finset.le_sup (f := fun i ↦ B i + i) (Finset.mem_range.mpr h)
  omega

end E74
