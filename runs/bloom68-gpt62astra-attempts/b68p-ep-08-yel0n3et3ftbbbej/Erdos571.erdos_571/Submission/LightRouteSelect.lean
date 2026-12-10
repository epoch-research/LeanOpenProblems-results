import Submission.PathCounts

/-! Fix the two poles by averaging, then color only the remaining `k+2` positions. -/

noncomputable section
open scoped Classical
open Finset Function
namespace Erdos571.LightRoute
open Paths

variable {V : Type} {n k : ℕ}

/-- The long path with poles `a,b` and the indicated ordered middle. -/
def full (a b : V) (p : Fin n → V) : List V := a :: (List.ofFn p ++ [b])

def good [Fintype V] (G : SimpleGraph V) (S : ℕ → Finset (List V)) (k : ℕ) : Finset (List V) :=
  (paths G (k+3)).filter fun p => ∀ i, 1 ≤ i → i ≤ k+1 → ∀ z, z+i ≤ k+3 →
    (p.drop z).take (i+1) ∈ S i

private theorem fixedPoles [Fintype V] [Nonempty V] (P : Finset (List V))
    (hP : ∀ p ∈ P, p.length = n+2 ∧ p.Nodup) :
    ∃ a b : V, P.card ≤ (Fintype.card V)^2 *
      (univ.filter fun f : Fin n → V => full a b f ∈ P).card := by
  let v : V := Classical.arbitrary V
  let ends (p : List V) := (p.headD v, p.getLastD v)
  let F (e : V × V) := P.filter fun p => ends p = e
  obtain ⟨⟨a,b⟩, _, hmax⟩ := univ.exists_max_image (fun e => (F e).card) univ_nonempty
  let Q := univ.filter fun f : Fin n → V => full a b f ∈ P
  refine ⟨a,b, ?_⟩
  calc
    P.card = ∑ e, (F e).card := card_eq_sum_card_fiberwise (f := ends) (fun _ _ => mem_univ _)
    _ ≤ (Fintype.card V)^2 * (F (a,b)).card := by
      simpa only [sum_const, card_univ, Fintype.card_prod, Nat.nsmul_eq_mul, pow_two] using sum_le_sum hmax
    _ ≤ (Fintype.card V)^2 * Q.card := by
      apply Nat.mul_le_mul_left
      apply (card_le_card (show F (a,b) ⊆ Q.image (full a b) from ?_)).trans card_image_le
      intro p hp
      obtain ⟨hmem, he⟩ := mem_filter.mp hp
      obtain ⟨hl, hn⟩ := hP p hmem
      have hne : p ≠ [] := by rintro rfl; simp at hl
      have hx : p.head? = some (p.headD v) := by simp [List.head?_eq_some_head hne]
      have hy : p.getLast? = some (p.getLastD v) := by simp [List.getLast?_eq_some_getLast hne]
      obtain ⟨f, hf, _, _⟩ := exists_internal_tuple hl hn
        (hx.trans (congrArg some (congrArg Prod.fst he))) (hy.trans (congrArg some (congrArg Prod.snd he)))
      have hfull : p = full a b f := hf
      exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hfull ▸ hmem⟩, hf.symm⟩

/-- Overwrite the colors on `p` with their positions. The overwritten colors,
recorded in order, together with the resulting coloring recover the input. -/
private theorem colorCost [Fintype V] (p : Fin n → V) (hp : Injective p) :
    (univ : Finset (V → Fin n)).card ≤ n^n *
      (univ.filter fun c : V → Fin n => ∀ j, c (p j) = j).card := by
  let Q := univ.filter fun c : V → Fin n => ∀ j, c (p j) = j
  calc
    _ ≤ ((univ : Finset (Fin n → Fin n)) ×ˢ Q).card := by
      apply card_le_card_of_injOn (fun c => (c ∘ p, extend p id c))
      · intro c _
        exact mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hp.extend_apply id c⟩⟩
      · intro c _ d _ he
        obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
        funext v
        by_cases hv : ∃ j, p j = v
        · obtain ⟨j,rfl⟩ := hv
          exact congrFun he₁ j
        · simpa only [extend_apply' _ _ _ hv] using congrFun he₂ v
    _ = _ := by simp only [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Q]

private theorem chooseColor [Fintype V] [NeZero n] (P : Finset (Fin n → V))
    (hP : ∀ p ∈ P, Injective p) :
    ∃ c : V → Fin n, P.card ≤ n^n * (P.filter fun p => ∀ j, c (p j) = j).card := by
  let U := (univ : Finset (V → Fin n))
  let ok (p : Fin n → V) (c : V → Fin n) := ∀ j, c (p j) = j
  obtain ⟨c, _, hmax⟩ := U.exists_max_image (fun c => (P.bipartiteBelow ok c).card) univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_left (hc := show 0 < U.card from card_pos.mpr univ_nonempty) ?_⟩
  calc
    U.card * P.card = ∑ _p ∈ P, U.card := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, n^n * (U.bipartiteAbove ok p).card := sum_le_sum fun p hp => colorCost p (hP p hp)
    _ = n^n * ∑ d ∈ U, (P.bipartiteBelow ok d).card := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ n^n * (U.card * (P.bipartiteBelow ok c).card) := by
      apply Nat.mul_le_mul_left
      simpa only [sum_const, Nat.nsmul_eq_mul] using sum_le_sum hmax
    _ = _ := by change _ = U.card * (n^n * (P.bipartiteBelow ok c).card); ac_rfl

/-- A single ordered pole pair and ordered layering support many middle tuples. -/
theorem select [Fintype V] [Nonempty V] (G : SimpleGraph V) (S : ℕ → Finset (List V)) (k : ℕ) :
    ∃ (a b : V) (c : V → Fin (k+2)) (P : Finset (Fin (k+2) → V)),
      (∀ p ∈ P, full a b p ∈ good G S k ∧ ∀ j, c (p j) = j) ∧
      (good G S k).card ≤ (Fintype.card V)^2 * (k+2)^(k+2) * P.card := by
  obtain ⟨a,b,hcount⟩ := fixedPoles (n := k+2) (good G S k) (by
    intro p hp
    obtain ⟨hl, hn, _⟩ := mem_paths.mp (mem_filter.mp hp).1
    exact ⟨hl, hn⟩)
  let Q := univ.filter fun f : Fin (k+2) → V => full a b f ∈ good G S k
  obtain ⟨c,hc⟩ := chooseColor Q (by
    intro f hf
    have hp := mem_paths.mp (mem_filter.mp (mem_filter.mp hf).2).1
    exact List.nodup_ofFn.mp (List.nodup_append.mp hp.2.1.tail).1)
  refine ⟨a,b,c,Q.filter (fun p => ∀ j, c (p j) = j), ?_, ?_⟩
  · exact fun f hf => ⟨(mem_filter.mp (mem_filter.mp hf).1).2, (mem_filter.mp hf).2⟩
  · rw [mul_assoc]
    exact hcount.trans (Nat.mul_le_mul_left _ hc)

end Erdos571.LightRoute
