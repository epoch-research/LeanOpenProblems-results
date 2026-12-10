import Submission.PathDefs

/-! Reconstruction and cardinality bounds for consecutive segments of tuples. -/

namespace Erdos571.PathCount

variable {V : Type*}

@[simp] theorem segment_zero {j : ℕ} (p : Tuple V j) (s l : ℕ) (h : s + l ≤ j) :
    segment p s l h 0 = p ⟨s, by omega⟩ := rfl

@[simp] theorem segment_last {j : ℕ} (p : Tuple V j) (s l : ℕ) (h : s + l ≤ j) :
    segment p s l h (Fin.last l) = p ⟨s + l, by omega⟩ := rfl

@[simp] theorem endpoints_segment {j : ℕ} (p : Tuple V j) (s l : ℕ) (h : s + l ≤ j) :
    endpoints (segment p s l h) = (p ⟨s, by omega⟩, p ⟨s + l, by omega⟩) := rfl

/-- Restricting twice adds the two starting offsets. -/
@[simp] theorem segment_segment {j : ℕ} (p : Tuple V j) (s l : ℕ) (h : s + l ≤ j)
    (i r : ℕ) (hir : i + r ≤ l) :
    segment (segment p s l h) i r hir = segment p (s + i) r (by omega) := by
  funext t
  simp only [segment, Nat.add_assoc]

/-- With both endpoints fixed, deleting the first and last edge loses no information. -/
theorem injOn_segment_endpoints {k : ℕ} (e : V × V) :
    Set.InjOn (fun p : Tuple V (k + 2) ↦ segment p 1 k (by omega))
      {p | endpoints p = e} := by
  intro p hp q hq hm
  have he : endpoints p = endpoints q := (hp : endpoints p = e).trans (hq : endpoints q = e).symm
  funext t
  cases t using Fin.cases with
  | zero => exact congrArg Prod.fst he
  | succ t =>
    cases t using Fin.lastCases with
    | last => exact congrArg Prod.snd he
    | cast t => simpa only [segment, Nat.one_add] using! congrFun hm t

/-- A common middle segment as well as common endpoints leave at most one tuple. -/
theorem card_le_one_of_endpoints_segment {k : ℕ} (S : Finset (Tuple V (k + 2)))
    {e : V × V} {m : Tuple V k} (he : ∀ p ∈ S, endpoints p = e)
    (hm : ∀ p ∈ S, segment p 1 k (by omega) = m) : S.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
  exact injOn_segment_endpoints (k := k) e (he p hp) (he q hq) ((hm p hp).trans (hm q hq).symm)

/-- A prefix and suffix meeting at `i` jointly determine the whole tuple, even at `i = 0, j`. -/
theorem injective_segment_split {j : ℕ} (i : ℕ) (hi : i ≤ j) :
    Function.Injective (fun p : Tuple V j ↦
      (segment p 0 i (by omega), segment p i (j - i) (by omega))) := by
  intro p q h
  funext ⟨t, ht⟩
  by_cases hti : t ≤ i
  · simpa only [segment, Nat.zero_add] using
      congrFun (congrArg Prod.fst h) (⟨t, by omega⟩ : Fin (i + 1))
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : i ≤ t)
    exact congrFun (congrArg Prod.snd h) (⟨u, by omega⟩ : Fin (j - i + 1))

/-- On any finite family with common endpoints, the middle-segment image has the same size. -/
theorem card_eq_image_segment_of_endpoints {k : ℕ} (S : Finset (Tuple V (k + 2)))
    [DecidableEq (Tuple V k)] {e : V × V} (he : ∀ p ∈ S, endpoints p = e) :
    S.card = (S.image (fun p ↦ segment p 1 k (by omega))).card := by
  exact (Finset.card_image_of_injOn ((injOn_segment_endpoints (k := k) e).mono
    (fun ⦃p⦄ hp ↦ he p hp))).symm

/-- A family injects into the Cartesian product of its prefix and suffix images. -/
theorem split_image_card_le {j : ℕ} (S : Finset (Tuple V j)) (i : ℕ) (hi : i ≤ j)
    [DecidableEq (Tuple V i)] [DecidableEq (Tuple V (j - i))] :
    S.card ≤ (S.image (fun p ↦ segment p 0 i (by omega))).card *
      (S.image (fun p ↦ segment p i (j - i) (by omega))).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn _ ?_ (injective_segment_split (V := V) i hi).injOn
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩

/-- Bounds on the two segment images multiply. No endpoint or pinning hypothesis is needed. -/
theorem split_card_le {j : ℕ} (S : Finset (Tuple V j)) (i : ℕ) (hi : i ≤ j)
    [DecidableEq (Tuple V i)] [DecidableEq (Tuple V (j - i))] {B₁ B₂ : ℕ}
    (h₁ : (S.image (fun p ↦ segment p 0 i (by omega))).card ≤ B₁)
    (h₂ : (S.image (fun p ↦ segment p i (j - i) (by omega))).card ≤ B₂) :
    S.card ≤ B₁ * B₂ :=
  (split_image_card_le S i hi).trans (Nat.mul_le_mul h₁ h₂)

end Erdos571.PathCount
