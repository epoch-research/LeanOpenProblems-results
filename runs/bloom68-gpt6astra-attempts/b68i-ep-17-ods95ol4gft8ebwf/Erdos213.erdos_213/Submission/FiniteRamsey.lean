import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# A self-contained finite two-color hypergraph Ramsey lemma

The installed library has definitions of hypergraph Ramsey numbers but does not
supply their general finiteness theorem.  The elementary proof here inducts on
uniformity and then on the sum of the two desired homogeneous cardinalities.
It uses no compactness, infinite configuration, or arithmetic hypothesis.
-/

namespace Support.FiniteRamsey

/-- All `k`-subsets of `S` have color `b`. -/
def Monochromatic {α : Type*} (k : ℕ) (c : Finset α → Bool)
    (S : Finset α) (b : Bool) : Prop :=
  ∀ e ⊆ S, e.card = k → c e = b

theorem Monochromatic.mono {α : Type*} {k : ℕ} {c : Finset α → Bool}
    {S T : Finset α} {b : Bool} (h : Monochromatic k c S b) (hT : T ⊆ S) :
    Monochromatic k c T b :=
  fun e he hk => h e (he.trans hT) hk

/-- An off-diagonal finite Ramsey bound. -/
def IsBound (k s t N : ℕ) : Prop :=
  ∀ (n : ℕ) (c : Finset (Fin n) → Bool) (V : Finset (Fin n)), N ≤ V.card →
    (∃ S ⊆ V, S.card = s ∧ Monochromatic k c S false) ∨
    (∃ S ⊆ V, S.card = t ∧ Monochromatic k c S true)

theorem monochromatic_insert {α : Type*} [DecidableEq α]
    {k : ℕ} {c : Finset α → Bool} {S : Finset α} {b : Bool} {v : α}
    (h : Monochromatic (k + 1) c S b)
    (hv : Monochromatic k (fun e => c (insert v e)) S b) :
    Monochromatic (k + 1) c (insert v S) b := by
  intro e he hk
  by_cases hve : v ∈ e
  · have hsub : e.erase v ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp (he (Finset.mem_of_mem_erase hx)) with h | h
      · exact ((Finset.mem_erase.mp hx).1 h).elim
      · exact h
    have hcard : (e.erase v).card = k := by
      rw [Finset.card_erase_of_mem hve, hk]
      omega
    simpa only [Finset.insert_erase hve] using hv (e.erase v) hsub hcard
  · apply h e ?_ hk
    intro x hx
    rcases Finset.mem_insert.mp (he hx) with rfl | h
    · exact (hve hx).elim
    · exact h

theorem bound_step {k s t Ns Nt N : ℕ}
    (hs : IsBound (k + 1) s (t + 1) Ns)
    (ht : IsBound (k + 1) (s + 1) t Nt)
    (hk : IsBound k (max Ns Nt) (max Ns Nt) N) :
    IsBound (k + 1) (s + 1) (t + 1) (N + 1) := by
  intro n c V hV
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < V.card by omega)
  have hcard : N ≤ (V.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  rcases hk n (fun e => c (insert v e)) (V.erase v) hcard with
    ⟨W, hWV, hWcard, hW⟩ | ⟨W, hWV, hWcard, hW⟩
  · rcases hs n c W (by rw [hWcard]; exact le_max_left _ _) with
      ⟨S, hSW, hScard, hS⟩ | ⟨S, hSW, hScard, hS⟩
    · have hSv : v ∉ S := fun hvS => (Finset.mem_erase.mp (hWV (hSW hvS))).1 rfl
      exact Or.inl ⟨insert v S,
        Finset.insert_subset hv ((hSW.trans hWV).trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem hSv, hScard],
        monochromatic_insert hS (hW.mono hSW)⟩
    · exact Or.inr ⟨S, (hSW.trans hWV).trans (Finset.erase_subset _ _), hScard, hS⟩
  · rcases ht n c W (by rw [hWcard]; exact le_max_right _ _) with
      ⟨S, hSW, hScard, hS⟩ | ⟨S, hSW, hScard, hS⟩
    · exact Or.inl ⟨S, (hSW.trans hWV).trans (Finset.erase_subset _ _), hScard, hS⟩
    · have hSv : v ∉ S := fun hvS => (Finset.mem_erase.mp (hWV (hSW hvS))).1 rfl
      exact Or.inr ⟨insert v S,
        Finset.insert_subset hv ((hSW.trans hWV).trans (Finset.erase_subset _ _)),
        by rw [Finset.card_insert_of_notMem hSv, hScard],
        monochromatic_insert hS (hW.mono hSW)⟩

/-- Finite Ramsey finiteness, for all uniformities and both target sizes. -/
theorem exists_bound (k s t : ℕ) : ∃ N, IsBound k s t N := by
  induction k generalizing s t with
  | zero =>
    refine ⟨max s t, ?_⟩
    intro n c V hV
    cases hc : c ∅ with
    | false =>
      obtain ⟨S, hSV, hS⟩ := Finset.exists_subset_card_eq ((le_max_left s t).trans hV)
      refine Or.inl ⟨S, hSV, hS, ?_⟩
      intro e _ he
      simpa only [Finset.card_eq_zero.mp he] using hc
    | true =>
      obtain ⟨S, hSV, hS⟩ := Finset.exists_subset_card_eq ((le_max_right s t).trans hV)
      refine Or.inr ⟨S, hSV, hS, ?_⟩
      intro e _ he
      simpa only [Finset.card_eq_zero.mp he] using hc
  | succ k ih =>
    suffices h : ∀ u s t : ℕ, s + t = u → ∃ N, IsBound (k + 1) s t N from
      h (s + t) s t rfl
    intro u
    induction u using Nat.strong_induction_on with
    | h u ihu =>
      intro s t hst
      cases s with
      | zero =>
        refine ⟨0, ?_⟩
        intro n c V _
        refine Or.inl ⟨∅, Finset.empty_subset _, rfl, ?_⟩
        intro e he hk
        have : e = ∅ := Finset.subset_empty.mp he
        simp [this] at hk
      | succ s =>
        cases t with
        | zero =>
          refine ⟨0, ?_⟩
          intro n c V _
          refine Or.inr ⟨∅, Finset.empty_subset _, rfl, ?_⟩
          intro e he hk
          have : e = ∅ := Finset.subset_empty.mp he
          simp [this] at hk
        | succ t =>
          obtain ⟨Ns, hs⟩ := ihu (s + (t + 1)) (by omega) s (t + 1) rfl
          obtain ⟨Nt, ht⟩ := ihu ((s + 1) + t) (by omega) (s + 1) t rfl
          obtain ⟨N, hN⟩ := ih (max Ns Nt) (max Ns Nt)
          exact ⟨N + 1, bound_step hs ht hN⟩

/-- The diagonal extraction on a finite labelled set. -/
theorem exists_homogeneous (k m : ℕ) :
    ∃ N, ∀ c : Finset (Fin N) → Bool,
      ∃ S : Finset (Fin N), S.card = m ∧ ∃ b, Monochromatic k c S b := by
  obtain ⟨N, hN⟩ := exists_bound k m m
  refine ⟨N, fun c => ?_⟩
  rcases hN N c Finset.univ (by simp) with ⟨S, _, hcard, hS⟩ | ⟨S, _, hcard, hS⟩
  · exact ⟨S, hcard, false, hS⟩
  · exact ⟨S, hcard, true, hS⟩


/-- Ordered-tuple formulation: every increasing `k`-tuple in the extracted
increasing `m`-tuple has the same color. -/
theorem exists_ordered_homogeneous (k m : ℕ) :
    ∃ N, ∀ c : (Fin k ↪o Fin N) → Bool,
      ∃ f : Fin m ↪o Fin N, ∃ b : Bool,
        ∀ g : Fin k ↪o Fin m, c (g.trans f) = b := by
  classical
  obtain ⟨N, hN⟩ := exists_homogeneous k m
  refine ⟨N, fun c => ?_⟩
  let C : Finset (Fin N) → Bool := fun e =>
    if he : e.card = k then c (e.orderEmbOfFin he) else false
  obtain ⟨S, hScard, b, hS⟩ := hN C
  let f : Fin m ↪o Fin N := S.orderEmbOfFin hScard
  refine ⟨f, b, fun g => ?_⟩
  let e : Finset (Fin N) := Finset.univ.map (g.trans f).toEmbedding
  have hecard : e.card = k := by simp [e]
  have heS : e ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem hScard (g i)
  have heq : e.orderEmbOfFin hecard = g.trans f := by
    symm
    apply Finset.orderEmbOfFin_unique'
    intro i
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hh := hS e heS hecard
  simpa only [C, dif_pos hecard, heq] using hh

end Support.FiniteRamsey
