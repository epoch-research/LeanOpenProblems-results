import FormalConjecturesUtil

/-! # Finite sets of endpoints of varying edge exceptions -/
namespace E74Work

universe u
variable {V : Type u}

/-- Vertices incident to at least one chosen (unordered) pair. -/
noncomputable def ends (E : Finset (Sym2 V)) : Finset V := by
  classical
  exact E.biUnion Sym2.toFinset

@[simp] theorem mem_ends {E : Finset (Sym2 V)} {v : V} : v ∈ ends E ↔ ∃ e ∈ E, v ∈ e := by
  classical
  simp [ends, Sym2.mem_toFinset]

theorem card_ends_le (E : Finset (Sym2 V)) : (ends E).card ≤ 2 * E.card := by
  classical
  simpa only [ends, Nat.mul_comm 2 E.card] using
    Finset.card_biUnion_le_card_mul E Sym2.toFinset 2 (by
      intro e he
      rw [Sym2.card_toFinset]
      split <;> omega)

/-- Cumulative set of endpoints of the finite exceptions chosen so far, including stage `n`. -/
noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact fun n => (Finset.range (n+1)).biUnion (fun j => ends (E j))

@[simp] theorem mem_centers {E : ℕ → Finset (Sym2 V)} {n : ℕ} {v : V} :
    v ∈ centers E n ↔ ∃ j ≤ n, ∃ e ∈ E j, v ∈ e := by
  classical
  simp [centers]

theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  intro m n h v hv
  obtain ⟨j, hj, he⟩ := mem_centers.mp hv
  exact mem_centers.mpr ⟨j, le_trans hj h, he⟩

theorem end_mem_centers {E : ℕ → Finset (Sym2 V)} {j n : ℕ} (hj : j ≤ n)
    {e : Sym2 V} (he : e ∈ E j) {v : V} (hv : v ∈ e) : v ∈ centers E n :=
  mem_centers.mpr ⟨j, hj, e, he, hv⟩

theorem card_centers_le {E : ℕ → Finset (Sym2 V)} (hE : ∀ j, (E j).card ≤ j) :
    ∀ n, (centers E n).card ≤ n*(n+1) := by
  classical
  intro n
  induction n with
  | zero =>
    simp only [centers, zero_add, Finset.range_one, Finset.singleton_biUnion, zero_mul]
    exact (card_ends_le (E 0)).trans (by have := hE 0; omega)
  | succ n ih =>
    have hstep : centers E (n+1) = ends (E (n+1)) ∪ centers E n := by
      simp only [centers, Finset.range_add_one (n := n+1), Finset.biUnion_insert]
    rw [hstep]
    exact (Finset.card_union_le _ _).trans (by
      have hh := card_ends_le (E (n+1))
      have he := hE (n+1)
      nlinarith)

end E74Work
