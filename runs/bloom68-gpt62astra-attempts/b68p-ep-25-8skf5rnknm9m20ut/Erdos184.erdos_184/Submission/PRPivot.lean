import Submission.PRNeighborhood

/-! Find the earliest vertex of the original path adjacent to any reachable
end. It starts a closable suffix, since every rotation fixes the prefix up to it. -/
namespace EG184.PR

variable {V : Finset ℕ} {E : Edges} {p q : Word} {n j : ℕ}

def Touch (E : Edges) (n : ℕ) (p : Word) (i : ℕ) : Prop :=
  i ≤ n ∧ ∃ q, Reach E n p q ∧ s(p i,q n) ∈ E

theorem early_touch (hp : Path V E n p) (hl : Longest V E n)
    (hd : 3 ≤ (nbr V E (p n)).card) : ∃ i, i+2 ≤ n ∧ Touch E n p i := by
  have hn : ¬ nbr V E (p n) ⊆ {p (n-1), p n} := by
    intro h
    have hc := (Finset.card_le_card h).trans Finset.card_le_two
    omega
  obtain ⟨z, hz, hmiss⟩ := Finset.not_subset.mp hn
  obtain ⟨i, hi, rfl⟩ := mem_verts.mp (trapped hl hp hz)
  have h₁ : i ≠ n-1 := fun he => hmiss (by simp [he])
  have h₂ : i ≠ n := fun he => hmiss (by simp [he])
  exact ⟨i, by omega, hi, p, .base, edge_symm (mem_nbr.mp hz).2⟩

theorem Reach.prefix_fixed (hr : Reach E n p q) (hm : ∀ i < j, ¬ Touch E n p i) :
    ∀ i ≤ j, q i = p i := by
  induction hr with
  | base => exact fun _ _ => rfl
  | @step q k hr hk ha ih =>
    have hle : j ≤ k := by
      by_contra! hlt
      exact hm k hlt ⟨hk.le, q, hr, by rwa [← ih k hlt.le]⟩
    intro i hi
    exact (turn_before (hi.trans hle)).trans (ih i hi)

/-- A suffix of a reachable path can be closed into a cycle of length at least
three. Every other reachable end has its occurrence on that suffix. -/
theorem suffix_witness (hp : Path V E n p) (hl : Longest V E n)
    (hd : 3 ≤ (nbr V E (p n)).card) :
    ∃ j q, j+2 ≤ n ∧ Path V E n q ∧ s(q n,q j) ∈ E ∧
      ∀ v ∈ ends V E n p, ∃ i, j ≤ i ∧ i ≤ n ∧ q i = v := by
  classical
  obtain ⟨i, hi, ht⟩ := early_touch hp hl hd
  have hex : ∃ i, Touch E n p i := ⟨i, ht⟩
  let j := Nat.find hex
  have short : j+2 ≤ n := by have : j ≤ i := Nat.find_min' hex ht; omega
  have hm : ∀ k < j, ¬ Touch E n p k := fun _ hk => Nat.find_min hex hk
  obtain ⟨_, q, hr, ha⟩ := Nat.find_spec hex
  have hc : s(q n,q j) ∈ E := edge_symm (by rw [hr.prefix_fixed hm j le_rfl]; exact ha)
  refine ⟨j, q, short, hr.valid hp, hc, ?_⟩
  intro v hv
  obtain ⟨_, r, hrr, rfl⟩ := mem_ends.mp hv
  have hv' : r n ∈ verts n q := by
    rw [hr.verts_eq, ← hrr.verts_eq]
    exact mem_verts.mpr ⟨n, le_rfl, rfl⟩
  obtain ⟨k, hk, he⟩ := mem_verts.mp hv'
  refine ⟨k, ?_, hk, he⟩
  by_contra! hlt
  have eq : r k = r n := (hrr.prefix_fixed hm k hlt.le).trans ((hr.prefix_fixed hm k hlt.le).symm.trans he)
  have := (hrr.valid hp).simple hk le_rfl eq
  omega

end EG184.PR
