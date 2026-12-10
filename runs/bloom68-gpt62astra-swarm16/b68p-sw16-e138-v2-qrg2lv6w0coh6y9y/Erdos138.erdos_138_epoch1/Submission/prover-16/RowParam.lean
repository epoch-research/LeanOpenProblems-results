import FormalConjecturesUtil

/-! # Finite arithmetic progression parametrization of a color row -/

namespace Erdos138.RowParam

/-- A fiber described by one residue and a quotient interval is a progression of step `q`,
indexed by its actual cardinality (including when the fiber is empty). -/
theorem row_equiv {α : Type*} [DecidableEq α] {k q : ℕ} (f : Fin k → α) (hq : 0 < q)
    (hrows : ∀ z : α, ∃ j lo hi : ℕ, ∀ t : Fin k,
      f t = z ↔ t.val % q = j ∧ lo ≤ t.val / q ∧ t.val / q < hi) (z : α) :
    let R := Finset.univ.filter (fun t : Fin k => f t = z)
    ∃ (pos : Fin R.card ≃ ↥R) (b : ℕ), ∀ u, (pos u).val.val = b + q * u.val := by
  intro R
  obtain ⟨j, lo, hi, h⟩ := hrows z
  have mem_iff (t : Fin k) : t ∈ R ↔ t.val % q = j ∧ lo ≤ t.val / q ∧ t.val / q < hi := by
    simpa [R] using h t
  by_cases hR : R.Nonempty
  · let M := R.max' hR
    obtain ⟨hmod, hlo, hhi⟩ := (mem_iff M).mp (R.max'_mem hR)
    have hj : j < q := hmod ▸ Nat.mod_lt M.val hq
    have hM : j + q * (M.val / q) = M.val := hmod ▸ Nat.mod_add_div M.val q
    -- The last quotient actually attained, rather than `hi`, incorporates the cutoff at `k`.
    let n := M.val / q + 1 - lo
    have bound (u : Fin n) : lo + u.val ≤ M.val / q := by
      have hu := u.isLt
      dsimp only [n] at hu
      omega
    let t (u : Fin n) : Fin k := ⟨j + q * (lo + u.val), by
      calc j + q * (lo + u.val) ≤ j + q * (M.val / q) :=
             Nat.add_le_add_left (Nat.mul_le_mul_left _ (bound u)) _
           _ = M.val := hM
           _ < k := M.isLt⟩
    have tdiv (u : Fin n) : (t u).val / q = lo + u.val := by
      exact (Nat.add_mul_div_left j _ hq).trans (by rw [Nat.div_eq_of_lt hj, Nat.zero_add])
    have tmem (u : Fin n) : t u ∈ R := by
      apply (mem_iff _).mpr
      rw [tdiv]
      exact ⟨(Nat.add_mul_mod_self_left j q _).trans (Nat.mod_eq_of_lt hj),
        Nat.le_add_right _ _, (bound u).trans_lt hhi⟩
    let idx (r : ↥R) : Fin n := ⟨r.val.val / q - lo, by
      have hr : r.val.val ≤ M.val := R.le_max' _ r.property
      have hd : r.val.val / q ≤ M.val / q := Nat.div_le_div_right hr
      dsimp only [n]
      omega⟩
    let e : Fin n ≃ ↥R := {
      toFun := fun u => ⟨t u, tmem u⟩
      invFun := idx
      left_inv := by
        intro u
        apply Fin.ext
        change (t u).val / q - lo = u.val
        rw [tdiv, Nat.add_sub_cancel_left]
      right_inv := by
        intro r
        apply Subtype.ext
        apply Fin.ext
        change j + q * (lo + (r.val.val / q - lo)) = r.val.val
        obtain ⟨hrmod, hrlo, _⟩ := (mem_iff r.val).mp r.property
        rw [Nat.add_sub_of_le hrlo, ← hrmod, Nat.mod_add_div] }
    have hc : R.card = n := by simpa using (Fintype.card_congr e).symm
    refine ⟨(finCongr hc).trans e, j + q * lo, ?_⟩
    intro u
    change j + q * (lo + u.val) = j + q * lo + q * u.val
    rw [Nat.mul_add, Nat.add_assoc]
  · refine ⟨(R.orderIsoOfFin rfl).toEquiv, 0, fun u => False.elim ?_⟩
    exact hR (Finset.card_pos.mp ((Nat.zero_le u.val).trans_lt u.isLt))

end Erdos138.RowParam
