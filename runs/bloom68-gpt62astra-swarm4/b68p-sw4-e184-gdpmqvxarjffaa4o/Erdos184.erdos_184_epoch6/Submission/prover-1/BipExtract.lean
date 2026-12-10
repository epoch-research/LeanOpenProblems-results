import FormalConjecturesUtil

/-! # Extracting a cycle from a transition permutation -/

namespace EG184

open scoped Classical

variable {I V : Type*}

/-- At a shortest positive return to the same label, all labels up to but not
including the return are distinct. The minimum is taken over all starting points. -/
private theorem shortest_label_return [Fintype I] [Nonempty I] (a : I → V) (p : Equiv.Perm I) :
    ∃ (m : ℕ) (i : I), a ((p ^ (m + 1)) i) = a i ∧
      ∀ {r s : ℕ}, r ≤ m → s ≤ m → a ((p ^ r) i) = a ((p ^ s) i) → r = s := by
  have hex : ∃ m : ℕ, ∃ i : I, a ((p ^ (m + 1)) i) = a i := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos p).ne'
    change orderOf p = k + 1 at hk
    exact ⟨k, Classical.arbitrary I, by rw [← hk, pow_orderOf_eq_one, Equiv.Perm.one_apply]⟩
  let m := Nat.find hex
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨m, i, hi, ?_⟩
  have sep {r s : ℕ} (hrs : r < s) (hs : s ≤ m) : a ((p ^ r) i) ≠ a ((p ^ s) i) := by
    intro h
    let k := s - (r + 1)
    have hkm : k < m := by dsimp [k]; omega
    have hkr : k + 1 + r = s := by dsimp [k]; omega
    apply Nat.find_min hex hkm
    refine ⟨(p ^ r) i, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, hkr]
    exact h.symm
  intro r s hr hs he
  rcases lt_trichotomy r s with h | h | h
  · exact (sep h hs he).elim
  · exact h
  · exact (sep h hr he.symm).elim

/-- Close the shortest segment by swapping its last point with the predecessor
of its first point. The two swapped targets have the same label. -/
private theorem exists_cycle_swap [Fintype I] [Nonempty I] (a : I → V) (p : Equiv.Perm I) :
    ∃ (S : Finset I) (u v : I), S.Nonempty ∧ (p * Equiv.swap u v).IsCycleOn (S : Set I) ∧
      Set.InjOn a (S : Set I) ∧ a (p u) = a (p v) := by
  obtain ⟨m, i, hreturn, huniq⟩ := shortest_label_return a p
  let x : ℕ → I := fun k => (p ^ k) i
  have hx0 : x 0 = i := rfl
  have hxstep (k : ℕ) : x (k + 1) = p (x k) := by
    simp only [x, pow_succ', Equiv.Perm.mul_apply]
  change ∀ {r s : ℕ}, r ≤ m → s ≤ m → a (x r) = a (x s) → r = s at huniq
  let S := (Finset.range (m + 1)).image x
  have memS {y : I} : y ∈ S ↔ ∃ k ≤ m, x k = y := by
    simp only [S, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  have hiS : i ∈ S := memS.mpr ⟨0, Nat.zero_le _, hx0⟩
  let d := p.symm i
  let q := p * Equiv.swap (x m) d
  have hd : p d = i := p.apply_symm_apply i
  have hlast : q (x m) = i := by
    simpa only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hd
  have hstep {k : ℕ} (hk : k < m) : q (x k) = x (k + 1) := by
    have hne : x k ≠ x m := fun e => hk.ne (huniq hk.le le_rfl (congrArg a e))
    have hnd : x k ≠ d := by
      intro e
      have e' : x (k + 1) = x 0 := by rw [hxstep, e, hd, hx0]
      have := huniq (r := k + 1) (s := 0) hk (Nat.zero_le _) (congrArg a e')
      omega
    simp only [q, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne hnd, hxstep]
  have hpow (k : ℕ) (hk : k ≤ m) : (q ^ k) i = x k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hstep hk]
  have same {y : I} (hy : y ∈ S) : q.SameCycle i y := by
    obtain ⟨k, hk, rfl⟩ := memS.mp hy
    exact ⟨(k : ℤ), by simpa only [zpow_natCast] using hpow k hk⟩
  have closed : Set.MapsTo q (S : Set I) (S : Set I) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := memS.mp hy
    rcases hk.lt_or_eq with h | rfl
    · exact memS.mpr ⟨k + 1, h, (hstep h).symm⟩
    · exact hlast ▸ hiS
  refine ⟨S, x m, d, ⟨i, hiS⟩, ?_, ?_, ?_⟩
  · exact ⟨(S.finite_toSet.injOn_iff_bijOn_of_mapsTo closed).mp q.injective.injOn,
      fun _ hy _ hz => (same hy).symm.trans (same hz)⟩
  · intro y hy z hz he
    obtain ⟨r, hr, rfl⟩ := memS.mp hy
    obtain ⟨s, hs, rfl⟩ := memS.mp hz
    exact congrArg x (huniq hr hs he)
  · rw [← hxstep, hd]
    exact hreturn

/-- Swapping two values of `c` adds at most one index with `c i < a i`.
At the index receiving the larger value, every new descent was already a descent. -/
private theorem swap_descent_bound [Fintype I] [LinearOrder V] (a c : I → V) (u v : I) :
    (Finset.univ.filter (fun i => c (Equiv.swap u v i) < a i)).card ≤
      (Finset.univ.filter (fun i => c i < a i)).card + 1 := by
  let D := Finset.univ.filter (fun i => c i < a i)
  have bound (x y : I) (hxy : c x ≤ c y) :
      (Finset.univ.filter (fun i => c (Equiv.swap x y i) < a i)).card ≤ D.card + 1 := by
    refine (Finset.card_le_card (t := insert y D) ?_).trans (Finset.card_insert_le y D)
    intro j hj
    by_cases hjy : j = y
    · exact Finset.mem_insert.mpr (Or.inl hjy)
    · have hnew := (Finset.mem_filter.mp hj).2
      refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      by_cases hjx : j = x
      · subst j
        exact lt_of_le_of_lt hxy (by simpa only [Equiv.swap_apply_left] using hnew)
      · simpa only [Equiv.swap_apply_of_ne_of_ne hjx hjy] using hnew
  rcases le_total (c u) (c v) with h | h
  · exact bound u v h
  · rw [Equiv.swap_comm u v]
    exact bound v u h

/-- Extract a nonempty cycle with distinct source labels while preserving transitions
on the whole index type and increasing the number of descents by at most one. -/
theorem extract_transition [Fintype I] [Nonempty I] [LinearOrder V]
    (a b : I → V) (p : Equiv.Perm I) (hp : ∀ i, a (p i) = b i) :
    ∃ (S : Finset I) (q : Equiv.Perm I), S.Nonempty ∧ q.IsCycleOn (S : Set I) ∧
      Set.InjOn a (S : Set I) ∧ (∀ i, a (q i) = b i) ∧
      (Finset.univ.filter (fun i => b (q i) < a i)).card ≤
        (Finset.univ.filter (fun i => b (p i) < a i)).card + 1 := by
  obtain ⟨S, u, v, hS, hcycle, hinj, he⟩ := exists_cycle_swap a p
  have hb : b u = b v := by simpa only [hp] using he
  refine ⟨S, p * Equiv.swap u v, hS, hcycle, hinj, ?_, ?_⟩
  · intro i
    exact (hp (Equiv.swap u v i)).trans (Equiv.apply_swap_eq_self hb i)
  · exact swap_descent_bound a (fun i => b (p i)) u v

end EG184
