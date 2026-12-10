import Submission.WordDefs

namespace ESCount

/-- Installing the next block and label extends the body without changing its prefix. -/
private theorem scan_body_succ {V : Type*} (n : ℕ) (a : ℕ → V) (B : ℕ → List V)
    (r : List V) (y : V) :
    body (Function.update a (n+1) y) (Function.update B (n+1) r) (orig (n+1)) =
      (body a B (orig n) ++ r) ++ [y] := by
  have hprefix : body (Function.update a (n+1) y) (Function.update B (n+1) r) (orig n) =
      body a B (orig n) := by
    apply List.flatMap_congr
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
    have hib := (List.mem_range'_1.mp hi).2
    have hne : i ≠ n+1 := by omega
    simp [Function.update_of_ne hne]
  have hsteps : orig (n+1) = orig n ++ [(n+1,n+1)] := by
    simp [orig, List.range'_1_concat, Nat.add_comm]
  calc
    _ = body (Function.update a (n+1) y) (Function.update B (n+1) r) (orig n) ++ (r ++ [y]) := by
      rw [hsteps]
      simp [body]
    _ = _ := by rw [hprefix, List.append_assoc]

/-- After reading `pre`, roles `1` through `n` are filled. The pending block `r`
consists of skips for role `n+1`, or of arbitrary symbols if that role is `k`. -/
private theorem scan_prefix {V : Type*} (G : SimpleGraph V) (p : ℕ → ℕ) (k : ℕ)
    (hk : 0 < k) (hp : ∀ i, 0 < i → i ≤ k → p i < i) (x : V) (pre : List V) :
    ∃ (n : ℕ) (a : ℕ → V) (B : ℕ → List V) (r : List V),
      n < k ∧ a 0 = x ∧ pre = body a B (orig n) ++ r ∧
      (∀ i, 0 < i → i ≤ n → G.Adj (a (p i)) (a i) ∧ ∀ z ∈ B i, ¬ G.Adj (a (p i)) z) ∧
      (n+1 < k → ∀ z ∈ r, ¬ G.Adj (a (p (n+1))) z) := by
  classical
  induction pre using List.reverseRecOn with
  | nil =>
    exact ⟨0, fun _ => x, fun _ => [], [], hk, rfl, rfl, by intro i hi hle; omega, by simp⟩
  | append_singleton pre y ih =>
    obtain ⟨n, a, B, r, hn, hx, hw, hdone, hr⟩ := ih
    by_cases h : n+1 < k ∧ G.Adj (a (p (n+1))) y
    · refine ⟨n+1, Function.update a (n+1) y, Function.update B (n+1) r, [],
        h.1, ?_, ?_, ?_, by simp⟩
      · simpa using hx
      · rw [List.append_nil, scan_body_succ, ← hw]
      · intro i hi hin
        have hpi : p i ≠ n+1 := ((hp i hi (hin.trans h.1.le)).trans_le hin).ne
        simp only [Function.update_of_ne hpi]
        rcases lt_or_eq_of_le hin with hlt | rfl
        · simpa only [Function.update_of_ne hlt.ne] using hdone i hi (Nat.le_of_lt_succ hlt)
        · simpa only [Function.update_self] using And.intro h.2 (hr h.1)
    · refine ⟨n, a, B, r ++ [y], hn, hx, ?_, hdone, ?_⟩
      · rw [hw, List.append_assoc]
      · intro hnk z hz
        rcases List.mem_append.mp hz with hzr | hzy
        · exact hr hnk z hzr
        · obtain rfl := List.mem_singleton.mp hzy
          exact fun hy => h ⟨hnk, hy⟩

/-- Greedily scan the prefix, then place the mark at the first unfilled role. -/
theorem stopped_scan {V : Type*} (G : SimpleGraph V) (p : ℕ → ℕ) (k : ℕ) (hk : 0 < k)
    (hp : ∀ i, 0 < i → i ≤ k → p i < i) (x f : V) (pre : List V) :
    ∃ (j : ℕ) (a : ℕ → V) (B : ℕ → List V), 0 < j ∧ j ≤ k ∧ a 0 = x ∧ a j = f ∧
      pre ++ [f] = body a B (orig j) ∧ (∀ i, 0 < i → i < j → G.Adj (a (p i)) (a i)) ∧
      (j < k → ∀ i, 0 < i → i ≤ j → ∀ z ∈ B i, ¬ G.Adj (a (p i)) z) := by
  obtain ⟨n, a, B, r, hn, hx, hw, hdone, hr⟩ := scan_prefix G p k hk hp x pre
  refine ⟨n+1, Function.update a (n+1) f, Function.update B (n+1) r, Nat.succ_pos _,
    Nat.succ_le_of_lt hn, ?_, by simp, ?_, ?_, ?_⟩
  · simpa using hx
  · rw [scan_body_succ, ← hw]
  · intro i hi hij
    have hpi := hp i hi (by omega)
    simpa only [Function.update_of_ne hij.ne, Function.update_of_ne (hpi.trans hij).ne] using
      (hdone i hi (Nat.le_of_lt_succ hij)).1
  · intro hj i hi hij
    have hpi : p i ≠ n+1 := ((hp i hi (hij.trans hj.le)).trans_le hij).ne
    simp only [Function.update_of_ne hpi]
    rcases lt_or_eq_of_le hij with hlt | rfl
    · simpa only [Function.update_of_ne hlt.ne] using (hdone i hi (Nat.le_of_lt_succ hlt)).2
    · simpa only [Function.update_self] using hr hj

end ESCount
