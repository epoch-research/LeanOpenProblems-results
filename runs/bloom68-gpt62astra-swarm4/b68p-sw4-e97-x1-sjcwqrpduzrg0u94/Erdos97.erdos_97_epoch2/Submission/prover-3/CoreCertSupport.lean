import Submission.CoreCertCoverage

/-! # Dense dot products and validated sparse sums -/

namespace E97Core.Cert

private theorem outside_zero {a e : Row} (hne : e ∉ ids a) : jI e a = 0 := by
  have h :
      e ∈ ids (ix (ei e)) ∧ (ei e = 0 ∨ e ∈ ids (iy (ei e))) ∧
      e ∈ ids (ix (ej e)) ∧ (ej e = 0 ∨ e ∈ ids (iy (ej e))) :=
    of_decide_eq_true (blocks_sound _ coverChecks e)
  obtain ⟨hi,hyi,hj,hyj⟩ := h
  have ha : a ≠ ix (ei e) := fun eq ↦ hne (eq ▸ hi)
  have hb : ¬(ei e ≠ 0 ∧ a = iy (ei e)) := fun ⟨hn,eq⟩ ↦ hne (eq ▸ hyi.resolve_left hn)
  have hc : a ≠ ix (ej e) := fun eq ↦ hne (eq ▸ hj)
  have hd : ¬(ej e ≠ 0 ∧ a = iy (ej e)) := fun ⟨hn,eq⟩ ↦ hne (eq ▸ hyj.resolve_left hn)
  simp only [jI, if_neg ha, if_neg hb, if_neg hc, if_neg hd, zero_add]

private def colEntry : Column → Row → ℤ
  | [], _ => 0
  | (r,h)::rs, e => (if r=e then h else 0) + colEntry rs e

private theorem col_sum_aux (b : Row → ℤ) (rs : Column) :
    ∑ e : Row, b e * colEntry rs e = colDot b rs := by
  induction rs with
  | nil => simp [colEntry,colDot]
  | cons hd tl ih =>
    rcases hd with ⟨r, h⟩
    simp [colEntry, colDot, mul_add, Finset.sum_add_distrib, mul_ite, ih]

private theorem entry_value (rs : Column) (e : Row) (f : Row → ℤ)
    (hn : (rs.map Prod.fst).Nodup) (hv : ∀ s ∈ rs, s.2 = f s.1) :
    colEntry rs e = if e ∈ rs.map Prod.fst then f e else 0 := by
  induction rs with
  | nil => simp [colEntry]
  | cons hd tl ih =>
    rcases hd with ⟨r,w⟩
    have h := List.nodup_cons.mp hn
    have hw : w = f r := hv (r,w) (by simp)
    have ht := ih h.2 (fun s hs ↦ hv s (by simp [hs]))
    by_cases he : r = e
    · subst e
      simp only [colEntry, ht, if_neg h.1, if_true, add_zero, List.map_cons,
        List.mem_cons, true_or, hw]
    · by_cases hm : e ∈ tl.map Prod.fst
      · have hm' : e ∈ ((r,w)::tl).map Prod.fst := List.mem_cons_of_mem r hm
        rw [colEntry, if_neg he, zero_add, ht, if_pos hm, if_pos hm']
      · have hm' : e ∉ ((r,w)::tl).map Prod.fst :=
          fun h' ↦ (List.mem_cons.mp h').elim (Ne.symm he) hm
        rw [colEntry, if_neg he, zero_add, ht, if_neg hm, if_neg hm']

/-- A dense dot product with an actual column of `jI` equals the integer sum on the cache. -/
theorem sum_eq_dot (b : Row → ℤ) (a : Row) : ∑ e : Row, b e * jI e a = colDot b (column a) := by
  have h := blocks_sound _ valueChecks a
  change (decide (ids a).Nodup && (column a).all (fun s => decide (s.2 = jI s.1 a))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rw [← col_sum_aux]
  apply Finset.sum_congr rfl
  intro e _
  rw [entry_value _ e (fun r => jI r a) h.1 h.2]
  change b e * jI e a = b e * (if e ∈ ids a then jI e a else 0)
  by_cases he : e ∈ ids a
  · rw [if_pos he]
  · rw [if_neg he, outside_zero he]

end E97Core.Cert
