import Submission.Frame

/-! # Goodness of anchored subdivisions

A subdivided edge of positive interior length contains a vertex private to its chain.
With no interiors, the chain edges are just the original edges embedded by `Frame.old`.
-/

namespace Erdos571.Frame
open Function

variable {R U E : Type} {P : Frame R U E} {l : ℕ}

private theorem old_inj : Injective (old (R := R) (U := U) E l) :=
  Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inl_injective⟩

private theorem old_ne_anchor (v : R ⊕ U) (b : Bool) :
    old E l v ≠ .inl (.inl b) := by cases v <;> simp [old]

private theorem old_ne_interior (v : R ⊕ U) (e : E) (j : Fin l) :
    old E l v ≠ .inr (.inr (e, j)) := by cases v <;> simp [old]

private theorem old_isRight (v : R ⊕ U) : (old E l v).isRight = v.isRight := by
  cases v <;> rfl

private theorem pos_cases (i : Fin (l + 2)) :
    i = 0 ∨ (∃ j : Fin l, i = j.castSucc.succ) ∨ i = Fin.last (l + 1) := by
  refine Fin.cases (Or.inl rfl) (fun k ↦ ?_) i
  refine Fin.lastCases (Or.inr (Or.inr rfl)) (fun j ↦ Or.inr (Or.inl ⟨j, rfl⟩)) k

private theorem chain_ne_anchor (e : E) (i : Fin (l + 2)) (b : Bool) :
    P.chain l e i ≠ .inl (.inl b) := by
  rcases pos_cases i with rfl | ⟨j, rfl⟩ | rfl <;> simp [chain, old_ne_anchor]

private theorem interior_owner {e f : E} {i : Fin (l + 2)} {j : Fin l}
    (h : P.chain l e i = .inr (.inr (f, j))) : e = f := by
  rcases pos_cases i with rfl | ⟨k, rfl⟩ | rfl
  · simp [chain, old_ne_interior] at h
  · simp only [chain, stretched_inner, Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.1
  · simp [chain, old_ne_interior] at h

private theorem chain_inj (hP : P.Good) (e : E) : Injective (P.chain l e) := by
  have notMem (v : R ⊕ U) : old E l v ∉ Set.range (fun j : Fin l ↦
      (Sum.inr (.inr (e, j)) : NewR R ⊕ NewU U E l)) := by
    rintro ⟨j, hj⟩
    exact old_ne_interior v e j hj.symm
  have hne : old E l (P.src e) ≠ old E l (P.dst e) := old_inj.ne (hP.loopless e)
  rw [chain, stretched, Fin.cons_injective_iff, Fin.snoc_injective_iff, Fin.range_snoc]
  refine ⟨?_, ?_, notMem _⟩
  · exact fun h ↦ (Set.mem_insert_iff.mp h).elim hne (notMem _)
  · intro i j h
    simpa using h

private theorem segment_has_interior (hl : 0 < l) (e : E) (i : Fin (l + 1)) :
    ∃ j : Fin l, Sum.inr (.inr (e, j)) ∈ s(P.chain l e i.castSucc, P.chain l e i.succ) := by
  cases i using Fin.cases with
  | zero =>
    refine ⟨⟨0, hl⟩, Sym2.mem_iff.mpr (Or.inr ?_)⟩
    change _ = P.chain l e (⟨0, hl⟩ : Fin l).castSucc.succ
    simp only [chain, stretched_inner]
  | succ j =>
    refine ⟨j, Sym2.mem_iff.mpr (Or.inl ?_)⟩
    simp [Fin.castSucc_succ, chain]

private theorem chain_edges_inj (hP : P.Good) {e f : E} {i j : Fin (l + 1)}
    (h : s(P.chain l e i.castSucc, P.chain l e i.succ) =
         s(P.chain l f j.castSucc, P.chain l f j.succ)) : (e, i) = (f, j) := by
  have hef : e = f := by
    cases l with
    | zero =>
      obtain rfl := Fin.eq_zero i
      obtain rfl := Fin.eq_zero j
      apply hP.simple
      exact Sym2.map.injective (old_inj (E := E) (l := 0)) h
    | succ n =>
      obtain ⟨k, hk⟩ := segment_has_interior (P := P) (Nat.succ_pos n) e i
      rw [h] at hk
      rcases Sym2.mem_iff.mp hk with ha | hb
      · exact (interior_owner ha.symm).symm
      · exact (interior_owner hb.symm).symm
  subst f
  have hij : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) :=
    Sym2.map.injective (chain_inj hP e) h
  rcases Sym2.eq_iff.mp hij with ⟨hc, _⟩ | ⟨hc, hs⟩
  · exact congrArg (Prod.mk e) ((Fin.castSucc_injective _) hc)
  · have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
    rw [hc, hs] at hlt
    exact (not_lt_of_ge Fin.castSucc_lt_succ.le hlt).elim

private theorem subdiv_simple (hP : P.Good) :
    Injective (fun a ↦ s((P.subdiv l).src a, (P.subdiv l).dst a)) := by
  have disj (u : U) (e : E) (i : Fin (l + 1)) :
      s((P.subdiv l).src (.inl u), (P.subdiv l).dst (.inl u)) ≠
      s(P.chain l e i.castSucc, P.chain l e i.succ) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨ha, _⟩ <;> exact chain_ne_anchor e _ _ ha.symm
  rintro (u | ⟨e, i⟩) (v | ⟨f, j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_, hd⟩ | ⟨hs, _⟩
    · exact congrArg Sum.inl (Sum.inl.inj (Sum.inr.inj hd))
    · cases hs
  · exact (disj u f j h).elim
  · exact (disj v e i h.symm).elim
  · exact congrArg Sum.inr (chain_edges_inj hP h)

private theorem subdiv_nonroot_edge (hP : P.Good) (a : NewE U E l) :
    ((P.subdiv l).src a).isRight ∨ ((P.subdiv l).dst a).isRight := by
  rcases a with u | ⟨e, i⟩
  · exact Or.inr rfl
  · change (P.chain l e i.castSucc).isRight ∨ (P.chain l e i.succ).isRight
    cases l with
    | zero =>
      obtain rfl := Fin.eq_zero i
      change (old E 0 (P.src e)).isRight ∨ (old E 0 (P.dst e)).isRight
      simpa only [old_isRight] using hP.nonroot_edge e
    | succ n =>
      obtain ⟨k, hk⟩ := segment_has_interior (P := P) (Nat.succ_pos n) e i
      rcases Sym2.mem_iff.mp hk with ha | hb
      · left; rw [← ha]; rfl
      · right; rw [← hb]; rfl

private theorem subdiv_noiso (hP : P.Good) (v : NewR R ⊕ NewU U E l) :
    ∃ a, (P.subdiv l).src a = v ∨ (P.subdiv l).dst a = v := by
  rcases v with (b | r) | (u | ⟨e, j⟩)
  · obtain ⟨u, rfl⟩ := hP.both b
    exact ⟨.inl u, Or.inl rfl⟩
  · obtain ⟨e, he | he⟩ := hP.noiso (.inl r)
    · refine ⟨.inr (e, 0), Or.inl ?_⟩
      change P.chain l e 0 = _
      simp [chain, he, old]
    · refine ⟨.inr (e, Fin.last l), Or.inr ?_⟩
      change P.chain l e (Fin.last (l + 1)) = _
      simp [chain, he, old]
  · exact ⟨.inl u, Or.inr rfl⟩
  · refine ⟨.inr (e, j.castSucc), Or.inr ?_⟩
    simp only [subdiv, chain, stretched_inner]

private theorem side_old (v : R ⊕ U) :
    (P.subdiv l).side (old E l v) = endpointColor l (P.side v) := by cases v <;> rfl

private theorem succ_mod_two (n : ℕ) : (n + 1) % 2 = 1 ↔ n % 2 = 0 := by omega

/-- Vertex colors alternate starting at the color assigned to the embedded source. -/
private theorem chain_color (hP : P.Good) (e : E) (i : Fin (l + 2)) :
    (P.subdiv l).side (P.chain l e i) =
      (endpointColor l (P.side (P.src e)) ^^ decide (i.val % 2 = 1)) := by
  rcases pos_cases i with rfl | ⟨j, rfl⟩ | rfl
  · simp [chain, side_old]
  · simp only [chain, stretched_inner, subdiv, Fin.val_succ, Fin.val_castSucc, succ_mod_two]
  · simp only [chain, stretched_last, side_old, Fin.val_last, succ_mod_two]
    by_cases hl : l % 2 = 0
    · simpa [endpointColor, hl] using Bool.eq_not_of_ne (hP.proper e).symm
    · simp [endpointColor, hl]

private theorem subdiv_proper (hP : P.Good) (a : NewE U E l) :
    (P.subdiv l).side ((P.subdiv l).src a) ≠ (P.subdiv l).side ((P.subdiv l).dst a) := by
  rcases a with u | ⟨e, i⟩
  · exact Bool.not_ne_self _
  · change (P.subdiv l).side (P.chain l e i.castSucc) ≠ (P.subdiv l).side (P.chain l e i.succ)
    rw [chain_color hP, chain_color hP]
    simp only [Fin.val_castSucc, Fin.val_succ, succ_mod_two, ne_eq, Bool.xor_right_inj]
    by_cases hi : i.val % 2 = 0
    · simp [hi]
    · have hi' : i.val % 2 = 1 := by omega
      simp [hi']

private theorem subdiv_both (hP : P.Good) : Surjective (fun u ↦ (P.subdiv l).side (.inr u)) := by
  intro b
  by_cases hl : l % 2 = 0
  · obtain ⟨u, hu⟩ := hP.both b
    exact ⟨.inl u, by simpa [subdiv, endpointColor, hl] using hu⟩
  · obtain ⟨u, _⟩ := hP.both false
    cases b with
    | false => exact ⟨.inl u, by simp [subdiv, endpointColor, hl]⟩
    | true =>
      obtain ⟨e, _⟩ := hP.noiso (.inr u)
      exact ⟨.inr (e, ⟨0, by omega⟩), by simp [subdiv, endpointColor, hl]⟩

private theorem subdiv_conn (hP : P.Good) (c : NewR R ⊕ NewU U E l → Bool)
    (hc : ∀ a, c ((P.subdiv l).src a) = c ((P.subdiv l).dst a)) (x y) : c x = c y := by
  have along (e : E) (i : Fin (l + 2)) : c (P.chain l e i) = c (old E l (P.src e)) := by
    induction i using Fin.induction with
    | zero => simp [chain]
    | succ i ih => exact (hc (.inr (e, i))).symm.trans ih
  have onOld := hP.conn (fun v ↦ c (old E l v)) (fun e ↦ by
    simpa only [chain, stretched_last] using (along e (Fin.last (l + 1))).symm)
  have reachesOld (z : NewR R ⊕ NewU U E l) : ∃ v, c z = c (old E l v) := by
    rcases z with (b | r) | (u | ⟨e, j⟩)
    · obtain ⟨u, rfl⟩ := hP.both b
      exact ⟨.inr u, hc (.inl u)⟩
    · exact ⟨.inl r, rfl⟩
    · exact ⟨.inr u, rfl⟩
    · exact ⟨P.src e, by simpa only [chain, stretched_inner] using along e j.castSucc.succ⟩
  obtain ⟨v, hv⟩ := reachesOld x
  obtain ⟨w, hw⟩ := reachesOld y
  exact hv.trans ((onOld v w).trans hw.symm)

/-- Anchored subdivision with any number of interior vertices preserves goodness. -/
theorem Good.subdiv (hP : P.Good) (l : ℕ) : (P.subdiv l).Good where
  loopless a ha := subdiv_proper hP a (congrArg (P.subdiv l).side ha)
  simple := subdiv_simple hP
  nonroot_edge := subdiv_nonroot_edge hP
  noiso := subdiv_noiso hP
  roots := ⟨.inl false⟩
  proper := subdiv_proper hP
  both := subdiv_both hP
  conn := subdiv_conn hP

end Erdos571.Frame
