import Submission.Bound

namespace HN

/-- If exactness fails, some nonempty induced subgraph lets us always take
another step, avoiding both loops and the vertex we came from. -/
private theorem core_of_not_exact (R : C → C → Prop) (hs : ∀ i j, R i j → R j i)
    (h : ¬ Exact R) :
    ∃ s : Finset C, s.Nonempty ∧ ∀ i ∈ s, ∀ j : C, ∃ k ∈ s, k ≠ i ∧ k ≠ j ∧ R i k := by
  by_contra! leaf
  apply h
  intro w hw
  suffices ∀ s : Finset C, ∃ p : C → ℤ, ∀ i ∈ s, ∀ j ∈ s, R i j → w i j = p j - p i by
    simpa using this Finset.univ
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he | hne
    · exact ⟨0, by simp [he]⟩
    obtain ⟨v, hv, u, hu⟩ := leaf s hne
    obtain ⟨p, hp⟩ := ih (s.erase v) (Finset.erase_ssubset hv)
    -- The only possible non-loop edge out of v goes to u.
    let q := Function.update p v (p u - w v u)
    have out (j : C) (hj : j ∈ s) (hvj : R v j) : w v j = q j - q v := by
      by_cases hjv : j = v
      · subst j
        have := hw v v
        omega
      have hju : j = u := by
        by_contra hju
        exact hu j hj hjv hju hvj
      subst j
      simp [q, hjv]
    refine ⟨q, fun i hi j hj hij => ?_⟩
    by_cases hiv : i = v
    · subst i
      exact out j hj hij
    by_cases hjv : j = v
    · subst j
      rw [hw i v, out i hi (hs i v hij), neg_sub]
    simpa [q, hiv, hjv] using hp i (Finset.mem_erase.mpr ⟨hiv, hi⟩) j
      (Finset.mem_erase.mpr ⟨hjv, hj⟩) hij

private theorem perm_prefix (l : List C) (hl : l.Nodup) (hn : l.length ≤ 5) :
    ∃ f : Equiv.Perm C, ∀ i : Fin l.length, f (Fin.castLE hn i) = l.get i :=
  Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hn) hl.injective_get

theorem cycle_of_not_exact (R : C → C → Prop) (hs : ∀ i j, R i j → R j i) (h : ¬ Exact R) :
    ∃ f : Equiv.Perm C, R (f 0) (f 1) ∧ R (f 1) (f 2) ∧
       (R (f 2) (f 0) ∨ (R (f 2) (f 3) ∧ (R (f 3) (f 0) ∨ (R (f 3) (f 4) ∧ R (f 4) (f 0))))) := by
  by_contra noCycle
  have tri (a b c : C) (nd : [a, b, c].Nodup) (ab : R a b) (bc : R b c) : ¬ R c a := by
    intro ca
    obtain ⟨f, hf⟩ := perm_prefix [a, b, c] nd (by simp)
    have h0 : f 0 = a := hf 0
    have h1 : f 1 = b := hf 1
    have h2 : f 2 = c := hf 2
    refine noCycle ⟨f, ?_⟩
    rw [h0, h1, h2]
    exact ⟨ab, bc, .inl ca⟩
  have quad (a b c d : C) (nd : [a, b, c, d].Nodup) (ab : R a b) (bc : R b c)
      (cd : R c d) : ¬ R d a := by
    intro da
    obtain ⟨f, hf⟩ := perm_prefix [a, b, c, d] nd (by simp)
    have h0 : f 0 = a := hf 0
    have h1 : f 1 = b := hf 1
    have h2 : f 2 = c := hf 2
    have h3 : f 3 = d := hf 3
    refine noCycle ⟨f, ?_⟩
    rw [h0, h1, h2, h3]
    exact ⟨ab, bc, .inr ⟨cd, .inl da⟩⟩
  -- Follow a non-backtracking walk. Without a triangle or square, the
  -- first five vertices are distinct and the sixth must be the first.
  obtain ⟨s, ⟨a, ha⟩, step⟩ := core_of_not_exact R hs h
  obtain ⟨b, hb, hba, _, ab⟩ := step a ha a
  obtain ⟨c, hc, hcb, hca, bc⟩ := step b hb a
  obtain ⟨d, hd, hdc, hdb, cd⟩ := step c hc b
  have hda : d ≠ a := fun eq => tri a b c (by simp; grind) ab bc (eq ▸ cd)
  obtain ⟨e, he, hed, hec, de⟩ := step d hd c
  have heb : e ≠ b := fun eq => tri b c d (by simp; grind) bc cd (eq ▸ de)
  have hea : e ≠ a := fun eq => quad a b c d (by simp; grind) ab bc cd (eq ▸ de)
  obtain ⟨z, _, hze, hzd, ez⟩ := step e he d
  have hzc : z ≠ c := fun eq => tri c d e (by simp; grind) cd de (eq ▸ ez)
  have hzb : z ≠ b := fun eq => quad b c d e (by simp; grind) bc cd de (eq ▸ ez)
  have hza : z = a := by
    by_contra hza
    have nd : [a, b, c, d, e, z].Nodup := by simp; grind
    have := nd.length_le_card
    simp [C] at this
  subst z
  obtain ⟨f, hf⟩ := perm_prefix [a, b, c, d, e] (by simp; grind) (by simp)
  have h0 : f 0 = a := hf 0
  have h1 : f 1 = b := hf 1
  have h2 : f 2 = c := hf 2
  have h3 : f 3 = d := hf 3
  have h4 : f 4 = e := hf 4
  refine noCycle ⟨f, ?_⟩
  rw [h0, h1, h2, h3, h4]
  exact ⟨ab, bc, .inr ⟨cd, .inr ⟨de, ez⟩⟩⟩

end HN
