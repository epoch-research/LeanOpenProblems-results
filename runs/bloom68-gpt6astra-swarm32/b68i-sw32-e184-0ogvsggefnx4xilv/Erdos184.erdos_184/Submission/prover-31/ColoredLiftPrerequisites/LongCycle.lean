import FormalConjecturesUtil

/-! Long-cycle helpers; not the Erdős–Gallai linear bound. -/
namespace SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem exists_isCycle_length_ge_of_degree_ge [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdegree : ∀ v, d ≤ G.degree v) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ d + 1 ≤ c.length := by
  classical
  obtain ⟨u, v, p, hp, hmax⟩ :=
    Walk.exists_isPath_forall_isPath_length_le_length G
  have hsupport (w : V) (hw : G.Adj u w) : w ∈ p.support := by
    by_contra hnot
    have hlong := hmax w v (p.cons hw.symm) (hp.cons hnot)
    simp only [Walk.length_cons] at hlong
    omega
  have hfar : ∃ w, G.Adj u w ∧ d ≤ p.support.idxOf w := by
    by_contra! hnear
    have hcard : (G.neighborFinset u).card ≤ (Finset.Ico 1 d).card := by
      apply Finset.card_le_card_of_injOn p.support.idxOf
      · intro w hw
        have hadj : G.Adj u w := (G.mem_neighborFinset u w).mp hw
        have hpos : 0 < p.support.idxOf w := by
          by_contra! hzero
          have hget := p.getVert_support_idxOf (hsupport w hadj)
          have heq : p.support.idxOf w = 0 := by omega
          rw [heq, Walk.getVert_zero] at hget
          exact hadj.ne hget
        exact Finset.mem_Ico.mpr ⟨hpos, hnear w hadj⟩
      · intro x hx y hy hxy
        exact (List.idxOf_inj (hsupport x ((G.mem_neighborFinset u x).mp hx))).mp hxy
    simp only [G.card_neighborFinset_eq_degree, Nat.card_Ico] at hcard
    have := hdegree u
    omega
  obtain ⟨w, hw, hindex⟩ := hfar
  let q := p.takeUntil w (hsupport w hw)
  let c : G.Walk w w := q.cons hw.symm
  have hlength : c.length = p.support.idxOf w + 1 := by
    simp [c, q, Walk.length_takeUntil]
  refine ⟨w, c, ?_, by omega⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · simpa [c, q] using hp.takeUntil (hsupport w hw)
  · omega

theorem exists_isCycle_length_ge_of_minDegree_ge [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (hdegree : d ≤ G.minDegree) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ d + 1 ≤ c.length :=
  G.exists_isCycle_length_ge_of_degree_ge hd
    (fun v => hdegree.trans (G.minDegree_le_degree v))

open scoped Classical in
theorem exists_induce_minDegree_ge_of_edgeFinset_card_ge [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hedges : d * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ s : Set V, s.Nonempty ∧ d + 1 ≤ (G.induce s).minDegree := by
  classical
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hmin : d + 1 ≤ G.minDegree
    · refine ⟨Set.univ, Set.univ_nonempty, ?_⟩
      have hiso : (G.induce Set.univ).minDegree = G.minDegree :=
        G.induceUnivIso.minDegree_eq
      convert hmin.trans_eq hiso.symm using 1
      congr! 1
    · obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
      have hxdeg : G.degree x ≤ d := by omega
      have hn2 : 2 ≤ Fintype.card V := by
        by_contra! hsmall
        have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hone : Fintype.card V = 1 := by omega
        have hbound := G.card_edgeFinset_le_card_choose_two
        simp only [hone, Nat.choose_eq_zero_of_lt (by omega : 1 < 2)] at hbound
        simp only [hone, Nat.mul_one] at hedges
        omega
      let W := ↥({x}ᶜ : Set V)
      let H : SimpleGraph W := G.induce {x}ᶜ
      have hWcard : Fintype.card W = Fintype.card V - 1 := by
        dsimp only [W]
        rw [Fintype.card_compl_set]
        simp
      have hWpos : 0 < Fintype.card W := by omega
      let : Nonempty W := Fintype.card_pos_iff.mp hWpos
      have hWlt : Fintype.card W < n := by omega
      have hHedges : d * Fintype.card W ≤ H.edgeFinset.card := by
        change d * Fintype.card W ≤ (G.induce {x}ᶜ).edgeFinset.card
        rw [hWcard, G.card_edgeFinset_induce_compl_singleton,
          G.card_edgeFinset_deleteIncidenceSet, Nat.mul_sub_left_distrib, Nat.mul_one]
        exact tsub_le_tsub hedges hxdeg
      obtain ⟨s, hs, hmins⟩ := ih (Fintype.card W) hWlt H hHedges rfl
      let f : H.induce s ↪g G :=
        (Embedding.induce s).trans (Embedding.induce ({x}ᶜ : Set V))
      refine ⟨Set.range f, ?_, ?_⟩
      · obtain ⟨a, ha⟩ := hs
        exact ⟨f ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩
      · have hiso : (H.induce s).minDegree = (G.induce (Set.range f)).minDegree :=
          f.isoInduceRange.minDegree_eq
        convert hmins.trans_eq hiso using 1
        congr! 1

theorem exists_isCycle_length_ge_of_edgeFinset_card_ge [Nonempty V] [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hedges : d * Fintype.card V ≤ G.edgeFinset.card) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ d + 2 ≤ c.length := by
  classical
  obtain ⟨s, hs, hmin⟩ := G.exists_induce_minDegree_ge_of_edgeFinset_card_ge hd hedges
  let : Nonempty s := hs.to_subtype
  obtain ⟨v, c, hc, hlength⟩ :=
    (G.induce s).exists_isCycle_length_ge_of_minDegree_ge (d := d + 1) (by omega) hmin
  let f : G.induce s ↪g G := Embedding.induce s
  refine ⟨v.val, c.map f.toHom, hc.map f.injective, ?_⟩
  change d + 2 ≤ (c.map f.toHom).length
  rw [Walk.length_map]
  omega
end SimpleGraph
