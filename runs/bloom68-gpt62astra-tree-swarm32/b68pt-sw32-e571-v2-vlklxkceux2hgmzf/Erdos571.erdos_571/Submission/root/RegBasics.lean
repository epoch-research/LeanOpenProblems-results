import FormalConjecturesUtil

/-! # Basic reductions used in extraction of almost regular subgraphs -/

open Finset SimpleGraph

namespace Erdos571.Regularization

private lemma sum_cutIndicator {V : Type*} [Fintype V] [DecidableEq V] {a b : V} (hab : a ≠ b) :
    2 * ∑ c : V → Bool, (if c a ≠ c b then 1 else 0 : ℕ) = Fintype.card (V → Bool) := by
  classical
  let flip (c : V → Bool) (v : V) := if v = a then !(c v) else c v
  have hinv : Function.Involutive flip := by
    intro c; funext v; by_cases h : v = a <;> simp [flip, h]
  let e := hinv.toPerm flip
  let cut (c : V → Bool) := (if c a ≠ c b then 1 else 0 : ℕ)
  have heq : ∑ c, cut c = ∑ c, cut (e c) := (Equiv.sum_comp e cut).symm
  have hsum (c : V → Bool) : cut c + cut (e c) = 1 := by
    change (if c a ≠ c b then _ else _) + (if flip c a ≠ flip c b then _ else _) = _
    simp only [flip, if_pos rfl, if_neg hab.symm]; cases c a <;> cases c b <;> decide
  change 2 * (∑ c, cut c) = _
  rw [two_mul]
  conv_lhs => rhs; rw [heq]
  rw [← Finset.sum_add_distrib]
  simp [hsum]

open Classical in
theorem exists_cut_half {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V, (G.between (s : Set V) (s : Set V)ᶜ).IsBipartite ∧
      #G.edgeFinset ≤ 2 * #(G.between (s : Set V) (s : Set V)ᶜ).edgeFinset := by
  classical
  let part (c : V → Bool) := Finset.univ.filter (fun v => c v = true)
  let cut (c : V → Bool) := G.between (part c : Set V) (part c : Set V)ᶜ
  let count (c : V → Bool) (e : Sym2 V) := (if e ∈ (cut c).edgeFinset then 1 else 0 : ℕ)
  have hcount (c : V → Bool) : ∑ e ∈ G.edgeFinset, count c e = #(cut c).edgeFinset := by
    simp only [count, Finset.sum_boole, Nat.cast_id]
    congr 1; ext e; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => (edgeFinset_subset_edgeFinset (G₁ := cut c) (G₂ := G)).mpr between_le h
  have hcol (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      2 * ∑ c, count c e = Fintype.card (V → Bool) := by
    obtain ⟨v,w⟩ := e
    have hvw : G.Adj v w := by simpa using he
    convert sum_cutIndicator hvw.ne using 2
    apply Finset.sum_congr rfl; intro c _
    simp only [count, cut, mem_edgeFinset, mem_edgeSet, between_adj, hvw, true_and,
      Set.mem_compl_iff, Finset.mem_coe, part, Finset.mem_filter_univ]
    cases c v <;> cases c w <;> decide
  have htotal : 2 * (∑ c, #(cut c).edgeFinset) = #G.edgeFinset * Fintype.card (V → Bool) := by
    simp_rw [← hcount]
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  by_contra! h
  have hlt (c : V → Bool) := h (part c) (between_isBipartite disjoint_compl_right)
  have hbad : ∑ c, 2 * #(cut c).edgeFinset < ∑ _c : V → Bool, #G.edgeFinset :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hlt c)
  rw [← Finset.mul_sum, htotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbad
  simp [Nat.mul_comm] at hbad

open scoped Classical
private lemma card_induce_erase_add_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (s : Finset V) (x : s) :
    (G.induce (↑(s.erase x.val) : Set V)).edgeFinset.card +
      (G.induce (s : Set V)).degree x = (G.induce (s : Set V)).edgeFinset.card := by
  classical
  let e : ((G.induce (s : Set V)).induce (({x} : Set s)ᶜ)) ≃g
      (G.induce (↑(s.erase x.val) : Set V)) :=
    { toFun := fun y => ⟨y.val.val, Finset.mem_erase.mpr
        ⟨Subtype.coe_ne_coe.mpr (Set.notMem_singleton_iff.mp y.property), y.val.property⟩⟩
      invFun := fun z => ⟨⟨z.val, (Finset.mem_erase.mp z.property).2⟩,
        Set.notMem_singleton_iff.mpr (Subtype.coe_ne_coe.mp (Finset.mem_erase.mp z.property).1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := .rfl }
  rw [← e.card_edgeFinset_eq, card_edgeFinset_induce_compl_singleton,
      card_edgeFinset_deleteIncidenceSet]
  exact Nat.sub_add_cancel ((G.induce (s : Set V)).degree_le_card_edgeFinset x)

lemma exists_nonempty_induce_all_degree_gt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (δ : ℝ) (hd : δ * Fintype.card V < G.edgeFinset.card) :
    ∃ s : Finset V, s.Nonempty ∧ ∀ x : s, δ < ((G.induce (s : Set V)).degree x : ℝ) := by
  classical
  let Good (s : Finset V) := δ * s.card < ((G.induce (s : Set V)).edgeFinset.card : ℝ)
  have huniv : Good Finset.univ := by
    dsimp [Good]
    rw [← card_filter_edgeFinset_toFinset_subset]
    simpa using hd
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Good) Finset.card
    ⟨Finset.univ, by simpa using huniv⟩
  have hgood : Good s := by simpa using hs
  have hne : s.Nonempty := by
    by_contra! he
    subst s
    dsimp [Good] at hgood
    rw [← card_filter_edgeFinset_toFinset_subset] at hgood
    simp at hgood
  refine ⟨s, hne, ?_⟩
  intro x
  by_contra! hx
  have hc : ((s.erase x.val).card : ℝ) + 1 = s.card :=
    by exact_mod_cast (Finset.card_erase_add_one x.property)
  have he : (((G.induce (↑(s.erase x.val) : Set V)).edgeFinset.card : ℝ) +
      (G.induce (s : Set V)).degree x) = (G.induce (s : Set V)).edgeFinset.card :=
    by exact_mod_cast card_induce_erase_add_degree G s x
  have hg' : Good (s.erase x.val) := by
    dsimp [Good] at hgood ⊢
    rw [← hc, mul_add, mul_one, ← he] at hgood
    linarith
  have ht := hmin (s.erase x.val) (by simpa using hg')
  exact (Finset.card_erase_lt_of_mem x.property).not_ge ht

theorem exists_finset_degree_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 0 < k) :
    ∃ S : Finset V, #S ≤ k ∧ ∀ x, x ∉ S →
      (G.degree x : ℝ) ≤ 2 * (#G.edgeFinset : ℝ) / k := by
  classical
  let d : ℝ := 2 * (#G.edgeFinset : ℝ) / k
  let S := Finset.univ.filter (fun x : V => d < G.degree x)
  have hS (x : V) : x ∈ S ↔ d < G.degree x := by simp [S]
  refine ⟨S, ?_, fun x hx => le_of_not_gt (mt (hS x).mpr hx)⟩
  by_cases hSne : S.Nonempty
  · have hlt := Finset.sum_lt_sum_of_nonempty hSne (fun x hx => (hS x).mp hx)
    have hle : ∑ x ∈ S, (G.degree x : ℝ) ≤ ∑ x, (G.degree x : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => by positivity)
    have hdeg : ∑ x, (G.degree x : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hb := hlt.trans_le (hle.trans_eq hdeg)
    rw [Finset.sum_const, nsmul_eq_mul] at hb
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    dsimp [d] at hb
    rw [← mul_div_assoc, div_lt_iff₀ hk'] at hb
    by_contra! hSk
    have h' : (k:ℝ) ≤ #S := by exact_mod_cast hSk.le
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (Nat.cast_nonneg (α := ℝ) #G.edgeFinset)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hSne]

end Erdos571.Regularization
