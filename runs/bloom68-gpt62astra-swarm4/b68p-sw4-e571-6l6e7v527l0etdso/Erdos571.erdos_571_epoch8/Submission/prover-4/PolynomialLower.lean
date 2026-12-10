import FormalConjecturesUtil

/-! Generic finite-dimensional polynomial incidences used for lower bounds for rooted powers. -/

open Function Finset Fintype Set
open scoped BigOperators

namespace Erdos571.PolynomialLower

def word {K D L : Type} [CommMonoid K] [Fintype L] (x : D → K) (w : L → Option D) : K :=
  ∏ i, (w i).elim 1 x

noncomputable def poly {K D L : Type} [CommSemiring K] [Fintype L] [Fintype D]
    [DecidableEq L] (c : (L → Option D) → K) (x : D → K) : K :=
  ∑ w, c w * word x w

private theorem prod_affine {K D L : Type} [CommSemiring K] [Fintype L] [DecidableEq L]
    [Fintype D] (a : L → Option D → K) (x : D → K) :
    poly (fun w ↦ ∏ j, a j (w j)) x = ∏ j, ∑ o : Option D, a j o * o.elim 1 x := by
  rw [poly, Fintype.prod_sum]
  simp only [word, Finset.prod_mul_distrib]

theorem word_linearIndependent {K D L : Type} [Field K] [Fintype D] [Fintype L]
    (x : L → D → K) (hx : Injective x) :
    LinearIndependent K (fun i (w : L → Option D) ↦ word (x i) w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro l hl i
  have sep (j : L) : ∃ a : Option D → K,
      (∑ o, a o * o.elim 1 (x i)) = 1 ∧
      (j ≠ i → (∑ o, a o * o.elim 1 (x j)) = 0) := by
    by_cases hij : j = i
    · exact ⟨Pi.single none 1, by simp [Pi.single_apply], fun hj ↦ (hj hij).elim⟩
    have : ∃ k, x i k ≠ x j k := by
      by_contra! h
      exact hij (hx (funext h)).symm
    obtain ⟨k,hk⟩ := this
    let d := (x i k - x j k)⁻¹
    let a : Option D → K := fun o ↦ o.elim (-x j k * d) (Pi.single k d)
    have ev (z : D → K) : (∑ o, a o * o.elim 1 z) = (z k - x j k)*d := by
      rw [Fintype.sum_option]
      simp [a, Pi.single_apply, ite_mul]; ring
    refine ⟨a, ?_, fun _ ↦ ?_⟩
    · rw [ev]; exact mul_inv_cancel₀ (sub_ne_zero.mpr hk)
    · rw [ev, sub_self, zero_mul]
  choose a ha hb using sep
  let c : (L → Option D) → K := fun w ↦ ∏ j, a j (w j)
  have hpoly (j : L) : poly c (x j) = if j = i then 1 else 0 := by
    rw [show poly c (x j) = _ from prod_affine a _]
    split_ifs with hj
    · subst j; simp [ha]
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (hb j hj)
  have hs : ∑ j, l j * poly c (x j) = 0 := by
    simp only [poly, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hh : (∑ j, l j * word (x j) w) = 0 := by
      simpa [Finset.sum_apply] using congrFun hl w
    calc
      _ = ∑ j, c w * (l j * word (x j) w) := by apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [← Finset.mul_sum, hh, mul_zero]
  simpa [hpoly] using hs

theorem card_le_of_mem_adjoin {k K I J : Type} [Field k] [Field K] [Algebra k K]
    [Fintype I] [Fintype J] (f : I → K) (g : J → K) (hf : AlgebraicIndependent k f)
    (h : ∀ i, f i ∈ IntermediateField.adjoin k (range g)) :
    card I ≤ card J := by
  let M := AlgebraicIndependent.matroid k K
  have hi : M.Indep (range f) := AlgebraicIndependent.matroid_indep_iff.mpr hf.to_subtype_range
  have hcl : range f ⊆ M.closure (range g) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i,rfl⟩
    apply (Subalgebra.mem_algebraicClosure _ _).mpr
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    exact isAlgebraic_algebraMap (⟨_,h i⟩ : IntermediateField.adjoin k (range g))
  have hn := hi.cardinalMk_le_cRk_of_subset hcl
  rw [M.cRk_closure] at hn
  have h' := hn.trans <| (M.cRk_le_cardinalMk _).trans (Cardinal.mk_range_le (f := g))
  rw [Cardinal.mk_range_eq f hf.injective, Cardinal.mk_fintype, Cardinal.mk_fintype] at h'
  exact_mod_cast h'

theorem rank_drop {K S C P : Type} [Field S] [Field K] [Algebra S K] [Fintype C] [Fintype P]
    (c : C → K) (m : P → C → S) (hm : LinearIndependent S m)
    (hz : ∀ p, ∑ u, m p u • c u = 0) :
    ∃ n : ℕ, n + card P ≤ card C ∧ ∃ v : Fin n → K,
      ∀ u, c u ∈ IntermediateField.adjoin S (range v) := by
  classical
  let f := Fintype.linearCombination S c
  have hm' (p : P) : m p ∈ f.ker := by simpa [f, Fintype.linearCombination_apply] using hz p
  let rows (p : P) : f.ker := ⟨m p, hm' p⟩
  have hi : LinearIndependent S rows := LinearIndependent.of_comp f.ker.subtype hm
  let n := Module.finrank S f.range
  have hn : n + card P ≤ card C := calc
    _ ≤ n + Module.finrank S f.ker := by gcongr; exact hi.fintype_card_le_finrank
    _ = _ := by simpa only [n, Module.finrank_pi] using f.finrank_range_add_finrank_ker
  let B := Module.finBasis S f.range
  let v (i : Fin n) : K := B i
  refine ⟨n, hn, v, fun u ↦ ?_⟩
  have hcu : c u ∈ f.range := by
    rw [show f.range = _ from Fintype.range_linearCombination S c]
    exact Submodule.subset_span (mem_range_self u)
  let y : f.range := ⟨c u, hcu⟩
  have eq : c u = ∑ j, (B.repr y) j • v j := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using (congrArg ((↑) : f.range → K) (B.sum_repr y)).symm
  rw [eq]
  exact (IntermediateField.adjoin S _).sum_mem fun j _ ↦ (IntermediateField.adjoin S _).smul_mem
    (IntermediateField.subset_adjoin S _ (mem_range_self j))

private theorem blocks_independent {S P I C : Type} [Field S] [Fintype P] [Fintype I]
    [DecidableEq I] (rows : P → C → S) (h : LinearIndependent S rows)
    (rhs : I × P → S) :
    LinearIndependent S (fun u : I × P ↦
      fun w : Option (I × C) ↦ w.elim (rhs u) (fun v ↦ if u.1 = v.1 then rows u.2 v.2 else 0)) := by
  classical
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro l hl ⟨i,p⟩
  apply h (fun j ↦ l (i,j)) _ p
  ext m
  have hh := congrFun hl (some (i,m))
  simpa [Fintype.sum_prod_type, Finset.sum_apply, mul_ite, ← Finset.ite_sum_zero] using hh

theorem finite_incidence_bound {k K I Z L D Q : Type} [Field k] [Field K] [Algebra k K]
    [Fintype I] [Fintype Z] [Fintype L] [DecidableEq L] [Fintype D] [Fintype Q]
    (c : I × (L → Option D) → K) (x : L → D → K) (hx : Injective x) (z : Z → K)
    (hcoord : ∀ l d, x l d ∈ IntermediateField.adjoin k (range z))
    (hval : ∀ l i, poly (fun w ↦ c (i,w)) (x l) ∈ IntermediateField.adjoin k (range z))
    (v : Q → K) (hi : AlgebraicIndependent k v)
    (hm : ∀ q, v q ∈ IntermediateField.adjoin k (range z ∪ range c)) :
    card Q + card (I × L) ≤ card Z + card (I × (L → Option D)) + 1 := by
  classical
  let S := IntermediateField.adjoin k (range z)
  let xx (l : L) (d : D) : S := ⟨x l d, hcoord l d⟩
  have hh : Injective xx := fun u v eq ↦ hx <| funext fun d ↦ congrArg Subtype.val (congrFun eq d)
  let rows (l : L) (w : L → Option D) : S := word (xx l) w
  have coe_r (l : L) (w : L → Option D) : (rows l w : K) = word (x l) w := by
    simp only [rows, word, IntermediateField.coe_prod]
    apply Finset.prod_congr rfl; intro j _
    cases h : w j <;> rfl
  let rhs (u : I × L) : S := -⟨_,hval u.2 u.1⟩
  let A (u : I × L) (w : Option (I × (L → Option D))) : S :=
    w.elim (rhs u) fun v ↦ if u.1 = v.1 then rows u.2 v.2 else 0
  have Ai : LinearIndependent S A := blocks_independent rows (word_linearIndependent xx hh) rhs
  let cc (w : Option (I × (L → Option D))) : K := w.elim 1 c
  have Ae (u : I × L) : ∑ w, A u w • cc w = 0 := by
    rcases u with ⟨i,l⟩
    simp only [Fintype.sum_option, Fintype.sum_prod_type, A, cc,
      Option.elim_none, Option.elim_some, Algebra.smul_def, IntermediateField.algebraMap_apply,
      rhs, NegMemClass.coe_neg, mul_one, apply_ite Subtype.val, coe_r, ZeroMemClass.coe_zero,
      ite_mul, zero_mul, ← Finset.ite_sum_zero]
    simp [poly, mul_comm]
  obtain ⟨n, hn, g, hg⟩ := rank_drop cc A Ai Ae
  have hzs : IntermediateField.adjoin k (range z ∪ range c) ≤
      IntermediateField.adjoin k (range (Sum.elim z g)) := by
    rw [Set.Sum.elim_range, ← IntermediateField.adjoin_adjoin_left k (range z) (range g)]
    refine IntermediateField.adjoin_le_iff.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨i,rfl⟩
      exact (IntermediateField.adjoin S _).algebraMap_mem
        (⟨z i, IntermediateField.subset_adjoin k _ (mem_range_self i)⟩ : S)
    · rintro _ ⟨i,rfl⟩; exact hg (some i)
  have hcard := card_le_of_mem_adjoin v (Sum.elim z g) hi (fun q ↦ hzs (hm q))
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  simp only [Fintype.card_option] at hn
  omega

private theorem countable_bad_tuples {k K J U : Type} [Field k] [Field K] [Algebra k K]
    [Countable k] [Fintype U] (v : Finset K) (z : J → U → K) (hz : Injective z) :
    {j | ∀ u, IsAlgebraic (IntermediateField.adjoin k (v : Set K)) (z j u)}.Countable := by
  let S := IntermediateField.adjoin k (v : Set K)
  let : Countable S := Cardinal.mk_le_aleph0_iff.mp <|
    (IntermediateField.cardinalMk_adjoin_le k _).trans <| by simp
  let : Module.IsTorsionFree S K := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap S K).injective
  exact (Set.countable_pi (s := fun _ : U ↦ {y : K | IsAlgebraic S y})
    (fun _ ↦ Algebraic.countable S K)).preimage hz

private theorem select_tuples {k K J U C : Type} [Field k] [Field K] [Algebra k K]
    [Countable k] [Uncountable J] [Fintype U] [Fintype C]
    (c : C → K) (hc : AlgebraicIndependent k c) (z : J → U → K) (hz : Injective z) (t : ℕ) :
    ∃ B : Finset J, B.card = t ∧ ∃ v : Finset K, v.card = card C + t ∧
      AlgebraicIndepOn k id (v : Set K) ∧
      ∀ x ∈ v, x ∈ range c ∨ ∃ j ∈ B, x ∈ range (z j) := by
  classical
  induction t with
  | zero =>
    refine ⟨∅, rfl, Finset.univ.image c, by simp [Finset.card_image_of_injective _ hc.injective],
      ?_, ?_⟩
    · simp only [Finset.coe_image, Finset.coe_univ, image_univ]; exact hc.to_subtype_range
    · simp
  | succ t ih =>
    obtain ⟨B, hB, v, hvc, hv, hvs⟩ := ih
    let S := IntermediateField.adjoin k (v : Set K)
    let bad : Set J := {j | ∀ u, IsAlgebraic S (z j u)}
    have hbc := (countable_bad_tuples (k := k) v z hz).union B.finite_toSet.countable
    have ne : bad ∪ (B : Set J) ≠ Set.univ := by
      intro e; apply Set.not_countable_univ (α := J); rw [← e]; exact hbc
    obtain ⟨j, hj⟩ := (Set.ne_univ_iff_exists_notMem _).mp ne
    obtain ⟨hk,hjB⟩ := not_or.mp hj
    change ¬ ∀ u, IsAlgebraic S (z j u) at hk
    push Not at hk
    obtain ⟨u,hu⟩ := hk
    have huv : z j u ∉ v := fun h ↦ hu (isAlgebraic_algebraMap
      (⟨z j u, IntermediateField.subset_adjoin k _ h⟩ : S))
    refine ⟨insert j B, by rw [Finset.card_insert_of_notMem hjB, hB], insert (z j u) v, by rw [Finset.card_insert_of_notMem huv, hvc]; omega, ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hv.insert ?_
      rw [Set.image_id]
      exact fun alg ↦ hu (IntermediateField.isAlgebraic_adjoin_iff.mpr alg)
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inr ⟨j, mem_insert_self _ _, mem_range_self _⟩
      rcases hvs _ hy with hc | ⟨j', hj', he⟩
      · exact Or.inl hc
      · exact Or.inr ⟨j', Finset.mem_insert_of_mem hj', he⟩

theorem generic_obstruction {k K J R U E D I : Type} [Field k] [Field K] [Algebra k K]
    [Countable k] [Uncountable J] [Fintype R] [Fintype U] [Fintype E] [DecidableEq E]
    [Fintype D] [Fintype I] {t : ℕ}
    (c : I × (Fin t × E → Option D) → K) (hc : AlgebraicIndependent k c)
    (hsize : card U ≤ card I * card E) (ht : card R + 1 < t)
    (roots : R → K) (vals : J → U → K) (hv : Injective vals)
    (pts : J × E → D → K) (hp : Injective pts)
    (hcoord : ∀ j e d, pts (j,e) d ∈ IntermediateField.adjoin k (range roots ∪ range (vals j)))
    (hval : ∀ j e i, poly (fun w ↦ c (i,w)) (pts (j,e)) ∈
        IntermediateField.adjoin k (range roots ∪ range (vals j))) : False := by
  classical
  obtain ⟨B, hB, v, hvc, hvi, hvs⟩ := select_tuples c hc vals hv t
  let pick : Fin t ≃ B := equivOfCardEq (by simp [hB])
  let z : R ⊕ (Fin t × U) → K := Sum.elim roots (fun u ↦ vals (pick u.1) u.2)
  let x : Fin t × E → D → K := fun u ↦ pts (pick u.1, u.2)
  have hx : Injective x := by
    intro p q he; have eq := hp he
    exact Prod.ext (pick.injective (Subtype.ext (congrArg Prod.fst eq))) (congrArg (fun u : J × E ↦ u.2) eq)
  have hsub (l : Fin t) : IntermediateField.adjoin k (range roots ∪ range (vals (pick l))) ≤
      IntermediateField.adjoin k (range z) := by
    apply IntermediateField.adjoin.mono
    apply Set.union_subset
    · rintro _ ⟨r,rfl⟩; exact ⟨.inl r, rfl⟩
    · rintro _ ⟨u,rfl⟩; exact ⟨.inr (l,u), rfl⟩
  have hm (y : v) : y.1 ∈ IntermediateField.adjoin k (range z ∪ range c) := by
    apply IntermediateField.subset_adjoin
    obtain h | ⟨j,hj,u,eq⟩ := hvs y.1 y.2
    · exact Or.inr h
    · obtain ⟨l, hl⟩ := pick.surjective ⟨j,hj⟩
      left; use .inr (l,u); simpa [z, hl] using eq
  have hi : AlgebraicIndependent k (fun y : v ↦ y.1) := hvi
  have hn := finite_incidence_bound c x hx z (fun l d ↦ hsub l.1 (hcoord _ _ d))
    (fun l i ↦ hsub l.1 (hval _ _ i)) _ hi hm
  simp only [Fintype.card_coe, hvc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hn
  have hmul := Nat.mul_le_mul_left t hsize
  rw [mul_left_comm] at hmul
  omega

end Erdos571.PolynomialLower
