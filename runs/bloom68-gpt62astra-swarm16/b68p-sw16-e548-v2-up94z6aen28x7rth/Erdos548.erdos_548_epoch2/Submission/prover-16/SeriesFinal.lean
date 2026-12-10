import Submission.Recurrence

/-! The squarefree coefficient of the weighted homomorphism sum detects tree copies. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Classical
open Finset MvPowerSeries SimpleGraph

namespace Series548
universe u v
variable {A : Type u} {V : Type v} [Fintype A] [Fintype V]

def score (T : SimpleGraph A) (G : SimpleGraph V) : ℕ :=
  square univ ((allWords V)^2 * massD T G (dUn T))

theorem step_le {T : SimpleGraph A} (G : SimpleGraph V) (ht : T.IsTree) (ha : 3 ≤ Fintype.card A)
    (v : A) (hv : T.degree v=1) : score (Del T v) G ≤ score T G + (Fintype.card V).factorial := by
  obtain ⟨p,hvp,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let q : Rest v := ⟨p,hvp.ne.symm⟩
  have hm : Fintype.card (Rest v) = Fintype.card A-1 := by
    dsimp only [Rest]; rw [Fintype.card_compl_set]; simp
  have : Nontrivial (Rest v) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hS : (Del T v).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
  have hp (a : Rest v) : 0 < deg0 (Del T v) a := by
    rw [deg0_eq]; exact hS.preconnected.degree_pos_of_nontrivial _
  have step := mass_step (G:=G) hvp hu (dUn T) (dUn (Del T v))
    (by simp [dUn,deg0_eq,hv]) (by
      intro a
      simp only [dUn,deg0_leaf hvp hu]
      have := hp a
      omega)
  have he (f : Del T v →g G) := inc_weight G q f (dUn (Del T v)) (dRt (Del T v) q) (by
    intro a
    have := hp a
    by_cases h : a=q
    · simp only [dRt,dUn,if_pos h]; omega
    · simp only [dRt,dUn,if_neg h]; omega)
  have turn : (∑ f : Del T v →g G, weight f (nodeWeight G (dUn (Del T v))) * skips G (f q)) =
      massD (Del T v) G (dRt (Del T v) q) := by
    apply sum_congr (by ext; simp) fun f _ ↦ (he f).symm
  rw [turn] at step
  have eq := congrArg (fun a : PS V ↦ square univ (allWords V * a)) step
  simp only [mul_add, ← mul_assoc, ← pow_two, map_add] at eq
  have hb := root_bound G univ _ _ (Del T v) hS rfl q
  rw [square_words,card_univ] at hb
  unfold score
  omega

theorem base_mass {T : SimpleGraph A} (G : SimpleGraph V) (ht : T.IsTree) (ha : Fintype.card A=2) :
    massD T G (dUn T) = ∑ u : V, X u * nexts G u := by
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,hvp,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  have hd (a : A) : dUn T a = 0 := by
    unfold dUn; rw [deg0_eq]; have h := T.degree_lt_card_verts a; omega
  let q : Rest v := ⟨p,hvp.ne.symm⟩
  have hm : Fintype.card (Rest v) = 1 := by
    dsimp only [Rest]; rw [Fintype.card_compl_set]; simp [ha]
  have : Subsingleton (Rest v) := Fintype.card_le_one_iff_subsingleton.mp hm.le
  letI : Unique (Rest v) := uniqueOfSubsingleton q
  rw [massD, mass_leaf hvp hu]
  apply Fintype.sum_equiv (homSingle G q)
  intro f
  simp only [weight,Fintype.prod_unique,nodeWeight,hd,pow_zero,mul_one]
  rfl

theorem base_score {T : SimpleGraph A} (G : SimpleGraph V) (ht : T.IsTree)
    (ha : Fintype.card A = 2) (hn : 2 ≤ Fintype.card V) :
    score T G = 2 * G.edgeSet.ncard * (Fintype.card V-1).factorial := by
  rw [score, base_mass G ht ha, mul_sum, map_sum]
  calc _ = ∑ u : V, G.degree u * (Fintype.card V-1).factorial := by
             apply sum_congr rfl
             intro u _
             simp only [nexts,letters,mul_sum,map_sum]
             calc _ = ∑ _v ∈ G.neighborFinset u, (Fintype.card V-1).factorial := by
                        apply sum_congr rfl
                        intro w hw
                        have hne := (show G.Adj u w by simpa using hw).ne
                        have ord : allWords V ^ 2 * (X u * X w) = X u * (X w * (allWords V)^2) := by ring
                        rw [ord, sq_X_mul, if_pos (mem_univ _), sq_X_mul,
                          if_pos (mem_erase.mpr ⟨hne.symm,mem_univ _⟩), square_words_sq,
                          card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ _⟩),
                          card_erase_of_mem (mem_univ _), card_univ]
                        congr 1; omega
                  _ = _ := by simp [nsmul_eq_mul]
       _ = _ := by rw [← sum_mul, G.sum_degrees_eq_twice_card_edges, Set.ncard_eq_toFinset_card' G.edgeSet]; rfl

theorem score_zero_of_not_contains {T : SimpleGraph A} {G : SimpleGraph V} (h : ¬T.IsContained G) :
    score T G = 0 := by
  rw [score, massD, mass, mul_sum, map_sum]
  apply sum_eq_zero
  intro f _
  have hn : ¬Function.Injective f := fun hf ↦ h ⟨f.toCopy hf⟩
  obtain ⟨a,b,hab,hab'⟩ := Function.not_injective_iff.mp hn
  let g := fun x : A ↦ nodeWeight G (dUn T) x (f x)
  let L : PS V := allWords V^2 * skips G (f a)^(dUn T a) * skips G (f b)^(dUn T b) *
      ∏ x ∈ (univ.erase a).erase b, g x
  have he : allWords V^2 * weight f (nodeWeight G (dUn T)) = X (f a) * (X (f a) * L) := by
    change allWords V ^ 2 * (∏ x,g x) = _
    rw [← mul_prod_erase univ g (mem_univ a), ← mul_prod_erase (univ.erase a) g (mem_erase.mpr ⟨hab'.symm,mem_univ b⟩)]
    dsimp only [g,L,nodeWeight]
    rw [hab]; ring
  rw [he, sq_X_mul, if_pos (mem_univ _), sq_X_mul, if_neg (notMem_erase _ _)]

theorem all_bound (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    ∀ (m : ℕ) (A : Type u) [Fintype A] (T : SimpleGraph A), T.IsTree → Fintype.card A = m → 2 ≤ m →
    2 * G.edgeSet.ncard * (Fintype.card V-1).factorial ≤ score T G + (m-2)*(Fintype.card V).factorial := by
  intro m
  induction m using Nat.strong_induction_on with | _ m ih => _
  intro A _ T ht hm h2
  by_cases h : m=2
  · simpa [h,base_score G ht (hm.trans h) hn]
  have h3 : 3 ≤ m := by omega
  have : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hc : Fintype.card (Rest v) = m-1 := by
    dsimp only [Rest]; rw [Fintype.card_compl_set]; simp [hm]
  have hS : (Del T v).IsTree := ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
  have hs := ih (m-1) (by omega) (Rest v) (Del T v) hS hc (by omega)
  have hstep := step_le G ht (by omega) v hv
  have eq : m-2 = m-1-2+1 := by omega
  rw [eq,Nat.add_mul,one_mul]
  omega

end Series548
