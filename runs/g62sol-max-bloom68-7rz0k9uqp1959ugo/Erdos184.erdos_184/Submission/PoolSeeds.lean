import Submission.PoolBasic
import Submission.CutDenseReservoir

/-!
# Sequential deterministic seeding of heavy bridges

Process the cores one at a time. In the current core, each still unprocessed
heavy neighbor contributes its whole core as a weight target. An already
processed heavy neighbor contributes its two seeds as weight targets. The
first endpoint of a heavy pair thus retains a `p / 2` fraction of the edges
to the whole opposite core; processing the second endpoint retains another
`p / 2` fraction. There are at most `2*k + 1` weight coordinates per step.
-/

namespace Erdos184.Pool

open CutDense

variable {V I : Type*}

open scoped Classical in
private noncomputable def covered (s : Finset V) (cluster : V → I) (T : Finset I) : Finset V :=
  s.filter (fun v ↦ cluster v ∈ T)

@[simp] private theorem mem_covered {s : Finset V} {cluster : V → I} {T : Finset I} {v : V} :
    v ∈ covered s cluster T ↔ v ∈ s ∧ cluster v ∈ T := by
  classical
  simp [covered]

private structure SeedStage (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (heavy : I → I → Prop) (K T : Finset I) (p : ℝ) (W : Bool → Finset V) : Prop where
  subset : ∀ b, W b ⊆ s
  disjoint : Disjoint (W false) (W true)
  support : ∀ b v, v ∈ W b → cluster v ∈ T
  size : ∀ b, ((W b).card : ℝ) ≤ (3 * p / 2) * ((covered s cluster T).card : ℝ)
  future : ∀ b i, i ∈ T → ∀ j, j ∈ K → j ∉ T → heavy i j →
    p / 2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
      (crossEdges G (core (W b) cluster i) (core s cluster j) : ℝ)
  bridge : ∀ b i, i ∈ T → ∀ j, j ∈ T → heavy i j →
    (p / 2) ^ 2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
      (crossEdges G (core (W b) cluster i) (core (W b) cluster j) : ℝ)

private theorem exists_seedStage (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (K : Finset I) (heavy : I → I → Prop)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬heavy i i)
    {p C E : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (hC : 0 < C) (hE : 0 < E)
    (hsize : ∀ i ∈ K, C ≤ ((core s cluster i).card : ℝ))
    (hheavy : ∀ i ∈ K, ∀ j ∈ K, heavy i j → E ≤ (crossEdges G (core s cluster i) (core s cluster j) : ℝ))
    (hcap : 8 * (1 / C + 2 * (K.card : ℝ) * ((s.card : ℝ) / ((p / 2) * E))) ≤ p)
    (T : Finset I) (hTK : T ⊆ K) : ∃ W, SeedStage G s cluster heavy K T p W := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ ↦ ∅, ⟨by simp, by simp, by simp, ?_, by simp, by simp⟩⟩
    intro b
    simp [covered]
  | @insert x T hx ih =>
    have hxK : x ∈ K := hTK (Finset.mem_insert_self _ _)
    have hTK' : T ⊆ K := Finset.Subset.trans (Finset.subset_insert _ _) hTK
    obtain ⟨W, hW⟩ := ih hTK'
    let X := core s cluster x
    let J₀ := K.filter (fun j ↦ j ≠ x ∧ heavy x j)
    let J₁ : Finset (Option (I × Bool)) := (J₀.product Finset.univ).map Function.Embedding.some
    let J := insert none J₁
    have hnone : (none : Option (I × Bool)) ∉ J₁ := by simp [J₁]
    have hsome (j : I) (b : Bool) : some (j, b) ∈ J ↔ j ∈ K ∧ j ≠ x ∧ heavy x j := by
      simp [J, J₁, J₀]
    let target (j : I) (b : Bool) := if j ∈ T then core (W b) cluster j else core s cluster j
    let w (v : V) (c : Option (I × Bool)) : ℝ :=
      c.elim 1 (fun jb ↦ (degreeIn G (target jb.1 jb.2) v : ℝ))
    let M (c : Option (I × Bool)) : ℝ := c.elim 1 (fun _ ↦ (s.card : ℝ))
    have htarget (j : I) (b : Bool) : target j b ⊆ s := by
      by_cases hj : j ∈ T
      · simpa only [target, if_pos hj] using (core_subset (W b) cluster j).trans (hW.subset b)
      · simpa only [target, if_neg hj] using core_subset s cluster j
    have hw (v : V) (_hv : v ∈ X) (c : Option (I × Bool)) (_hc : c ∈ J) :
        0 ≤ w v c ∧ w v c ≤ M c := by
      cases c with
      | none => simp [w, M]
      | some jb =>
        have hle := (degreeIn_le_card G (target jb.1 jb.2) v).trans (Finset.card_le_card (htarget _ _))
        exact ⟨by change 0 ≤ (degreeIn G _ _ : ℝ); positivity,
          by change (degreeIn G _ _ : ℝ) ≤ (s.card : ℝ); exact_mod_cast hle⟩
    have hwhole (j : I) (b : Bool) (hj : j ∈ K) (hh : heavy x j) :
        p / 2 * (crossEdges G X (core s cluster j) : ℝ) ≤ (crossEdges G X (target j b) : ℝ) := by
      by_cases hjT : j ∈ T
      · rw [show target j b = core (W b) cluster j from if_pos hjT,
          crossEdges_comm G X (core s cluster j), crossEdges_comm G X (core (W b) cluster j)]
        exact hW.future b j hjT x hxK hx (hsym hh)
      · rw [show target j b = core s cluster j from if_neg hjT]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
    have htot₀ : (∑ v ∈ X, w v none) = (X.card : ℝ) := by simp [w, nsmul_eq_mul]
    have htot₁ (j : I) (b : Bool) : (∑ v ∈ X, w v (some (j, b))) =
        (crossEdges G X (target j b) : ℝ) := by simp [w, crossEdges]
    have hlower (j : I) (b : Bool) (hj : some (j, b) ∈ J) :
        (p / 2) * E ≤ ∑ v ∈ X, w v (some (j, b)) := by
      obtain ⟨hjK, _, hh⟩ := (hsome j b).mp hj
      rw [htot₁]
      exact (mul_le_mul_of_nonneg_left (hheavy x hxK j hjK hh) (by positivity)).trans
        (hwhole j b hjK hh)
    have hpos (c : Option (I × Bool)) (hc : c ∈ J) : 0 < ∑ v ∈ X, w v c := by
      cases c with
      | none => rw [htot₀]; exact hC.trans_le (hsize x hxK)
      | some jb => exact (show 0 < (p / 2) * E by positivity).trans_le (hlower jb.1 jb.2 hc)
    have hJc : (J₁.card : ℝ) ≤ 2 * (K.card : ℝ) := by
      have hle : J₀.card ≤ K.card := Finset.card_filter_le _ _
      have he : J₁.card = J₀.card * 2 := by
        rw [show J₁.card = ((J₀.product (Finset.univ : Finset Bool)).card) from Finset.card_map _]
        exact (Finset.card_product J₀ (Finset.univ : Finset Bool)).trans (by simp)
      rw [he, Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by norm_num)
    have hsum : (∑ c ∈ J, M c / ∑ v ∈ X, w v c) ≤
        1 / C + 2 * (K.card : ℝ) * ((s.card : ℝ) / ((p / 2) * E)) := by
      rw [show J = insert none J₁ from rfl, Finset.sum_insert hnone, htot₀]
      change (1 : ℝ) / (X.card : ℝ) + _ ≤ _
      apply add_le_add (div_le_div_of_nonneg_left (by norm_num) hC (hsize x hxK))
      calc
        _ ≤ ∑ _c ∈ J₁, (s.card : ℝ) / ((p / 2) * E) := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          cases c with
          | none => exact (hnone hc).elim
          | some jb =>
            change (s.card : ℝ) / _ ≤ (s.card : ℝ) / _
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (hlower jb.1 jb.2 (Finset.mem_insert_of_mem hc))
        _ = (J₁.card : ℝ) * ((s.card : ℝ) / ((p / 2) * E)) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hJc (by positivity)
    obtain ⟨A, B, hAX, hBX, hAB, hround⟩ := exists_disjoint_weighted_pools J X w M hp hp' hw hpos
      ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hcap)
    let N (b : Bool) := cond b B A
    have hNX (b : Bool) : N b ⊆ X := by cases b <;> assumption
    have hN (b : Bool) : N b = A ∨ N b = B := by cases b <;> simp [N]
    have hNsize (b : Bool) : ((N b).card : ℝ) ≤ (3 * p / 2) * (X.card : ℝ) := by
      simpa [w, nsmul_eq_mul] using (hround none (Finset.mem_insert_self _ _) (N b) (hN b)).2
    have hNtrack (b : Bool) (j : I) (hj : j ∈ K) (hnx : j ≠ x) (hh : heavy x j) :
        p / 2 * (crossEdges G X (target j b) : ℝ) ≤
          (crossEdges G (N b) (target j b) : ℝ) := by
      simpa [w, crossEdges] using (hround (some (j, b)) ((hsome j b).mpr ⟨hj, hnx, hh⟩) (N b) (hN b)).1
    let W' (b : Bool) := W b ∪ N b
    have hWX (b : Bool) : Disjoint (W b) X := Finset.disjoint_left.mpr fun v hv hvX ↦
      hx ((mem_core.mp hvX).2 ▸ hW.support b v hv)
    have hcov : covered s cluster (insert x T) = covered s cluster T ∪ X := by
      ext v
      simp only [mem_covered, Finset.mem_insert, Finset.mem_union, X, mem_core]
      tauto
    have hcovd : Disjoint (covered s cluster T) X := Finset.disjoint_left.mpr fun _ hv hX ↦
      hx ((mem_core.mp hX).2 ▸ (mem_covered.mp hv).2)
    have hcore (b : Bool) (j : I) :
        core (W' b) cluster j = if j = x then N b else core (W b) cluster j := by
      rw [show W' b = W b ∪ N b from rfl, core_union]
      by_cases h : j = x
      · subst j
        have hW0 : core (W b) cluster x = ∅ := core_eq_empty
          (fun v hv he ↦ hx (he ▸ hW.support b v hv))
        have hN0 : core (N b) cluster x = N b := core_eq_self
          (fun _ hv ↦ (mem_core.mp (hNX b hv)).2)
        rw [if_pos rfl, hW0, hN0, Finset.empty_union]
      · have hN0 : core (N b) cluster j = ∅ := core_eq_empty
          (fun _ hv he ↦ h (he.symm.trans (mem_core.mp (hNX b hv)).2))
        rw [if_neg h, hN0, Finset.union_empty]
    have hnewBridge (b : Bool) (j : I) (hj : j ∈ T) (hh : heavy x j) :
        (p / 2)^2 * (crossEdges G X (core s cluster j) : ℝ) ≤
          (crossEdges G (N b) (core (W b) cluster j) : ℝ) := by
      have h₁ := hwhole j b (hTK' hj) hh
      have h₂ := hNtrack b j (hTK' hj) (fun h ↦ hx (h ▸ hj)) hh
      rw [show target j b = core (W b) cluster j from if_pos hj] at h₁ h₂
      calc
        _ = p / 2 * (p / 2 * (crossEdges G X (core s cluster j) : ℝ)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₂
    refine ⟨W', ⟨fun b ↦ Finset.union_subset (hW.subset b) ((hNX b).trans (core_subset _ _ _)),
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · have h01 : Disjoint (W false) (N true) := (hWX false).mono_right (hNX true)
      have h10 : Disjoint (N false) (W true) := ((hWX true).mono_right (hNX false)).symm
      exact (hW.disjoint.sup_right h01).sup_left (h10.sup_right hAB)
    · intro b v hv
      rcases Finset.mem_union.mp hv with hwv | hnv
      · exact Finset.mem_insert_of_mem (hW.support b v hwv)
      · exact Finset.mem_insert.mpr (Or.inl (mem_core.mp (hNX b hnv)).2)
    · intro b
      rw [show W' b = W b ∪ N b from rfl,
        Finset.card_union_of_disjoint ((hWX b).mono_right (hNX b)), hcov,
        Finset.card_union_of_disjoint hcovd, Nat.cast_add, Nat.cast_add, mul_add]
      exact add_le_add (hW.size b) (hNsize b)
    · intro b i hi j hj hjT hh
      by_cases hi' : i = x
      · subst i
        have hjx : j ≠ x := fun h ↦ hjT (Finset.mem_insert.mpr (Or.inl h))
        rw [hcore b x, if_pos rfl]
        simpa only [target, if_neg (fun ht ↦ hjT (Finset.mem_insert_of_mem ht))] using
          hNtrack b j hj hjx hh
      · rw [hcore b i, if_neg hi']
        exact hW.future b i ((Finset.mem_insert.mp hi).resolve_left hi') j hj
          (fun ht ↦ hjT (Finset.mem_insert_of_mem ht)) hh
    · intro b i hi j hj hh
      rw [hcore b i, hcore b j]
      by_cases hi' : i = x
      · subst i
        have hj' : j ≠ x := fun h ↦ hirr x (h ▸ hh)
        rw [if_pos rfl, if_neg hj']
        exact hnewBridge b j ((Finset.mem_insert.mp hj).resolve_left hj') hh
      · rw [if_neg hi']
        have hiT := (Finset.mem_insert.mp hi).resolve_left hi'
        by_cases hj' : j = x
        · subst j
          rw [if_pos rfl, crossEdges_comm G (core s cluster i) X,
            crossEdges_comm G (core (W b) cluster i) (N b)]
          exact hnewBridge b i hiT (hsym hh)
        · rw [if_neg hj']
          exact hW.bridge b i hiT j ((Finset.mem_insert.mp hj).resolve_left hj') hh

/-- Seed two disjoint pools in a cluster partition. A heavy pair retains a
`(p/2)^2` fraction of its original edges in each pool. The seed size bound
is `3*p*|s|` combined. `C` and `E` are uniform positive lower bounds on
core size and heavy edge count, respectively. -/
theorem exists_bridge_seeds (G : SimpleGraph V) (s : Finset V) (cluster : V → I)
    (K : Finset I) (heavy : I → I → Prop)
    (hsym : ∀ ⦃i j⦄, heavy i j → heavy j i) (hirr : ∀ i, ¬heavy i i)
    {p C E : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (hC : 0 < C) (hE : 0 < E)
    (hsize : ∀ i ∈ K, C ≤ ((core s cluster i).card : ℝ))
    (hheavy : ∀ i ∈ K, ∀ j ∈ K, heavy i j → E ≤ (crossEdges G (core s cluster i) (core s cluster j) : ℝ))
    (hcap : 8 * (1 / C + 2 * (K.card : ℝ) * ((s.card : ℝ) / ((p / 2) * E))) ≤ p) :
    ∃ A B : Finset V, A ⊆ s ∧ B ⊆ s ∧ Disjoint A B ∧ (A.card : ℝ) + (B.card : ℝ) ≤ 3 * p * (s.card : ℝ) ∧
      ∀ i ∈ K, ∀ j ∈ K, heavy i j →
        (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
          (crossEdges G (core A cluster i) (core A cluster j) : ℝ) ∧
        (p / 2)^2 * (crossEdges G (core s cluster i) (core s cluster j) : ℝ) ≤
          (crossEdges G (core B cluster i) (core B cluster j) : ℝ) := by
  obtain ⟨W, hW⟩ := exists_seedStage G s cluster K heavy hsym hirr hp hp' hC hE hsize hheavy hcap K Finset.Subset.rfl
  have hcov : ((covered s cluster K).card : ℝ) ≤ (s.card : ℝ) := by
    have hsub : covered s cluster K ⊆ s := fun _ hv ↦ (mem_covered.mp hv).1
    exact_mod_cast Finset.card_le_card hsub
  have hsz (b : Bool) : ((W b).card : ℝ) ≤ (3 * p / 2) * (s.card : ℝ) :=
    (hW.size b).trans (mul_le_mul_of_nonneg_left hcov (by positivity))
  refine ⟨W false, W true, hW.subset false, hW.subset true, hW.disjoint,
    by linarith only [hsz false, hsz true], fun i hi j hj hh ↦ ⟨hW.bridge false i hi j hj hh, hW.bridge true i hi j hj hh⟩⟩

end Erdos184.Pool
