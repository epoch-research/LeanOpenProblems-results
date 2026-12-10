import Submission.EG.RouterColor
import Submission.EG.RouterLayers

/-!
# Routing after the colours have been fixed

Only full neighborhoods and neighborhoods in the fixed balls have to be tested.
The target is the root. From the start vertex we first take an unused edge to
an admissible neighbor, even when the start vertex belongs to the initial ball.
During descent we avoid both endpoints and the used neighbors of the root.
-/
namespace EG.Router

/-- The family tested *before* any specification of a path or its avoidances. -/
noncomputable def tests (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (K : ℕ) : Finset (Finset ℕ) :=
  (U.image fun y => adjIn R y U) ∪ (((U ×ˢ Finset.range K) ×ˢ U).image fun p =>
    adjIn R p.2 (layer R U t p.1.1 p.1.2))

theorem card_tests (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (K : ℕ) :
    (tests R U t K).card ≤ U.card + U.card * K * U.card := by
  unfold tests
  exact (Finset.card_union_le _ _).trans (by
    simpa only [Finset.card_product, Finset.card_range] using Nat.add_le_add
      (Finset.card_image_le (s := U) (f := fun y => adjIn R y U))
      (Finset.card_image_le (s := (U ×ˢ Finset.range K) ×ˢ U)
        (f := fun p => adjIn R p.2 (layer R U t p.1.1 p.1.2))))

private theorem mem_degree_tests (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (K : ℕ)
    {y : ℕ} (hy : y ∈ U) : adjIn R y U ∈ tests R U t K :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)

private theorem mem_layer_tests (R : Edges ℕ) (U : Finset ℕ) (t : ℝ) (K : ℕ)
    {v k y : ℕ} (hv : v ∈ U) (hk : k < K) (hy : y ∈ U) :
    adjIn R y (layer R U t v k) ∈ tests R U t K :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product
    (Finset.mk_mem_product hv (Finset.mem_range.mpr hk)) hy))

/-- An already built tail, lying entirely in one ball and ending at the root. -/
private structure Tail (B : Finset ℕ) (D : Edges ℕ) (good : ℕ → Prop) (v m y : ℕ)
    (p : List ℕ) : Prop where
  nodup : (y :: p).Nodup
  last : (y :: p).getLast? = some v
  inside : ∀ x ∈ y :: p, x ∈ B
  edges : pathEdges (y :: p) ⊆ D
  length_le : (y :: p).length ≤ m
  safe : ∀ x ∈ y :: p, x = v ∨ good x

private theorem prepend_edges (a b : ℕ) (p : List ℕ) :
    pathEdges (a :: b :: p) = insert s(a,b) (pathEdges (b :: p)) := by simp [pathEdges]

/-- Deterministic router. The only hypothesis on colours concerns the fixed test
family. The length conclusion counts vertices, including both endpoints. -/
theorem route_of_balance {R F : Edges ℕ} {U W : Finset ℕ} {t d : ℝ} {K : ℕ} {col : ℕ → Fin 3}
    (hbal : ∀ S ∈ tests R U t K, t ≤ (S.card : ℝ) → ColorBalanced col S)
    {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v) (i : Fin 3)
    (hfull : layer R U t v K = U) (huge : t ≤ ((adjIn R u U).card : ℝ))
    (hF : ∀ x ∈ U, ((adjIn F x U).card : ℝ) ≤ d)
    (hslack : (W.card : ℝ) + 2*d + 2 < t/6) :
    ∃ l : List ℕ, l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.toFinset ⊆ U ∧
      pathEdges l ⊆ R \ F ∧ l.length ≤ K + 3 ∧
      ∀ x ∈ l, x ≠ u → x ≠ v → col x = i ∧ x ∉ W := by
  classical
  let P := insert u (insert v (W ∪ adjIn F v U))
  let good (x : ℕ) := col x = i ∧ x ∉ P
  have huP : u ∈ P := Finset.mem_insert_self _ _
  have hvP : v ∈ P := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hP : P.card ≤ W.card + (adjIn F v U).card + 2 := by
    dsimp only [P]
    have h₀ := Finset.card_union_le W (adjIn F v U)
    have h₁ := Finset.card_insert_le v (W ∪ adjIn F v U)
    have h₂ := Finset.card_insert_le u (insert v (W ∪ adjIn F v U))
    omega
  have hforbid (y : ℕ) (hy : y ∈ U) : ((P ∪ adjIn F y U).card : ℝ) < t/6 := by
    have hj : (P ∪ adjIn F y U).card ≤ W.card + (adjIn F v U).card + 2 + (adjIn F y U).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right hP _)
    have hj' : ((P ∪ adjIn F y U).card : ℝ) ≤ W.card + ((adjIn F v U).card : ℝ) + 2 + (adjIn F y U).card :=
      by exact_mod_cast hj
    linarith only [hj', hF v hv, hF y hy, hslack]
  have pick (y : ℕ) (hy : y ∈ U) (A : Finset ℕ) (hA : A ⊆ U)
      (hmem : adjIn R y A ∈ tests R U t K) (hmany : t ≤ ((adjIn R y A).card : ℝ)) :
      ∃ z ∈ A, good z ∧ s(y,z) ∈ R \ F := by
    have hcount := hbal (adjIn R y A) hmem hmany i
    have hlt := (hforbid y hy).trans_le ((div_le_div_of_nonneg_right hmany (by norm_num : (0 : ℝ) ≤ 6)).trans hcount)
    obtain ⟨z, hz, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp hlt)
    obtain ⟨hzAdj, hzcol⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzR⟩ := Finset.mem_filter.mp hzAdj
    refine ⟨z, hzA, ⟨hzcol, fun h => hznot (Finset.mem_union_left _ h)⟩, Finset.mem_sdiff.mpr ⟨hzR, ?_⟩⟩
    exact fun h => hznot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA hzA, h⟩))
  let B := layer R U t v
  have reach (k : ℕ) : k ≤ K → ∀ y ∈ B k, good y → ∃ p, Tail (B k) (R \ F) good v (k+2) y p := by
    induction k with
    | zero =>
      intro _ y hy hg
      have hyne : y ≠ v := by rintro rfl; exact hg.2 hvP
      have ha := (Finset.mem_insert.mp hy).resolve_left hyne
      obtain ⟨hyU, hyR⟩ := Finset.mem_filter.mp ha
      have he : s(y,v) ∈ R \ F := by
        rw [Sym2.eq_swap (a := y) (b := v)]
        exact Finset.mem_sdiff.mpr ⟨hyR, fun h => hg.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyU, h⟩))))⟩
      refine ⟨[v], by simp [hyne], by simp, ?_, by simpa [pathEdges] using he, by simp, ?_⟩
      · intro z hz
        rcases (by simpa using hz : z = y ∨ z = v) with rfl | rfl
        · exact hy
        · exact Finset.mem_insert_self _ _
      · intro z hz
        rcases (by simpa using hz : z = y ∨ z = v) with rfl | rfl
        · exact Or.inr hg
        · exact Or.inl rfl
    | succ k ih =>
      intro hk y hy hg
      have hstep : B k ⊆ B (k+1) := Finset.subset_union_left
      by_cases hprev : y ∈ B k
      · obtain ⟨p, h⟩ := ih (by omega) y hprev hg
        exact ⟨p, h.nodup, h.last, fun x hx => hstep (h.inside x hx), h.edges,
          h.length_le.trans (by omega), h.safe⟩
      · have ha := (Finset.mem_union.mp hy).resolve_left hprev
        have hmany := (Finset.mem_filter.mp ha).2
        have hyU := layer_subset R U t hv (k+1) hy
        obtain ⟨z, hzB, hzg, hyz⟩ := pick y hyU (B k) (layer_subset R U t hv k)
          (mem_layer_tests R U t K hv (by omega) hyU) hmany
        obtain ⟨p, h⟩ := ih (by omega) z hzB hzg
        refine ⟨z :: p, List.nodup_cons.mpr ⟨fun hmem => hprev (h.inside _ hmem), h.nodup⟩,
          List.getLast?_cons_cons.trans h.last, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact hy
          · exact hstep (h.inside x hm)
        · rw [prepend_edges]; exact Finset.insert_subset hyz h.edges
        · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.succ_le_succ h.length_le
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Or.inr hg
          · exact h.safe x hm
  obtain ⟨z, hz, hzg, huz⟩ := pick u hu U (by rfl) (mem_degree_tests R U t K hu) huge
  obtain ⟨p, h⟩ := reach K le_rfl z (by change z ∈ layer R U t v K; rwa [hfull]) hzg
  have hunot : u ∉ z :: p := fun hm => (h.safe u hm).elim huv fun hg => hg.2 huP
  refine ⟨u :: z :: p, List.nodup_cons.mpr ⟨hunot, h.nodup⟩, rfl, List.getLast?_cons_cons.trans h.last,
    ?_, ?_, Nat.succ_le_succ h.length_le, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp (List.mem_toFinset.mp hx) with rfl | hm
    · exact hu
    · exact layer_subset R U t hv K (h.inside x hm)
  · rw [prepend_edges]; exact Finset.insert_subset huz h.edges
  · intro x hx hxu hxv
    have hg := (h.safe x ((List.mem_cons.mp hx).resolve_left hxu)).resolve_left hxv
    exact ⟨hg.1, fun hw => hg.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))⟩

end EG.Router
