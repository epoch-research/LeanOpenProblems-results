import FormalConjecturesUtil

/-!
# Role-separated packing of finite path families

Three vertex colors separate the endpoint and interior roles. Inside one color-correct
subfamily it remains only to avoid repeated interior vertices and repeated endpoint pairs.
-/

namespace Erdos571

open Classical in
/-- Overwriting the colors on a tuple forces the prescribed roles. Recording the `k+2`
original colors makes this operation injective, bounding the loss by `3 ^ (k + 2)`. -/
private theorem pdPack_fixed {V : Type*} [Fintype V] {k : ℕ}
    (x y : V) (m : Fin k → V) (hxy : x ≠ y) (hm : ∀ p, m p ≠ x ∧ m p ≠ y) :
    Fintype.card (V → Fin 3) ≤ 3 ^ (k + 2) * (Finset.univ.filter
      (fun c : V → Fin 3 ↦ c x = 0 ∧ c y = 1 ∧ ∀ p, c (m p) = 2)).card := by
  classical
  let T := Finset.univ.filter (fun c : V → Fin 3 ↦ c x = 0 ∧ c y = 1 ∧ ∀ p, c (m p) = 2)
  let paint (c : V → Fin 3) (v : V) : Fin 3 :=
    if v = x then 0 else if v = y then 1 else if v ∈ Set.range m then 2 else c v
  let record (c : V → Fin 3) : Fin 3 × Fin 3 × (Fin k → Fin 3) := (c x, c y, c ∘ m)
  have hpaint (c : V → Fin 3) : paint c ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun p ↦ ?_⟩
    · simp [paint]
    · simp [paint, hxy.symm]
    · simp [paint, (hm p).1, (hm p).2]
  have hinj : Function.Injective (fun c : V → Fin 3 ↦ (record c, paint c)) := by
    intro c d h
    have hr := congrArg Prod.fst h
    have hp := congrArg Prod.snd h
    funext v
    by_cases hx : v = x
    · subst v; exact congrArg Prod.fst hr
    by_cases hy : v = y
    · subst v; exact congrArg (fun t ↦ t.2.1) hr
    by_cases hv : v ∈ Set.range m
    · obtain ⟨p, rfl⟩ := hv
      exact congrArg (fun t ↦ t.2.2 p) hr
    · change paint c = paint d at hp
      simpa only [paint, if_neg hx, if_neg hy, if_neg hv] using congrFun hp v
  calc Fintype.card (V → Fin 3)
      = (Finset.univ : Finset (V → Fin 3)).card := Finset.card_univ.symm
    _ ≤ (Finset.univ ×ˢ T : Finset ((Fin 3 × Fin 3 × (Fin k → Fin 3)) × (V → Fin 3))).card :=
      Finset.card_le_card_of_injOn _
        (fun c _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, hpaint c⟩) hinj.injOn
    _ = _ := by
      rw [Finset.card_product, Finset.card_univ]
      apply congrArg (· * T.card)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
      ring

open Classical in
/-- Double-count the incidence relation `R`. If at least a `1/D` fraction of all colors
is available for every index, some coloring is available for a `1/D` fraction of indices. -/
private theorem pdPack_average {ι γ : Type*} [Fintype ι] [Fintype γ] [Nonempty γ]
    (R : γ → ι → Prop) (D : ℕ)
    (h : ∀ i, Fintype.card γ ≤ D * (Finset.univ.filter (fun c ↦ R c i)).card) :
    ∃ c, Fintype.card ι ≤ D * (Finset.univ.filter (R c)).card := by
  classical
  have swap : ∑ i, (Finset.univ.filter (fun c ↦ R c i)).card =
      ∑ c, (Finset.univ.filter (R c)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hav : ∑ _c : γ, Fintype.card ι ≤ ∑ c, D * (Finset.univ.filter (R c)).card := calc
    _ = ∑ _i : ι, Fintype.card γ := by simp [Nat.mul_comm]
    _ ≤ ∑ i, D * (Finset.univ.filter (fun c ↦ R c i)).card := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by rw [← Finset.mul_sum, swap, Finset.mul_sum]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hav
  exact ⟨c, hc⟩

/-- A maximum independent subset covers the original set by its closed conflict
neighborhoods, so selecting it costs at most their maximum cardinality. -/
private theorem pdPack_select {ι : Type*} (T : Finset ι) (N : ι → Finset ι) (D : ℕ)
    (hr : ∀ i, i ∈ N i) (hs : ∀ i j, j ∈ N i → i ∈ N j) (hD : ∀ i, (N i).card ≤ D) :
    ∃ S ⊆ T, T.card ≤ D * S.card ∧ ∀ i ∈ S, ∀ j ∈ S, j ∈ N i → i = j := by
  classical
  let F : Finset (Finset ι) := T.powerset.filter fun (S : Finset ι) ↦
    (S : Set ι).Pairwise (fun i j ↦ j ∉ N i)
  have hne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨S, hS, hmax⟩ := F.exists_max_image Finset.card hne
  obtain ⟨hST', hind⟩ := Finset.mem_filter.mp hS
  have hST := Finset.mem_powerset.mp hST'
  have hcover : T ⊆ S.biUnion N := by
    intro i hi
    by_contra hn
    have hnew (j : ι) (hj : j ∈ S) : i ∉ N j := fun h ↦ hn (Finset.mem_biUnion.mpr ⟨j, hj, h⟩)
    have hnot : i ∉ S := fun h ↦ hnew i h (hr i)
    have hins : insert i S ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hST), ?_⟩
      rw [Finset.coe_insert]
      exact hind.insert fun j hj _ ↦ ⟨fun h ↦ hnew j hj (hs i j h), hnew j hj⟩
    have hh := hmax (insert i S) hins
    rw [Finset.card_insert_of_notMem hnot] at hh
    omega
  refine ⟨S, hST, ?_, ?_⟩
  · calc T.card ≤ (S.biUnion N).card := Finset.card_le_card hcover
      _ ≤ S.card * D := Finset.card_biUnion_le_card_mul S N D (fun i _ ↦ hD i)
      _ = D * S.card := Nat.mul_comm ..
  · intro i hi j hj hn
    by_contra hij
    exact hind hi hj hij hn

open Classical in
/-- Thin a family to avoid duplicate endpoint pairs and shared interior vertices.
There is one endpoint-pair fiber and at most `k*k` interior fibers to avoid per index. -/
private theorem pdPack_thin {ι V : Type*} [Fintype ι] {k B : ℕ}
    (a b : ι → V) (mid : ι → Fin k → V)
    (hBmid : ∀ (p : Fin k) (v : V), (Finset.univ.filter (fun i ↦ mid i p = v)).card ≤ B)
    (hBpair : ∀ (u v : V), (Finset.univ.filter (fun i ↦ a i = u ∧ b i = v)).card ≤ B)
    (T : Finset ι) :
    ∃ S ⊆ T, T.card ≤ (2 + B * (k + 1) ^ 2) * S.card ∧ ∀ i ∈ S, ∀ j ∈ S,
      ((a i = a j ∧ b i = b j) ∨ ∃ p q, mid i p = mid j q) → i = j := by
  classical
  let P (i : ι) := Finset.univ.filter fun j ↦ a j = a i ∧ b j = b i
  let M (i : ι) (t : Fin k × Fin k) := Finset.univ.filter fun j ↦ mid j t.2 = mid i t.1
  let N (i : ι) := P i ∪ Finset.univ.biUnion (M i)
  have hmem (i j : ι) : j ∈ N i ↔ (a j = a i ∧ b j = b i) ∨ ∃ p q, mid j q = mid i p := by
    simp [N, P, M]
  have hr (i : ι) : i ∈ N i := (hmem i i).mpr (.inl ⟨rfl, rfl⟩)
  have hs (i j : ι) (h : j ∈ N i) : i ∈ N j := by
    rcases (hmem i j).mp h with ⟨ha, hb⟩ | ⟨p, q, he⟩
    · exact (hmem j i).mpr (.inl ⟨ha.symm, hb.symm⟩)
    · exact (hmem j i).mpr (.inr ⟨q, p, he.symm⟩)
  have hD (i : ι) : (N i).card ≤ 2 + B * (k + 1) ^ 2 := calc
    _ ≤ (P i).card + (Finset.univ.biUnion (M i)).card := Finset.card_union_le _ _
    _ ≤ B + (Finset.univ : Finset (Fin k × Fin k)).card * B := add_le_add (hBpair (a i) (b i))
      (Finset.card_biUnion_le_card_mul _ _ _ fun t _ ↦ hBmid t.2 (mid i t.1))
    _ ≤ _ := by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring_nf; omega
  obtain ⟨S, hST, hsize, hind⟩ := pdPack_select T N _ hr hs hD
  refine ⟨S, hST, hsize, fun i hi j hj h ↦ ?_⟩
  apply hind i hi j hj
  rcases h with ⟨ha, hb⟩ | ⟨p, q, he⟩
  · exact (hmem i j).mpr (.inl ⟨ha.symm, hb.symm⟩)
  · exact (hmem i j).mpr (.inr ⟨p, q, he.symm⟩)

open Classical in
/-- A dense packing of role-separated tuples. The two endpoint sets and the set of
all interiors are pairwise disjoint; each interior vertex is used in just one slot,
and each ordered endpoint pair occurs just once. -/
lemma pd_packing {ι V : Type*} [Fintype ι] [Fintype V] {k B : ℕ}
    (a b : ι → V) (mid : ι → Fin k → V)
    (hab : ∀ i, a i ≠ b i)
    (hmab : ∀ i p, mid i p ≠ a i ∧ mid i p ≠ b i)
    (hmid : ∀ i, Function.Injective (mid i))
    (hBmid : ∀ (p : Fin k) (v : V), (Finset.univ.filter (fun i ↦ mid i p = v)).card ≤ B)
    (hBpair : ∀ (u v : V), (Finset.univ.filter (fun i ↦ a i = u ∧ b i = v)).card ≤ B) :
    ∃ S : Finset ι, Fintype.card ι ≤ (3 ^ (k + 2) * (2 + B * (k + 1) ^ 2)) * S.card ∧
      ∀ i ∈ S, ∀ j ∈ S, a i ≠ b j ∧
        (∀ p, a i ≠ mid j p ∧ b i ≠ mid j p) ∧
        (∀ p q, mid i p = mid j q → i = j ∧ p = q) ∧
        (a i = a j → b i = b j → i = j) := by
  classical
  let R (c : V → Fin 3) (i : ι) : Prop := c (a i) = 0 ∧ c (b i) = 1 ∧ ∀ p, c (mid i p) = 2
  obtain ⟨c, hc⟩ := pdPack_average R (3 ^ (k + 2)) fun i ↦ by
    convert! pdPack_fixed (a i) (b i) (mid i) (hab i) (hmab i)
  obtain ⟨S, hST, hsize, hind⟩ := pdPack_thin a b mid hBmid hBpair (Finset.univ.filter (R c))
  refine ⟨S, ?_, ?_⟩
  · calc Fintype.card ι ≤ 3 ^ (k + 2) * (Finset.univ.filter (R c)).card := by convert! hc
      _ ≤ 3 ^ (k + 2) * ((2 + B * (k + 1) ^ 2) * S.card) := Nat.mul_le_mul_left _ hsize
      _ = _ := (Nat.mul_assoc ..).symm
  · intro i hi j hj
    obtain ⟨hia, hib, _⟩ := (Finset.mem_filter.mp (hST hi)).2
    obtain ⟨_, hjb, hjm⟩ := (Finset.mem_filter.mp (hST hj)).2
    refine ⟨?_, fun p ↦ ⟨?_, ?_⟩, ?_, fun ha hb ↦ hind i hi j hj (.inl ⟨ha, hb⟩)⟩
    · exact fun e ↦ (by decide : (0 : Fin 3) ≠ 1) (hia.symm.trans ((congrArg c e).trans hjb))
    · exact fun e ↦ (by decide : (0 : Fin 3) ≠ 2) (hia.symm.trans ((congrArg c e).trans (hjm p)))
    · exact fun e ↦ (by decide : (1 : Fin 3) ≠ 2) (hib.symm.trans ((congrArg c e).trans (hjm p)))
    · intro p q he
      obtain rfl := hind i hi j hj (.inr ⟨p, q, he⟩)
      exact ⟨rfl, hmid _ he⟩

end Erdos571
