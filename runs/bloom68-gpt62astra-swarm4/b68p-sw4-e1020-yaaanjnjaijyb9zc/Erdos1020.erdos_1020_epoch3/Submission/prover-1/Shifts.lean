import FormalConjecturesUtil

/-! # Shifting reduction for uniform families excluding a matching -/

namespace Erdos1020.Shifts
open Finset
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α]

/-- A matching, stated with finite edge families. -/
def HasMatching (F : Finset (Finset α)) (k : ℕ) : Prop :=
  ∃ M ⊆ F, M.card = k ∧ (M : Set (Finset α)).PairwiseDisjoint id

private lemma map_swap_pos {i j : α} {e : Finset α} (hi : i ∈ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = (e ⊔ {j}) \ {i} := by
  ext x
  by_cases hxi : x = i
  · subst x; simp [hj]
  by_cases hxj : x = j
  · subst x; simp [hxi,hi]
  simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi,hxj]

private lemma map_swap_neither {i j : α} {e : Finset α} (hi : i ∉ e) (hj : j ∉ e) :
    e.map (Equiv.swap i j).toEmbedding = e := by
  ext x
  by_cases hxi : x = i
  · subst x; simp [hi,hj]
  by_cases hxj : x = j
  · subst x; simp [hi,hj]
  simp [Finset.mem_map_equiv, Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- Ordinary two-point shifting cannot increase the matching number: if any matched edge is
new, swapping the two vertices on the entire matching recovers a matching in the old family. -/
theorem hasMatching_of_shift {i j : α} {k : ℕ} {F : Finset (Finset α)}
    (h : HasMatching (𝓒 {i} {j} F) k) : HasMatching F k := by
  classical
  obtain ⟨M,hM,hc,hd⟩ := h
  by_cases hsub : M ⊆ F
  · exact ⟨M,hsub,hc,hd⟩
  obtain ⟨a,ha,hana⟩ := Finset.not_subset.mp hsub
  have hij : i ∈ a := by simpa using UV.le_of_mem_compression_of_notMem (hM ha) hana
  have hja : j ∉ a := by simpa using UV.disjoint_of_mem_compression_of_notMem (hM ha) hana
  let f := (Equiv.swap i j).toEmbedding
  have restore (b : Finset α) (hb : b ∈ M) : b.map f ∈ F := by
    by_cases hab : b = a
    · subst b; rw [show a.map f = _ from map_swap_pos hij hja]
      exact UV.sup_sdiff_mem_of_mem_compression_of_notMem (hM ha) hana
    have hib : i ∉ b := Finset.disjoint_left.mp (hd ha hb (Ne.symm hab)) hij
    by_cases hjb : j ∈ b
    · have h : b.map f = (b ⊔ {i}) \ {j} := by
        dsimp only [f]; rw [Equiv.swap_comm]; exact map_swap_pos hjb hib
      rw [h]; exact UV.sup_sdiff_mem_of_mem_compression (hM hb) (by simpa) (by simpa)
    · rw [show b.map f = b from map_swap_neither hib hjb]
      by_contra hnot; exact hib (by simpa using UV.le_of_mem_compression_of_notMem (hM hb) hnot)
  refine ⟨M.map (Finset.mapEmbedding f).toEmbedding,?_,by simpa using hc,?_⟩
  · intro x hx; obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hx; exact restore b hb
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
    exact (Finset.disjoint_map f).mpr (hd ha hb (fun heq ↦ hxy (congrArg _ heq)))

/-- A family fixed by every shift to the left. -/
def LeftShifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → UV.IsCompressed {i} {j} F

private def weight {n : ℕ} (F : Finset (Finset (Fin n))) : ℕ :=
  ∑ e ∈ F, ∑ x ∈ e, (x : ℕ)

private lemma decreases {n : ℕ} {i j : Fin n} (hij : i < j) {F : Finset (Finset (Fin n))}
    (hne : 𝓒 {i} {j} F ≠ F) : weight (𝓒 {i} {j} F) < weight F := by
  classical
  let c : Finset (Fin n) → Finset (Fin n) := UV.compress {i} {j}
  have hunion : F.filter (c · ∈ F) ∪ F.filter (c · ∉ F) = F := filter_union_filter_not_eq _ _
  have hm : (F.filter (c · ∉ F)).Nonempty := by
    contrapose! hne
    rw [UV.compression, filter_image, show F.filter (c · ∉ F) = ∅ from hne, image_empty,
      union_empty]
    simpa [hne] using hunion
  rw [UV.compression, weight, weight, sum_union UV.compress_disjoint]
  conv_rhs => rw [← hunion]
  rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left, filter_image,
    sum_image UV.compress_injOn]
  apply sum_lt_sum_of_nonempty hm
  intro e he
  have hmove : UV.compress {i} {j} e ≠ e := by
    obtain ⟨he,hn⟩ := mem_filter.mp he; intro h; exact hn (by simpa [c,h] using he)
  unfold UV.compress at hmove ⊢
  split_ifs with h
  · have hi : i ∉ e := by simpa using h.1
    have hj : j ∈ e := by simpa using h.2
    have hneij := ne_of_lt hij
    rw [show (e ⊔ {i}) \ {j} = insert i (e.erase j) by ext; simp [sup_eq_union]; grind,
      sum_insert (by simp [hi] : i ∉ e.erase j)]
    have hsum := Finset.add_sum_erase e Fin.val hj
    have hv : i.val < j.val := hij
    omega
  · exact (hmove (if_neg h)).elim

/-- Reduction to shifted families without decreasing the number of edges or creating a matching. -/
theorem exists_leftShifted {n r k : ℕ} (F : Finset (Finset (Fin n)))
    (hr : (F : Set (Finset (Fin n))).Sized r) (hm : ¬ HasMatching F k) :
    ∃ G : Finset (Finset (Fin n)), G.card = F.card ∧ (G : Set (Finset (Fin n))).Sized r ∧
      (¬ HasMatching G k) ∧ LeftShifted G := by
  classical
  by_cases h : LeftShifted F
  · exact ⟨F,rfl,hr,hm,h⟩
  unfold LeftShifted at h
  push Not at h
  obtain ⟨i,j,hij,hij'⟩ := h
  have hwt := decreases hij hij'
  obtain ⟨G,hc,hu,hno,hs⟩ := exists_leftShifted (𝓒 {i} {j} F)
    (hr.uvCompression (by simp)) (fun hM ↦ hm (hasMatching_of_shift hM))
  exact ⟨G,hc.trans (UV.card_compression _ _ _),hu,hno,hs⟩
termination_by weight F

/-- A shifted family is closed under any injective relabelling that lowers every vertex of
one of its edges. -/
theorem LeftShifted.map_mem {n : ℕ} {F : Finset (Finset (Fin n))} (hF : LeftShifted F)
    (e : Finset (Fin n)) (he : e ∈ F) (σ : Equiv.Perm (Fin n)) (hle : ∀ x ∈ e, σ x ≤ x) :
    e.map σ.toEmbedding ∈ F := by
  classical
  by_cases hsub : e.map σ.toEmbedding ⊆ e
  · rwa [eq_of_subset_of_card_le hsub (by simp)]
  obtain ⟨y,hy,hyn⟩ := not_subset.mp hsub
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have hxy : σ x < x := lt_of_le_of_ne (hle x hx) (fun h ↦ hyn (h.symm ▸ hx))
  let τ := Equiv.swap x (σ x)
  let e' := e.map τ.toEmbedding
  have hσswap : e' = (e ⊔ {σ x}) \ {x} := map_swap_pos hx hyn
  have he' : e' ∈ F := by
    rw [hσswap, ← UV.compress_of_disjoint_of_le (by simpa : Disjoint ({σ x} : Finset _) e)
      (by simpa : ({x} : Finset _) ≤ e), ← (hF (σ x) x hxy).eq]
    exact UV.compress_mem_compression he
  have hle' : ∀ w ∈ e', (τ.trans σ) w ≤ w := by
    intro w hw; obtain ⟨z,hz,rfl⟩ := mem_map.mp hw
    change σ (τ (τ z)) ≤ τ z
    simp only [τ,Equiv.swap_apply_self]
    by_cases hz' : z = x
    · simp [hz']
    · have hnz : z ≠ σ x := fun h ↦ hyn (h ▸ hz)
      rw [Equiv.swap_apply_of_ne_of_ne hz' hnz]; exact hle _ hz
  have hrec := LeftShifted.map_mem hF e' he' (τ.trans σ) hle'
  rw [show (e'.map (τ.trans σ).toEmbedding) = e.map σ.toEmbedding by
    dsimp only [e']; rw [map_map]; congr 1
    apply Function.Embedding.ext; intro z; change σ (τ (τ z)) = σ z; simp [τ]] at hrec
  exact hrec
termination_by ∑ x ∈ e, (x : ℕ)
decreasing_by
  change (∑ w ∈ e', (w : ℕ)) < ∑ w ∈ e, (w : ℕ)
  rw [hσswap, show (e ⊔ {σ x}) \ {x} = insert (σ x) (e.erase x) by ext; simp; grind,
    sum_insert (show σ x ∉ e.erase x from fun hh ↦ hyn (mem_erase.mp hh).2)]
  have := Finset.add_sum_erase e Fin.val hx
  have : (σ x).val < x.val := hxy
  omega

/-- Scheduling unit jobs with deadlines: one distinct vertex can be assigned per job if no
prefix contains more deadlines than vertices. -/
theorem exists_prefix_allocation {n : ℕ} {I : Type*} [Fintype I] (d : I → Fin n)
    (hprefix : ∀ v : Fin n, #{j : I | d j ≤ v} ≤ v.val + 1) :
    ∃ g : I → Fin n, Function.Injective g ∧ ∀ j, g j ≤ d j := by
  classical
  let t := fun j ↦ Iic (d j)
  suffices h : ∀ s : Finset I, s.card ≤ (s.biUnion t).card by
    simpa [t] using (all_card_le_biUnion_card_iff_existsInjective' t).mp h
  intro s
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image d hs
  have hsub : s ⊆ univ.filter (fun j : I ↦ d j ≤ d i) := fun j hj ↦ mem_filter.mpr ⟨mem_univ _,hmax _ hj⟩
  calc s.card ≤ _ := card_le_card hsub
       _ ≤ (d i).val + 1 := hprefix (d i)
       _ = (t i).card := (Fin.card_Iic (d i)).symm
       _ ≤ _ := card_le_card (subset_biUnion_of_mem t hi)

/-- Feasible deadline profiles give an actual matching in a shifted family. Each job is a
choice of an edge index followed by a vertex of that edge; edges may be proposed with repetition. -/
theorem matching_of_prefix {n : ℕ} {ι : Type*} [Fintype ι] {F : Finset (Finset (Fin n))}
    (hF : LeftShifted F) (e : ι → Finset (Fin n)) (he : ∀ i, e i ∈ F)
    (hne : ∀ i, (e i).Nonempty)
    (h : ∀ v : Fin n, #{q : (i : ι) × ↥(e i) | (q.2 : Fin n) ≤ v} ≤ v.val + 1) :
    HasMatching F (Fintype.card ι) := by
  classical
  obtain ⟨g,hgi,hg⟩ := exists_prefix_allocation (fun q : (i : ι) × ↥(e i) ↦ (q.2 : Fin n)) h
  let a (i : ι) := univ.image (fun x : e i ↦ g ⟨i,x⟩)
  have ha (i : ι) : a i ∈ F := by
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : e i ↦ (x : Fin n))
      (fun x : e i ↦ g ⟨i,x⟩) Subtype.val_injective (hgi.comp sigma_mk_injective)
    have hmap : (e i).map σ.toEmbedding = a i := by
      ext x; simp only [a, mem_map, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨b,hb,hbx⟩ ↦ ⟨⟨b,hb⟩, (hσ ⟨b,hb⟩).symm.trans hbx⟩,
             fun ⟨b,hb⟩ ↦ ⟨b,b.2,(hσ b).trans hb⟩⟩
    rw [←hmap]; apply hF.map_mem _ (he i)
    intro x hx; rw [hσ ⟨x,hx⟩]; exact hg ⟨i,⟨x,hx⟩⟩
  have hd {i j : ι} (hneij : i ≠ j) : Disjoint (a i) (a j) := by
    rw [Finset.disjoint_left]; intro x hx hy
    obtain ⟨u,-,hu⟩ := mem_image.mp hx
    obtain ⟨v,-,hv⟩ := mem_image.mp hy
    exact hneij (congrArg Sigma.fst (hgi (hu.trans hv.symm)))
  have hia : Function.Injective a := by
    intro i j haij
    by_contra hij
    obtain ⟨x,hx⟩ := hne i
    have hmem : g ⟨i,⟨x,hx⟩⟩ ∈ a i := mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    exact disjoint_left.mp (hd hij) hmem (haij ▸ hmem)
  refine ⟨univ.image a,?_,by rw [card_image_of_injective _ hia,card_univ],?_⟩
  · intro x hx; obtain ⟨i,-,rfl⟩ := mem_image.mp hx; exact ha i
  · intro x hx y hy hxy
    obtain ⟨i,-,rfl⟩ := mem_image.mp hx; obtain ⟨j,-,rfl⟩ := mem_image.mp hy
    exact hd (fun h ↦ hxy (congrArg _ h))

/-- The trace of an edge family on the first `m` vertices. -/
def tracePrefix {n : ℕ} (F : Finset (Finset (Fin n))) (m : ℕ) : Finset (Finset (Fin n)) :=
  F.image (fun e ↦ e.filter (fun x ↦ x.val < m))

/-- Truncating a shifted `r`-uniform family at `r*k-1` cannot create a matching. -/
theorem matching_of_trace {n r k : ℕ} {F : Finset (Finset (Fin n))} (hr : 0 < r)
    (hF : LeftShifted F) (hu : (F : Set (Finset (Fin n))).Sized r)
    (hm : HasMatching (tracePrefix F (r*k-1)) k) : HasMatching F k := by
  classical
  obtain ⟨M,hM,hc,hd⟩ := hm
  have hex (t : M) : ∃ e ∈ F, e.filter (fun x ↦ x.val < r*k-1) = (t : Finset _) :=
    Finset.mem_image.mp (hM t.property)
  choose e he htr using hex
  have hne (i : M) : (e i).Nonempty := card_pos.mp (by rw [hu (he i)]; exact hr)
  have hctr : Fintype.card ↥M = k := by simpa using hc
  rw [←hctr]
  apply matching_of_prefix hF e he hne
  intro v
  by_cases hv : r*k ≤ v.val+1
  · have hσ : Fintype.card ((i : ↥M) × ↥(e i)) = r*k := by
      simp [Fintype.card_sigma,hc,hu (he _),Nat.mul_comm]
    exact (Finset.card_le_univ _).trans (hσ ▸ hv)
  let P : Finset ((i : ↥M) × ↥(e i)) := univ.filter (fun q ↦ (q.2 : Fin n) ≤ v)
  let d := fun q : (i : ↥M) × ↥(e i) ↦ (q.2 : Fin n)
  have hmem {q : (i : ↥M) × ↥(e i)} (hq : q ∈ P) : d q ∈ (q.1 : Finset _) := by
    rw [←htr q.1]
    have hl : (d q).val ≤ v.val := (mem_filter.mp hq).2
    exact mem_filter.mpr ⟨q.2.2,by omega⟩
  have hinj : Set.InjOn d (P : Set ((i : ↥M) × ↥(e i))) := by
    rintro ⟨i,x⟩ hx ⟨j,y⟩ hy hxy
    have hij : i = j := by
      by_contra hne
      have hd' := hd i.prop j.prop (fun hij ↦ hne (Subtype.ext hij))
      exact disjoint_left.mp hd' (hmem hx) (hxy ▸ hmem hy)
    subst j
    have : x = y := Subtype.ext hxy
    subst y; rfl
  have hsub : P.image d ⊆ Iic v := by
    intro x hx; obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_Iic.mpr (mem_filter.mp hq).2
  change P.card ≤ _
  rw [←Fin.card_Iic,←card_image_of_injOn hinj]
  exact card_le_card hsub

end Erdos1020.Shifts
