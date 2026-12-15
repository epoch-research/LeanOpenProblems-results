import Mathlib

/-!
# Sparse recoloring

Choose a label in `Fin T` independently at each relevant vertex. Labels 0 and 1
prescribe the corresponding color; all other labels retain the base color.
We work with cardinalities of finite sets of labelings, counting prescriptions
by overwriting the coordinates of one edge at a time.
-/

namespace E138

open Finset

namespace Sparse

open Function

variable {H : Type} [DecidableEq H] {T : ℕ}

/-- Membership in `S` is preserved under arbitrary changes on `e`. -/
private def FreeOn (S : Finset (H → Fin T)) (e : Finset H) : Prop :=
  ∀ σ ∈ S, ∀ u : e → Fin T, updateFinset σ e u ∈ S

/-- Even for infinite `H`, it suffices to randomize on a finite set of vertices. -/
private lemma exists_sample (s : Finset H) (hT : 0 < T) :
    ∃ Ω : Finset (H → Fin T), Ω.Nonempty ∧ ∀ e ⊆ s, FreeOn Ω e := by
  classical
  let d : H → Fin T := fun _ => ⟨0, hT⟩
  refine ⟨univ.image (fun v : s → Fin T => updateFinset d s v),
    ⟨d, mem_image.mpr ⟨s.restrict d, mem_univ _, updateFinset_restrict d⟩⟩, ?_⟩
  intro e he σ hσ u
  obtain ⟨v, _, rfl⟩ := mem_image.mp hσ
  refine mem_image.mpr ⟨s.restrict (updateFinset (updateFinset d s v) e u), mem_univ _, ?_⟩
  funext x
  by_cases hx : x ∈ s
  · simp [restrict, updateFinset, hx]
  · have hxe : x ∉ e := fun h => hx (he h)
    simp [updateFinset, hx, hxe]

/-- A labeling in `S` is equivalent to one with restriction `p`, together with
its original labels on `e`. Thus a proportion `T⁻¹ ^ #e` realizes `p`. -/
private lemma card_match (hT : 0 < T) {S : Finset (H → Fin T)} {e : Finset H}
    (hs : FreeOn S e) (p : e → Fin T) :
    (#{σ ∈ S | e.restrict σ = p} : ℝ) = #S * (T : ℝ)⁻¹ ^ #e := by
  let B := {σ ∈ S | e.restrict σ = p}
  have hcount : #(B ×ˢ (univ : Finset (e → Fin T))) = #S := by
    refine card_bij' (fun z _ => updateFinset z.1 e z.2)
      (fun σ _ => (updateFinset σ e p, e.restrict σ)) ?_ ?_ ?_ ?_
    · intro z hz
      exact hs _ (mem_filter.mp (mem_product.mp hz).1).1 _
    · intro σ hσ
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hs σ hσ p, restrict_updateFinset σ p⟩, mem_univ _⟩
    · rintro ⟨σ, u⟩ hz
      have h : e.restrict σ = p := (mem_filter.mp (mem_product.mp hz).1).2
      simp only [updateFinset_updateFinset_of_subset subset_rfl, ← h, updateFinset_restrict,
        restrict_updateFinset]
    · intro σ _
      rw [updateFinset_updateFinset_of_subset subset_rfl, updateFinset_restrict]
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcount
  rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity)]
  exact_mod_cast hcount

/-- For disjoint edges the proportions of missing a prescribed label multiply.
Indeed, missing all the other edges leaves us free to change the current one. -/
private lemma card_miss (hT : 0 < T) (Ω : Finset (H → Fin T)) (a : Fin T)
    (f : Finset (Finset H)) (hΩ : ∀ e ∈ f, FreeOn Ω e)
    (hd : (f : Set (Finset H)).PairwiseDisjoint id) :
    (#{σ ∈ Ω | ∀ e ∈ f, e.restrict σ ≠ fun _ => a} : ℝ) =
      #Ω * ∏ e ∈ f, (1 - (T : ℝ)⁻¹ ^ #e) := by
  induction f using Finset.induction_on with
  | empty => simp
  | @insert e f he ih =>
    rw [forall_mem_insert] at hΩ
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (show e ∉ (f : Set _) from he)] at hd
    let S := {σ ∈ Ω | ∀ d ∈ f, d.restrict σ ≠ fun _ => a}
    have hs : FreeOn S e := by
      intro σ hσ u
      obtain ⟨hσ, hn⟩ := mem_filter.mp hσ
      refine mem_filter.mpr ⟨hΩ.1 σ hσ u, fun d hd' => ?_⟩
      have h : d.restrict (updateFinset σ e u) = d.restrict σ := by
        funext x
        have hx : x.val ∉ e := disjoint_right.mp (hd.2 d hd') x.prop
        simp [restrict, updateFinset, hx]
      rw [h]
      exact hn d hd'
    have heq : {σ ∈ Ω | ∀ d ∈ insert e f, d.restrict σ ≠ fun _ => a} =
        {σ ∈ S | e.restrict σ ≠ fun _ => a} := by
      unfold S
      rw [filter_filter]
      exact filter_congr fun _ _ => (forall_mem_insert _ _ _).trans and_comm
    have hfail : (#{σ ∈ S | e.restrict σ ≠ fun _ => a} : ℝ) =
        #S * (1 - (T : ℝ)⁻¹ ^ #e) := by
      rw [mul_sub, mul_one, ← card_match hT hs (fun _ => a)]
      apply eq_sub_of_add_eq'
      exact_mod_cast card_filter_add_card_filter_not (s := S) (fun σ => e.restrict σ = fun _ => a)
    have hrest : (#S : ℝ) = #Ω * ∏ d ∈ f, (1 - (T : ℝ)⁻¹ ^ #d) := ih hΩ.2 hd.1
    rw [heq, hfail, hrest, prod_insert he]
    ring

omit [DecidableEq H] in
private lemma miss_prod_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {f : Finset (Finset H)} {l R : ℕ} (hl : l ≤ #f) (hR : ∀ e ∈ f, #e ≤ R) :
    ∏ e ∈ f, (1 - p ^ #e) ≤ (1 - p ^ R) ^ l := by
  calc
    _ ≤ ∏ _e ∈ f, (1 - p ^ R) :=
      prod_le_prod (fun _ _ => sub_nonneg.mpr (pow_le_one₀ hp hp'))
        (fun e he => sub_le_sub_left (pow_le_pow_of_le_one hp hp' (hR e he)) 1)
    _ ≤ _ := by
      rw [prod_const]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr (pow_le_one₀ hp hp'))
        (sub_le_self _ (pow_nonneg hp _)) hl

/-- Union bound, with a real upper bound on the size of each event. -/
private lemma union_bound {ι α : Type} [DecidableEq α] (s : Finset ι) (B : ι → Finset α)
    (r : ℝ) (h : ∀ i ∈ s, (#(B i) : ℝ) ≤ r) : (#(s.biUnion B) : ℝ) ≤ #s * r := by
  calc
    _ ≤ ∑ i ∈ s, (#(B i) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ _ := by simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h

private def recolor (b : Fin 2) (i : Fin T) : Fin 2 :=
  if h : i.val < 2 then i.castLT h else b

private lemma recolor_castLE (hT : 2 ≤ T) (b a : Fin 2) :
    recolor b (a.castLE hT) = a :=
  dif_pos (show (a.castLE hT).val < 2 from a.isLt)

private lemma label_of_change (hT : 2 ≤ T) {b : Fin 2} {i : Fin T}
    (h : recolor b i ≠ b) : i = b.rev.castLE hT := by
  unfold recolor at h
  split at h
  · apply Fin.ext
    have hval : i.val ≠ b.val := fun h' => h (Fin.ext h')
    rw [Fin.val_castLE, Fin.val_rev]
    omega
  · exact (h rfl).elim

end Sparse

open Sparse

/-- Recolor so that no edge of `A` changes everywhere, while every packing
in `F` contains a monochromatic edge of each color. -/
theorem sparse_recolor {H : Type} [DecidableEq H] (base : H → Fin 2)
    (A : Finset (Finset H)) (F : Finset (Finset (Finset H)))
    (m l T R : ℕ) (hT : 2 ≤ T)
    (hA : ∀ e ∈ A, m ≤ #e)
    (hF : ∀ f ∈ F, l ≤ #f ∧ (∀ e ∈ f, #e ≤ R) ∧ (f : Set (Finset H)).PairwiseDisjoint id)
    (hbound : (#A : ℝ) * ((T : ℝ)⁻¹)^m +
      2 * (#F : ℝ) * (1 - ((T : ℝ)⁻¹)^R)^l < 1) :
    ∃ c : H → Fin 2,
      (∀ e ∈ A, ∃ x ∈ e, c x = base x) ∧
      (∀ f ∈ F, ∀ a : Fin 2, ∃ e ∈ f, ∀ x ∈ e, c x = a) := by
  let : DecidableEq (H → Fin T) := Classical.typeDecidableEq _
  have hT0 : 0 < T := by omega
  let p := (T : ℝ)⁻¹
  have hp : 0 ≤ p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hp' : p ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hT0)
  obtain ⟨Ω, hΩ, hfree⟩ := exists_sample
    (A.biUnion id ∪ F.biUnion (fun f => f.biUnion id)) hT0

  -- A change everywhere on an edge requires one specific labeling of it.
  let B := A.biUnion fun e => {σ ∈ Ω | e.restrict σ = fun x : e => (base x).rev.castLE hT}
  have hB : (#B : ℝ) ≤ #A * (#Ω * p ^ m) := by
    apply union_bound
    intro e he
    have hΩe := hfree e ((subset_biUnion_of_mem id he).trans subset_union_left)
    rw [card_match hT0 hΩe]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp hp' (hA e he)) (Nat.cast_nonneg _)

  -- It suffices to rule out every pair (color, packing) with no edge forced to that color.
  let I := (univ : Finset (Fin 2)) ×ˢ F
  let C := I.biUnion fun z =>
    {σ ∈ Ω | ∀ e ∈ z.2, e.restrict σ ≠ fun _ => z.1.castLE hT}
  have hC : (#C : ℝ) ≤ #I * (#Ω * (1 - p ^ R) ^ l) := by
    apply union_bound
    rintro ⟨a, f⟩ hz
    have hf : f ∈ F := (mem_product.mp hz).2
    obtain ⟨hl, hR, hd⟩ := hF f hf
    have hΩf : ∀ e ∈ f, FreeOn Ω e := by
      intro e he
      apply hfree
      exact (subset_biUnion_of_mem id he).trans
        ((subset_biUnion_of_mem (fun g => g.biUnion id) hf).trans subset_union_right)
    refine (card_miss hT0 Ω (a.castLE hT) f hΩf hd).le.trans ?_
    exact mul_le_mul_of_nonneg_left (miss_prod_le hp hp' hl hR) (Nat.cast_nonneg _)

  have hbad : #(B ∪ C) < #Ω := by
    rw [show (#I : ℝ) = 2 * (#F : ℝ) by simp [I]] at hC
    apply (Nat.cast_lt (α := ℝ)).mp
    calc
      _ ≤ (#B : ℝ) + #C := by exact_mod_cast card_union_le B C
      _ ≤ _ := add_le_add hB hC
      _ = (#A * p ^ m + 2 * (#F : ℝ) * (1 - p ^ R) ^ l) * #Ω := by ring
      _ < _ := mul_lt_of_lt_one_left (by exact_mod_cast card_pos.mpr hΩ) hbound
  obtain ⟨σ, hσ, hgood⟩ := exists_mem_notMem_of_card_lt_card hbad
  rw [mem_union, not_or] at hgood
  refine ⟨fun x => recolor (base x) (σ x), ?_, ?_⟩
  · intro e he
    by_contra! h
    refine hgood.1 (mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hσ, ?_⟩⟩)
    funext x
    exact label_of_change hT (h x x.prop)
  · intro f hf a
    by_contra! h
    refine hgood.2 (mem_biUnion.mpr ⟨(a, f), mem_product.mpr ⟨mem_univ _, hf⟩,
      mem_filter.mpr ⟨hσ, ?_⟩⟩)
    intro e he heq
    obtain ⟨x, hx, hne⟩ := h e he
    have hσx : σ x = a.castLE hT := congrFun heq ⟨x, hx⟩
    exact hne (by rw [hσx, recolor_castLE])

end E138
