import Submission.SCDefs

/-! # Greedy packing of lifted templates

On consuming a template, exactly one asset is removed for each of its types. Thus
its removal does not change the discrepancy in any column. If no template can
be consumed, every remaining template contains a type of stock at most `t`.
-/

namespace EG.SC

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

private def stock (A : Finset (V × Sym2 V)) (p : Sym2 V) : ℕ :=
  (A.filter (fun a ↦ a.2 = p)).card

private def demand (T : Finset V) (C : V → Finset (Sym2 V)) (p : Sym2 V) : ℕ :=
  (T.filter (fun r ↦ p ∈ C r)).card

private def Balanced (A : Finset (V × Sym2 V)) (T : Finset V) (C : V → Finset (Sym2 V))
    (K : Finset (Sym2 V)) (J : ℕ) : Prop :=
  ∀ p ∈ K, stock A p ≤ demand T C p + J ∧ demand T C p ≤ stock A p + J

/-- For a single type, distinct assets have distinct rows. Since at most `t` rows
have already been used, a type with stock greater than `t` admits a fresh row. -/
private theorem choose_rows (r : V) (A : Finset (V × Sym2 V)) (P : Finset (Sym2 V)) (t : ℕ)
    (hsize : P.card ≤ t) (havail : ∀ p ∈ P, t < stock A p) :
    ∃ f : Sym2 V → V, Set.InjOn f (P : Set _) ∧ ∀ p ∈ P, (f p, p) ∈ A := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ r, by simp, by simp⟩
  | @insert p P hp ih =>
    have hP := Finset.subset_insert p P
    have hsize' := (Finset.card_le_card hP).trans hsize
    obtain ⟨f, hi, hf⟩ := ih hsize' (fun q hq ↦ havail q (hP hq))
    let B := A.filter (fun a ↦ a.2 = p)
    have hinj : Set.InjOn Prod.fst (B : Set (V × Sym2 V)) := by
      intro a ha b hb hab
      exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hlt : (P.image f).card < (B.image Prod.fst).card := calc
      (P.image f).card ≤ P.card := Finset.card_image_le
      _ ≤ t := hsize'
      _ < B.card := havail p (Finset.mem_insert_self _ _)
      _ = _ := (Finset.card_image_of_injOn hinj).symm
    obtain ⟨v, hv, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hvA : (v, p) ∈ A := by
      obtain ⟨⟨v', p'⟩, hb, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨ha, he⟩ := Finset.mem_filter.mp hb
      change p' = p at he
      exact he ▸ ha
    let g (q : Sym2 V) := if q = p then v else f q
    have hgp : g p = v := by simp [g]
    have hg {q : Sym2 V} (hq : q ∈ P) : g q = f q := if_neg (fun e : q = p ↦ hp (e ▸ hq))
    refine ⟨g, ?_, ?_⟩
    · rw [Finset.coe_insert, Set.injOn_insert hp]
      constructor
      · intro q hq u hu he
        exact hi hq hu (by simpa only [hg hq, hg hu] using he)
      · rintro ⟨q, hq, he⟩
        exact hfresh (Finset.mem_image.mpr ⟨q, hq, (hg hq).symm.trans (he.trans hgp)⟩)
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa only [hgp] using hvA
      · simpa only [hg hq] using hf q hq

/-- Consuming a template subtracts the same indicator from both sides of the balance. -/
private theorem stock_remove {A : Finset (V × Sym2 V)} {P : Finset (Sym2 V)} {f : Sym2 V → V}
    (hs : selection P f ⊆ A) (p : Sym2 V) :
    stock (A \ selection P f) p + (if p ∈ P then 1 else 0) = stock A p := by
  have hsel : stock (selection P f) p = (if p ∈ P then 1 else 0) := by
    by_cases hp : p ∈ P <;> simp [stock, selection, Finset.filter_image, Finset.filter_eq', hp]
  rw [← hsel]
  unfold stock
  have he : ((A \ selection P f).filter (fun a ↦ a.2 = p)) =
      (A.filter (fun a ↦ a.2 = p)) \ ((selection P f).filter (fun a ↦ a.2 = p)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset_filter _ hs)

private theorem demand_erase {T : Finset V} {r : V} (hr : r ∈ T) (C : V → Finset (Sym2 V))
    (p : Sym2 V) : demand (T.erase r) C p + (if p ∈ C r then 1 else 0) = demand T C p := by
  unfold demand
  rw [Finset.filter_erase]
  by_cases hp : p ∈ C r
  · rw [if_pos hp]
    exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hr, hp⟩)
  · have hnot : r ∉ T.filter (fun s ↦ p ∈ C s) := by simp [hp]
    rw [if_neg hp, Finset.erase_eq_of_notMem hnot, add_zero]

private theorem balanced_remove {A : Finset (V × Sym2 V)} {T : Finset V} {C : V → Finset (Sym2 V)}
    {K : Finset (Sym2 V)} {J : ℕ} {r : V} {f : Sym2 V → V} (hbal : Balanced A T C K J)
    (hr : r ∈ T) (hs : selection (C r) f ⊆ A) :
    Balanced (A \ selection (C r) f) (T.erase r) C K J := by
  intro p hp
  have h := hbal p hp
  have hs' := stock_remove hs p
  have hd' := demand_erase hr C p
  omega

/-- A split of the inventory into assets of one template and the rest is also
an edge-disjoint split of the actual graph. -/
private theorem cost_split {A S : Finset (V × Sym2 V)} (hs : S ⊆ A)
    (hsep : (A : Set (V × Sym2 V)).PairwiseDisjoint legs) :
    cost (A.biUnion legs) ≤ cost (S.biUnion legs) + cost ((A \ S).biUnion legs) := by
  have hE : A.biUnion legs = S.biUnion legs ∪ (A \ S).biUnion legs := by
    rw [← Finset.union_biUnion, Finset.union_sdiff_of_subset hs]
  rw [hE]
  apply cost_union_le
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  obtain ⟨hbA, hbS⟩ := Finset.mem_sdiff.mp hb
  exact hsep (hs ha) hbA (fun e ↦ hbS (e ▸ ha))

/-- Count all demands by summing the sizes of the templates rather than the
sizes of the columns. -/
private theorem total_demand_le (T : Finset V) (C : V → Finset (Sym2 V)) (K : Finset (Sym2 V))
    (t : ℕ) (hK : ∀ r ∈ T, C r ⊆ K) (ht : ∀ r ∈ T, (C r).card ≤ t) :
    (∑ p ∈ K, demand T C p) ≤ T.card * t := calc
  (∑ p ∈ K, demand T C p) = ∑ p ∈ K, ∑ r ∈ T, if p ∈ C r then 1 else 0 := by simp [demand]
  _ = ∑ r ∈ T, ∑ p ∈ K, if p ∈ C r then 1 else 0 := Finset.sum_comm
  _ = ∑ r ∈ T, (C r).card := Finset.sum_congr rfl fun r hr ↦ (Finset.card_eq_sum_ite (hK r hr)).symm
  _ ≤ ∑ _r ∈ T, t := Finset.sum_le_sum ht
  _ = T.card * t := by simp

/-- Every blocked template hits a low-stock column. There are at most `t+J`
templates through each such column, by balance. -/
private theorem blocked_cost (A : Finset (V × Sym2 V)) (T : Finset V) (C : V → Finset (Sym2 V))
    (K : Finset (Sym2 V)) (t J : ℕ) (hA : ∀ a ∈ A, a.2 ∈ K)
    (hK : ∀ r ∈ T, C r ⊆ K) (ht : ∀ r ∈ T, (C r).card ≤ t) (hbal : Balanced A T C K J)
    (hblock : ∀ r ∈ T, ∃ p ∈ C r, stock A p ≤ t) :
    cost (A.biUnion legs) ≤ 2 * K.card * (J + (J + t + 1) * t) := by
  let B := K.filter (fun p ↦ stock A p ≤ t)
  have hcover : T ⊆ B.biUnion (fun p ↦ T.filter (fun r ↦ p ∈ C r)) := by
    intro r hr
    obtain ⟨p, hp, hs⟩ := hblock r hr
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hK r hr hp, hs⟩,
      Finset.mem_filter.mpr ⟨hr, hp⟩⟩
  have hT : T.card ≤ K.card * (J + t + 1) := calc
    T.card ≤ _ := Finset.card_le_card hcover
    _ ≤ B.card * (J + t + 1) := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro p hp
      obtain ⟨hpK, hl⟩ := Finset.mem_filter.mp hp
      have hb := (hbal p hpK).2
      change demand T C p ≤ J + t + 1
      omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hcount : A.card ≤ K.card * (J + (J + t + 1) * t) := calc
    A.card = ∑ p ∈ K, stock A p := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hA
    _ ≤ ∑ p ∈ K, (demand T C p + J) := Finset.sum_le_sum fun p hp ↦ (hbal p hp).1
    _ = (∑ p ∈ K, demand T C p) + K.card * J := by simp [Finset.sum_add_distrib]
    _ ≤ (K.card * (J + t + 1)) * t + K.card * J := Nat.add_le_add_right
      ((total_demand_le T C K t hK ht).trans (Nat.mul_le_mul_right t hT)) _
    _ = _ := by ring
  calc
    cost (A.biUnion legs) ≤ (A.biUnion legs).card := cost_le_card _
    _ ≤ A.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ (by
      intro a _
      calc
        (legs a).card ≤ a.2.toFinset.card := Finset.card_image_le
        _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide)
    _ ≤ (K.card * (J + (J + t + 1) * t)) * 2 := Nat.mul_le_mul_right 2 hcount
    _ = _ := by ring

/-- Pack lifted templates at unit cost and pay for the residual assets by their
single edges. The error term is independent of the number of templates. -/
theorem pack_cost {V : Type*} [DecidableEq V] (A : Finset (V × Sym2 V)) (T : Finset V)
    (C : V → Finset (Sym2 V)) (K : Finset (Sym2 V)) (t J : ℕ)
    (hA : ∀ a ∈ A, a.2 ∈ K) (hsep : (A : Set (V × Sym2 V)).PairwiseDisjoint legs)
    (hK : ∀ r ∈ T, C r ⊆ K) (ht : ∀ r ∈ T, (C r).card ≤ t)
    (hbal : ∀ p ∈ K,
      let a := (A.filter (fun a ↦ a.2 = p)).card
      let b := (T.filter (fun r ↦ p ∈ C r)).card
      a ≤ b + J ∧ b ≤ a + J)
    (hlift : ∀ r ∈ T, ∀ (f : Sym2 V → V), Set.InjOn f (C r : Set _) →
      selection (C r) f ⊆ A → Good ((selection (C r) f).biUnion legs)) :
    cost (A.biUnion legs) ≤ T.card + 2 * K.card * (J + (J + t + 1) * t) := by
  classical
  change Balanced A T C K J at hbal
  induction T using Finset.eraseInduction generalizing A with | H T ih =>
  by_cases hready : ∃ r ∈ T, ∀ p ∈ C r, t < stock A p
  · obtain ⟨r, hr, havail⟩ := hready
    obtain ⟨f, hi, hf⟩ := choose_rows r A (C r) t (ht r hr) havail
    let S := selection (C r) f
    have hs : S ⊆ A := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
      exact hf p hp
    have hR : A \ S ⊆ A := Finset.sdiff_subset
    have hT : T.erase r ⊆ T := Finset.erase_subset _ _
    have hgood : cost (S.biUnion legs) ≤ 1 := cost_le_one_of_good (hlift r hr f hi hs)
    have hrest := ih r hr (A \ S) (fun a ha ↦ hA a (hR ha)) (hsep.subset hR)
      (fun u hu ↦ hK u (hT hu)) (fun u hu ↦ ht u (hT hu))
      (fun u hu g hg hsub ↦ hlift u (hT hu) g hg (hsub.trans hR)) (balanced_remove hbal hr hs)
    have hsplit := cost_split hs hsep
    have hcard := Finset.card_erase_add_one hr
    omega
  · have hblock : ∀ r ∈ T, ∃ p ∈ C r, stock A p ≤ t := by
      intro r hr
      by_contra! hall
      exact hready ⟨r, hr, hall⟩
    exact (blocked_cost A T C K t J hA hK ht hbal hblock).trans (Nat.le_add_left _ _)

end EG.SC
