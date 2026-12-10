import Submission.Retire
import Submission.Rotation
import Submission.Budget

/-! # The amortized linear bound

Budget a fixed amount for retiring a vertex, and additionally `charge i` for
its degree dropping from each possible positive value `i`. The latter budget
is summable. The cycle found by the rotation lemma either pays for itself
out of these degree budgets, or encloses a patch on which we can retire
vertices at constant cost per vertex.
-/

namespace EG184
open Finset

variable {V : Type*} [LinearOrder V]

-- The cutoff and all numerical costs are absolute, independent of the graph.
private def fee : ℕ := 3 * (smallLimit + 2) + 1100000

private noncomputable def stock (E : Edges V) (K : Finset V) : ℝ :=
  ∑ x ∈ K, credit (nbr E K x).card

private noncomputable def allowance (E : Edges V) (K : Finset V) : ℝ :=
  ((fee * K.card : ℕ) : ℝ) + stock E K

private theorem nbr_sub {F E : Edges V} {L K : Finset V} (he : F ⊆ E) (hk : L ⊆ K) (v : V) :
    nbr F L v ⊆ nbr E K v := by
  intro w hw
  obtain ⟨hwL, hvw⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hk hwL, he hvw⟩

private theorem stock_le {F E : Edges V} {L K : Finset V} (he : F ⊆ E) (hk : L ⊆ K) :
    stock F L ≤ stock E K := by
  calc
    _ ≤ ∑ x ∈ L, credit (nbr E K x).card :=
      sum_le_sum fun v _ => credit_mono (card_le_card (nbr_sub he hk v))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hk fun v _ _ => credit_nonneg _

private theorem stock_nonneg (E : Edges V) (K : Finset V) : 0 ≤ stock E K :=
  sum_nonneg fun _ _ => credit_nonneg _

private theorem singles (E : Edges V) : Pack E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using (Pack.empty (V := V))
  | @insert e F he ih =>
    have hp : Pack {e} 1 := Sym2.inductionOn e (fun a b => Pack.single a b)
    simpa [he, Nat.add_comm] using Pack.union hp ih (disjoint_singleton_left.mpr he)

private theorem edges_le_square {E : Edges V} {U : Finset V} (h : On E U) :
    E.card ≤ U.card * U.card := by
  let f : V × V → Sym2 V := fun p => s(p.1,p.2)
  have hsub : E ⊆ (U ×ˢ U).image f := by
    intro e
    induction e using Sym2.ind with
    | h a b =>
      intro he
      obtain ⟨ha,hb,_⟩ := h a b he
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
  simpa only [card_product] using (card_le_card hsub).trans card_image_le

/-- A step packs `T` and proceeds on the remaining edges at lower rank. -/
private def Step (E : Edges V) (K : Finset V) : Prop :=
  ∃ (T : Edges V) (c : ℕ) (L : Finset V), T ⊆ E ∧ On (E \ T) L ∧ Pack T c ∧
    (E \ T).card + L.card < E.card + K.card ∧ (c : ℝ) + allowance (E \ T) L ≤ allowance E K

private theorem step_retire {E T : Edges V} {A K : Finset V} {c : ℕ}
    (ha : A.Nonempty) (hak : A ⊆ K) (ht : T ⊆ E) (hc : Pack T c)
    (hcost : c ≤ fee * A.card) (hon : On (E \ T) (K \ A)) : Step E K := by
  refine ⟨T, c, K \ A, ht, hon, hc, ?_, ?_⟩
  · exact Nat.add_lt_add_of_le_of_lt (card_le_card sdiff_subset) (card_lt_card (sdiff_ssubset hak ha))
  · have hs := stock_le (E := E) (F := E \ T) (K := K) (L := K \ A) sdiff_subset sdiff_subset
    have hnat : c + fee * (K \ A).card ≤ fee * K.card := calc
      _ ≤ fee * A.card + fee * (K \ A).card := Nat.add_le_add_right hcost _
      _ = _ := by rw [← Nat.mul_add, Nat.add_comm A.card, card_sdiff_add_card_eq_card hak]
    have hr : (c : ℝ) + ((fee * (K \ A).card : ℕ) : ℝ) ≤ ((fee * K.card : ℕ) : ℝ) := by
      exact_mod_cast hnat
    unfold allowance
    linarith only [hs,hr]

/-- For bounded-order patches it is enough to take all internal edges as singletons. -/
private theorem small_step {E : Edges V} {K S U : Finset V} (h : On E K)
    (hs : S.Nonempty) (hSU : S ⊆ U) (hUK : U ⊆ K)
    (hNS : ∀ x ∈ S, nbr E K x ⊆ U) (hsize : U.card ≤ 3 * S.card)
    (hsmall : U.card ≤ smallLimit + 2) : Step E K := by
  classical
  let T := inside E U
  have hmem (a b : V) : s(a,b) ∈ T ↔ s(a,b) ∈ E ∧ a ∈ U ∧ b ∈ U := by
    simp only [T, inside, mem_filter, Sym2.forall_mem_pair]
  have hT : On T U := by
    intro a b he
    obtain ⟨hab, ha, hb⟩ := (hmem a b).mp he
    exact ⟨ha, hb, (h a b hab).2.2⟩
  have ht : T ⊆ E := filter_subset ..
  have hpay : T.card ≤ fee * S.card := calc
    _ ≤ U.card * U.card := edges_le_square hT
    _ ≤ (smallLimit + 2) * (3 * S.card) := Nat.mul_le_mul hsmall hsize
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.mul_comm (smallLimit+2) 3]
      exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have avoid {a b : V} (he : s(a,b) ∈ E \ T) : a ∉ S := by
    intro ha
    obtain ⟨heE, heT⟩ := mem_sdiff.mp he
    apply heT ((hmem a b).mpr ⟨heE, hSU ha, ?_⟩)
    exact hNS _ ha (mem_filter.mpr ⟨(h a b heE).2.1, heE⟩)
  apply step_retire hs (hSU.trans hUK) ht (singles T) hpay
  intro a b he
  have hab := h a b (mem_sdiff.mp he).1
  have he' : s(b,a) ∈ E \ T := Sym2.eq_swap ▸ he
  exact ⟨mem_sdiff.mpr ⟨hab.1, avoid he⟩, mem_sdiff.mpr ⟨hab.2.1, avoid he'⟩, hab.2.2⟩

private theorem low_degree_step {E : Edges V} {K : Finset V} {x : V} (h : On E K)
    (hx : x ∈ K) (hdeg : (nbr E K x).card < 2) : Step E K := by
  let U := insert x (nbr E K x)
  have h2 : U.card ≤ 2 := (card_insert_le ..).trans (by omega)
  apply small_step (S := {x}) (U := U) h (singleton_nonempty _) (by simp [U])
    (insert_subset hx (filter_subset ..))
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact subset_insert ..
  · simp only [card_singleton]; omega
  · omega

/-- Removing a cycle strictly drops the degree at each of its vertices. -/
private theorem cycle_step {E : Edges V} {K S : Finset V} (p : List V)
    (h : On E K) (hn : p.Nodup) (hl : 3 ≤ p.length) (hc : cycleEdges p ⊆ E)
    (hs : S.Nonempty) (hsp : S ⊆ p.toFinset) (hsk : S ⊆ K)
    (hweight : 1 ≤ ∑ x ∈ S, charge (nbr E K x).card) : Step E K := by
  classical
  let T := cycleEdges p
  have edge (x : V) (hx : x ∈ S) : ∃ y, s(x,y) ∈ T := by
    apply Routing.edge_of_vertex (p := p ++ p.take 1)
    · rw [List.length_append]; omega
    · exact List.mem_append_left _ (List.mem_toFinset.mp (hsp hx))
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hxy⟩ := edge x hx
  have hT : T.Nonempty := ⟨_, hxy⟩
  have drop (v : V) (hv : v ∈ S) : (nbr (E \ T) K v).card < (nbr E K v).card := by
    obtain ⟨w, he⟩ := edge v hv
    apply card_lt_card ((ssubset_iff_of_subset (nbr_sub sdiff_subset Subset.rfl v)).mpr ?_)
    refine ⟨w, mem_filter.mpr ⟨(h _ _ (hc he)).2.1, hc he⟩, fun hw => ?_⟩
    exact (mem_sdiff.mp (mem_filter.mp hw).2).2 he
  have hsum : stock (E \ T) K + ∑ v ∈ S, charge (nbr E K v).card ≤ stock E K := by
    have hpoint (v : V) (_hv : v ∈ K) :
        credit (nbr (E \ T) K v).card + (if v ∈ S then charge (nbr E K v).card else 0) ≤
          credit (nbr E K v).card := by
      split
      · next hv => exact credit_step (drop v hv)
      · rw [add_zero]; exact credit_mono (card_le_card (nbr_sub sdiff_subset Subset.rfl v))
    simpa only [stock, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hsk] using sum_le_sum hpoint
  refine ⟨T, 1, K, hc, (fun a b he => h a b (mem_sdiff.mp he).1), Pack.cycle p hn hl, ?_, ?_⟩
  · exact Nat.add_lt_add_right (card_lt_card (sdiff_ssubset hc hT)) _
  · unfold allowance
    simp only [Nat.cast_one]
    linarith only [hsum,hweight]

variable [Fintype V]

private theorem exists_step {E : Edges V} {K : Finset V} (h : On E K) (hK : K.Nonempty) : Step E K := by
  classical
  by_cases hd : ∀ x ∈ K, 2 ≤ (nbr E K x).card
  · obtain ⟨p,S,U,hn,hl,hc,hs,hsp,hSU,hUK,hsize,hNS⟩ := rotation_patch E K h hK hd
    by_cases hw : 1 ≤ ∑ x ∈ S, charge (nbr E K x).card
    · exact cycle_step p h hn hl hc hs hsp (hSU.trans hUK) hw
    rcases dense_alternative S U.card (fun v => (nbr E K v).card) hsize (lt_of_not_ge hw) with
      hsmall | ⟨b,X,hb,hbU,hUb,hXS,hX,hdeg⟩
    · exact small_step h hs hSU hUK hNS hsize (hsmall.trans (Nat.le_add_right ..))
    · obtain ⟨A,T,c,ha,hak,ht,hc,hpay,hrem⟩ := dense_retire h hSU hUK hNS hXS hb hbU hUb hX hdeg
      exact step_retire ha hak ht hc (hpay.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))) hrem
  · push Not at hd
    obtain ⟨x,hx,hl⟩ := hd
    exact low_degree_step h hx hl

private theorem pack_budget (E : Edges V) (K : Finset V) (h : On E K) :
    ∃ k : ℕ, Pack E k ∧ (k : ℝ) ≤ allowance E K := by
  classical
  by_cases hk : K.Nonempty
  · obtain ⟨T,c,L,ht,hrem,hc,hlt,hcost⟩ := exists_step h hk
    obtain ⟨j,hj,hfee⟩ := pack_budget (E \ T) L hrem
    refine ⟨c + j, ?_, ?_⟩
    · simpa only [union_sdiff_of_subset ht] using Pack.union hc hj
        (disjoint_left.mpr fun e he hdiff => (mem_sdiff.mp hdiff).2 he)
    · rw [Nat.cast_add]; exact (add_le_add (le_refl (c : ℝ)) hfee).trans hcost
  · have hE : E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e
      induction e using Sym2.ind with | h a b => exact fun he => hk ⟨a, (h a b he).1⟩
    refine ⟨0, by rw [hE]; exact Pack.empty, ?_⟩
    exact (Nat.cast_zero (R := ℝ)) ▸ add_nonneg (Nat.cast_nonneg _) (stock_nonneg E K)
termination_by E.card + K.card

noncomputable def linearFee : ℝ := (fee : ℝ) + creditBound

/-- Every finite edge set has a packing of cost at most an absolute constant times the vertex count. -/
theorem linear_pack (E : Edges V) (K : Finset V) (h : On E K) :
    ∃ k : ℕ, Pack E k ∧ (k : ℝ) ≤ linearFee * K.card := by
  obtain ⟨k,hk,hbound⟩ := pack_budget E K h
  refine ⟨k,hk,hbound.trans ?_⟩
  have hs : stock E K ≤ (K.card : ℝ) * creditBound := calc
    _ ≤ ∑ _x ∈ K, creditBound := sum_le_sum fun _ _ => credit_le _
    _ = _ := by simp [nsmul_eq_mul]
  simp only [allowance,linearFee,Nat.cast_mul,add_mul]
  linarith only [hs]

end EG184
