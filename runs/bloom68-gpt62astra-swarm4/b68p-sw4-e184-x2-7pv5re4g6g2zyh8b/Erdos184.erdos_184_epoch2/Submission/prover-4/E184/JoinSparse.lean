import Submission.E184.PlanDef

/-! # Joining partial plans across a sparse separator -/

namespace Erdos184.EG.PlanData

open scoped Classical

/-- A bank may occur in more than one child (if its zone is empty).
Counting its level only once in the union can only decrease the sum. -/
private lemma sum_biUnion_nat_le {ι α : Type*} [DecidableEq α] (I : Finset ι)
    (S : ι → Finset α) (w : α → ℕ) :
    ∑ a ∈ I.biUnion S, w a ≤ ∑ i ∈ I, ∑ a ∈ S i, w a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := S i) (s₂ := I.biUnion S) (f := w)
    omega

/-- Even a diagonal edge has an endpoint, so disjoint vertex domains give
edge-disjoint induced edge sets without any looplessness hypothesis. -/
private lemma within_disjoint {V : Type*} {E : ESet V} {p q : Finset V} (hd : Disjoint p q) :
    Disjoint (within E p) (within E q) :=
  Finset.disjoint_left.mpr fun e hp hq ↦ Finset.disjoint_left.mp hd
    ((mem_within.mp hp).2 _ e.out_fst_mem) ((mem_within.mp hq).2 _ e.out_fst_mem)

variable {V : Type*} [DecidableEq V] {K H : ℕ} {E : ESet V} {U : Finset V}

private lemma parts_disjoint (s : SparseOut E U) {i j : s.parts} (hne : i ≠ j) :
    Disjoint i.val j.val :=
  s.parts_disj i.property j.property (fun h ↦ hne (Subtype.ext h))

private noncomputable def sparsePhase (s : SparseOut E U) (f : s.parts → V → ℕ) (v : V) : ℕ :=
  if h : ∃ i : s.parts, v ∈ i.val then f h.choose v else 0

private lemma sparsePhase_eq (s : SparseOut E U) (f : s.parts → V → ℕ)
    (i : s.parts) {v : V} (hv : v ∈ i.val) : sparsePhase s f v = f i v := by
  have h : ∃ j : s.parts, v ∈ j.val := ⟨i, hv⟩
  rw [sparsePhase, dif_pos h]
  have heq : h.choose = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (parts_disjoint s hne) h.choose_spec hv
  rw [heq]

private lemma parts_card_add_sep (s : SparseOut E U) :
    (∑ i : s.parts, i.val.card) + s.sep.card ≤ U.card := by
  have hd : ((Finset.univ : Finset s.parts) : Set s.parts).PairwiseDisjoint Subtype.val :=
    fun _ _ _ _ hne ↦ parts_disjoint s hne
  have hsub : (Finset.univ.biUnion fun i : s.parts ↦ i.val) ⊆ U \ s.sep :=
    Finset.biUnion_subset.mpr fun i _ ↦ s.parts_sub _ i.property
  rw [← Finset.card_biUnion hd]
  calc
    _ ≤ (U \ s.sep).card + s.sep.card := Nat.add_le_add_right (Finset.card_le_card hsub) _
    _ = U.card := Finset.card_sdiff_add_card_eq_card s.sep_sub

/-- Apply the half-split gain to the two independent accounts: the peeling bill
and the cost of adding the separator to the exceptional set. -/
private lemma sparse_budgets (s : SparseOut E U) (ht : 2 ≤ U.card)
    (c : ∀ i : s.parts, PlanData (within (E \ s.paid) i.val) i.val K H) {z : ℕ}
    (hz : z ≤ s.sep.card + ∑ i, (c i).Z.card) :
    ((s.charge + ∑ i, (c i).bill : ℕ) : ℝ) ≤ (K : ℝ) * U.card + Scales.P U.card ∧
      2 * (z : ℝ) ≤ Scales.P U.card + 2 * (H : ℝ) * (U.card - z : ℝ) := by
  have htotal := parts_card_add_sep s
  have hsize : ∑ i : s.parts, i.val.card ≤ U.card := (Nat.le_add_right ..).trans htotal
  have hgain := Scales.P_half_split Finset.univ (fun i : s.parts ↦ i.val.card) ht
    (fun i _ ↦ s.half _ i.property) hsize
  constructor
  · have hchild := Finset.sum_le_sum (s := Finset.univ) fun (i : s.parts) _ ↦ (c i).bill_le
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hchild
    have hsize' : ∑ i : s.parts, (i.val.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hsize
    simp only [Nat.cast_add, Nat.cast_sum]
    linarith only [s.bill, hgain, hchild, mul_le_mul_of_nonneg_left hsize' (Nat.cast_nonneg K)]
  · have hchild := Finset.sum_le_sum (s := Finset.univ) fun (i : s.parts) _ ↦ (c i).shrink
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hchild
    have hz' : (z : ℝ) ≤ s.sep.card + ∑ i, ((c i).Z.card : ℝ) := by exact_mod_cast hz
    have htotal' : (∑ i : s.parts, (i.val.card : ℝ)) + s.sep.card ≤ U.card := by
      exact_mod_cast htotal
    have hfree : (∑ i : s.parts, (i.val.card : ℝ)) - ∑ i, ((c i).Z.card : ℝ) ≤
        (U.card : ℝ) - z := by linarith only [hz', htotal']
    linarith only [hz', s.sep_bill, hgain, hchild,
      mul_le_mul_of_nonneg_left hfree (show 0 ≤ 2 * (H : ℝ) by positivity)]

/-- Join the plans on disjoint sparse children, paying the peeled edges and
adding the separator to the children's exceptional vertices. -/
theorem ofSparse (s : SparseOut E U) (ht : 2 ≤ U.card)
    (children : ∀ p ∈ s.parts, Nonempty (PlanData (within (E \ s.paid) p) p K H)) :
    Nonempty (PlanData E U K H) := by
  classical
  let c (i : s.parts) : PlanData (within (E \ s.paid) i.val) i.val K H :=
    (children i.val i.property).some
  let B := Finset.univ.biUnion fun i : s.parts ↦ (c i).banks
  let paid := Finset.univ.biUnion fun i : s.parts ↦ (c i).paid
  let Z := s.sep ∪ Finset.univ.biUnion fun i : s.parts ↦ (c i).Z
  have memB {b : Bank V} : b ∈ B ↔ ∃ i : s.parts, b ∈ (c i).banks := by simp [B]
  have part_sub (i : s.parts) : i.val ⊆ U := (s.parts_sub _ i.property).trans Finset.sdiff_subset
  have remaining (i : s.parts) : within (E \ s.paid) i.val ⊆ E \ s.paid :=
    fun _ he ↦ (mem_within.mp he).1
  have edge_disj {i j : s.parts} (hne : i ≠ j) :
      Disjoint (within (E \ s.paid) i.val) (within (E \ s.paid) j.val) :=
    within_disjoint (parts_disjoint s hne)
  have hpaid : paid ⊆ E \ s.paid :=
    Finset.biUnion_subset.mpr fun i _ ↦ (c i).paid_sub.trans (remaining i)
  have hcost : Cost paid (∑ i, (c i).bill) :=
    Cost.biUnion Finset.univ (fun i ↦ (c i).paid) (fun i ↦ (c i).bill)
      (fun i _ j _ hij ↦ (edge_disj hij).mono (c i).paid_sub (c j).paid_sub) (fun i _ ↦ (c i).cost)
  have hz : Z.card ≤ s.sep.card + ∑ i, (c i).Z.card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  obtain ⟨hbill, hshrink⟩ := sparse_budgets s ht c hz
  exact ⟨{
    banks := B
    phase := sparsePhase s fun i ↦ (c i).phase
    Z := Z
    paid := s.paid ∪ paid
    bill := s.charge + ∑ i, (c i).bill
    phase_le := by
      intro v _
      by_cases h : ∃ i : s.parts, v ∈ i.val
      · obtain ⟨i, hi⟩ := h
        rw [sparsePhase_eq s _ i hi]
        exact ((c i).phase_le v hi).trans (Scales.rankNat_mono (Finset.card_le_card (part_sub i)))
      · simp [sparsePhase, h]
    zone := by
      intro b hb d hd hbd
      obtain ⟨i, hib⟩ := memB.mp hb
      obtain ⟨j, hjd⟩ := memB.mp hd
      by_cases heq : i = j
      · subst j
        exact (c i).zone hib hjd hbd
      · exact (parts_disjoint s heq).mono ((c i).zone_sub b hib) ((c j).zone_sub d hjd)
    zone_level := by
      intro b hb v hv
      obtain ⟨i, hib⟩ := memB.mp hb
      rw [sparsePhase_eq s _ i ((c i).zone_sub b hib hv)]
      exact (c i).zone_level b hib v hv
    row_level := by
      intro b hb r hr
      obtain ⟨i, hib⟩ := memB.mp hb
      rw [sparsePhase_eq s _ i ((c i).rows_sub b hib hr)]
      exact (c i).row_level b hib r hr
    zone_sub := by
      intro b hb
      obtain ⟨i, hib⟩ := memB.mp hb
      exact ((c i).zone_sub b hib).trans (part_sub i)
    rows_sub := by
      intro b hb
      obtain ⟨i, hib⟩ := memB.mp hb
      exact ((c i).rows_sub b hib).trans (part_sub i)
    reserve_on := by
      intro b hb
      obtain ⟨i, hib⟩ := memB.mp hb
      exact (c i).reserve_on b hib
    available := by
      intro b hb
      obtain ⟨i, hib⟩ := memB.mp hb
      exact ((c i).available b hib).trans ((remaining i).trans Finset.sdiff_subset)
    z_sub := Finset.union_subset s.sep_sub (Finset.biUnion_subset.mpr fun i _ ↦
      (c i).z_sub.trans (part_sub i))
    paid_sub := Finset.union_subset s.paid_sub (hpaid.trans Finset.sdiff_subset)
    no_reserved := by
      intro b hb
      obtain ⟨i, hib⟩ := memB.mp hb
      have hav := (c i).available b hib
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_sdiff.mono_right (hav.trans (remaining i)), ?_⟩
      refine (Finset.disjoint_biUnion_left ..).mpr fun j _ ↦ ?_
      by_cases heq : j = i
      · subst j
        exact (c i).no_reserved b hib
      · exact (edge_disj heq).mono (c j).paid_sub hav
    cost := s.cost.union hcost (Finset.disjoint_sdiff.mono_right hpaid)
    cover := by
      intro e he hnp hns
      by_cases h : Hits e s.sep
      · obtain ⟨v, hve, hv⟩ := h
        exact ⟨v, hve, Finset.mem_union_left _ hv⟩
      obtain ⟨p, hp, hep⟩ := s.cover e (Finset.mem_sdiff.mpr
        ⟨he, fun hpaid ↦ hnp (Finset.mem_union_left _ hpaid)⟩) h
      let i : s.parts := ⟨p, hp⟩
      obtain ⟨v, hve, hv⟩ := (c i).cover e hep
        (fun hpaid ↦ hnp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hpaid⟩)))
        (fun b hb ↦ hns b (memB.mpr ⟨i, hb⟩))
      exact ⟨v, hve, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩)⟩
    bill_le := hbill
    level_sum := calc
      _ ≤ ∑ i : s.parts, ∑ b ∈ (c i).banks, b.level := sum_biUnion_nat_le _ _ _
      _ ≤ ∑ i : s.parts, i.val.card := Finset.sum_le_sum fun i _ ↦ (c i).level_sum
      _ ≤ U.card := (Nat.le_add_right ..).trans (parts_card_add_sep s)
    shrink := hshrink }⟩

end Erdos184.EG.PlanData
