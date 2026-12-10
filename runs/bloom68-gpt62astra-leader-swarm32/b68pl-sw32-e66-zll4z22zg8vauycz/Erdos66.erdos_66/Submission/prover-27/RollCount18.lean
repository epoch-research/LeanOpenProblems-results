import Submission.RollCore

/-!
# Finite-horizon mask space and exact edge statistics

`keyUniverse B` includes keys of all arguments `t,a≤B` (not merely those
in a valid epoch), so any table used by any restriction of the edge graph
induced by `n≤B` embeds in this one common finite probability space. The
counts can be partitioned by exact epoch and by the tuple of endpoint keys;
identities below do not presume distinctness of keys or independence.
-/

namespace Erdos66.Roll.Model

open Finset AdditiveCombinatorics

variable (M : Model)

/-- Deliberately includes keys in other epochs to simplify dependency checks. -/
noncomputable def keyUniverse (B : ℕ) : Finset Key :=
  ((range (B+1)) ×ˢ range (B+1)).image (fun z : ℕ × ℕ ↦ M.key z.1 z.2)

lemma key_mem_keyUniverse {B t a : ℕ} (ht : t ≤ B) (ha : a ≤ B) :
    M.key t a ∈ M.keyUniverse B := by
  apply mem_image.mpr ⟨(t,a), _, rfl⟩
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ht), mem_range.mpr (Nat.lt_succ_of_le ha)⟩

/-- Extend a finite mask by rejecting keys outside its horizon. -/
noncomputable def liftMask (B : ℕ) (bits : ↑(M.keyUniverse B) → Bool) (i : Key) : Bool :=
  if h : i ∈ M.keyUniverse B then bits ⟨i,h⟩ else false

@[simp]
lemma liftMask_mem (B : ℕ) (bits : ↑(M.keyUniverse B) → Bool) {i : Key}
    (hi : i ∈ M.keyUniverse B) : M.liftMask B bits i = bits ⟨i,hi⟩ := dif_pos hi

lemma mem_selected_iff (on : Key → Bool) (a : ℕ) : a ∈ M.selected on ↔
    M.N 0 ≤ a ∧ M.raw (M.epoch a) a ∧ on (M.key (M.epoch a) a) = true := Iff.rfl

/-- Locality of the prefix selection at finite horizon. -/
lemma mem_selected_congr {on on' : Key → Bool} {B a : ℕ} (ha : a ≤ B)
    (he : Set.EqOn on on' (M.keyUniverse B)) : a ∈ M.selected on ↔ a ∈ M.selected on' := by
  by_cases h0 : M.N 0 ≤ a
  · rw [M.mem_selected_iff, M.mem_selected_iff, he (M.key_mem_keyUniverse ((M.epoch_le_self h0).trans ha) ha)]
  · simp [M.mem_selected_iff, h0]

lemma sumRep_selected_congr {on on' : Key → Bool} {B n : ℕ} (hn : n ≤ B)
    (he : Set.EqOn on on' (M.keyUniverse B)) :
    sumRep (M.selected on) n = sumRep (M.selected on') n := by
  classical
  simp only [sumRep_def]
  congr 1
  ext e
  simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
  apply and_congr_right
  intro h
  exact and_congr (M.mem_selected_congr (by omega) he) (M.mem_selected_congr (by omega) he)

lemma mem_pairs_iff {n t s : ℕ} {keep : ℕ → ℕ → Prop} {e : ℕ × ℕ} :
    e ∈ M.pairs n t s keep ↔
    e.1+e.2 = n ∧ M.N t ≤ e.1 ∧ e.1 < M.N (t+1) ∧ M.N s ≤ e.2 ∧ e.2 < M.N (s+1) ∧
    M.raw t e.1 ∧ M.raw s e.2 ∧ keep e.1 e.2 := by
  classical
  simp [pairs]

lemma edges_ne_zero_iff {t s : ℕ} {E : Finset (ℕ × ℕ)} {i j : Key} :
    M.edges t s E i j ≠ 0 ↔ ∃ e ∈ E, M.key t e.1 = i ∧ M.key s e.2 = j := by
  classical
  simp [edges]

lemma pairs_keyUniverse {n B t s : ℕ} {keep : ℕ → ℕ → Prop} (hn : n ≤ B)
    {e : ℕ × ℕ} (h : e ∈ M.pairs n t s keep) :
    M.key t e.1 ∈ M.keyUniverse B ∧ M.key s e.2 ∈ M.keyUniverse B := by
  obtain ⟨hsum, h1, -, h2, -⟩ := M.mem_pairs_iff.mp h
  have ht := M.le_N t
  have hs := M.le_N s
  exact ⟨M.key_mem_keyUniverse (by omega) (by omega), M.key_mem_keyUniverse (by omega) (by omega)⟩

/-- Push forward any additive kernel on the key tuple. Exact both for raw
expectations and for a particular realization (including diagonal pairs). -/
lemma sum_edges_nsmul_eq {α : Type*} [AddCommMonoid α] (t s : ℕ)
    (E : Finset (ℕ × ℕ)) (I J : Finset Key) (F : Key → Key → α)
    (hI : ∀ e ∈ E, M.key t e.1 ∈ I) (hJ : ∀ e ∈ E, M.key s e.2 ∈ J) :
    ∑ i ∈ I, ∑ j ∈ J, M.edges t s E i j • F i j = ∑ e ∈ E, F (M.key t e.1) (M.key s e.2) := by
  classical
  let g := fun e : ℕ × ℕ ↦ (M.key t e.1, M.key s e.2)
  have hg : ∀ e ∈ E, g e ∈ I ×ˢ J := fun e he ↦ mem_product.mpr ⟨hI e he, hJ e he⟩
  rw [← sum_product']
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (t := I ×ˢ J) (g := g) hg _)
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [edges]
  simp only [g, Prod.mk.injEq]
  rw [← Finset.sum_const]
  apply sum_congr rfl
  intro e he
  obtain ⟨hi,hj⟩ := (mem_filter.mp he).2
  rw [hi, hj]

/-- Number of activated pairs among an arbitrary (raw/pre-filtered) set. -/
noncomputable def onCount (t s : ℕ) (E : Finset (ℕ × ℕ)) (on : Key → Bool) : ℕ :=
  (E.filter fun e ↦ on (M.key t e.1) = true ∧ on (M.key s e.2) = true).card

lemma onCount_eq_sum_edges (t s : ℕ) (E : Finset (ℕ × ℕ)) (I J : Finset Key) (on : Key → Bool)
    (hI : ∀ e ∈ E, M.key t e.1 ∈ I) (hJ : ∀ e ∈ E, M.key s e.2 ∈ J) :
    M.onCount t s E on = ∑ i ∈ I, ∑ j ∈ J,
      if on i = true ∧ on j = true then M.edges t s E i j else 0 := by
  classical
  have h := M.sum_edges_nsmul_eq (α := ℕ) t s E I J (fun i j ↦ if on i = true ∧ on j = true then 1 else 0) hI hJ
  simpa only [onCount, card_filter, nsmul_eq_mul, Nat.cast_id, mul_ite, mul_one, mul_zero] using h.symm

/-- Actual restricted representation count at `n`. -/
noncomputable def selectedAt (n : ℕ) (keep : ℕ → ℕ → Prop) (on : Key → Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter fun e ↦
    e.1 ∈ M.selected on ∧ e.2 ∈ M.selected on ∧ keep e.1 e.2

lemma mem_selectedAt_iff {n : ℕ} {keep : ℕ → ℕ → Prop} {on : Key → Bool} {e : ℕ × ℕ} :
    e ∈ M.selectedAt n keep on ↔ e.1 + e.2 = n ∧
    e.1 ∈ M.selected on ∧ e.2 ∈ M.selected on ∧ keep e.1 e.2 := by
  classical
  simp [selectedAt]

lemma sumRep_eq_selectedAt (n : ℕ) (on : Key → Bool) :
    sumRep (M.selected on) n = (M.selectedAt n (fun _ _ ↦ True) on).card := by
  classical
  simp [sumRep_def, selectedAt]

/-- Partition the selected antidiagonal by any covering lists of epochs. The
finite horizon can therefore use either all epochs or only the two adjacent
epochs of a central slice. -/
lemma card_selectedAt_eq_sum_onCount (hl : Monotone M.left) (n : ℕ) (keep : ℕ → ℕ → Prop)
    (on : Key → Bool) (T S : Finset ℕ)
    (hT : ∀ e ∈ M.selectedAt n keep on, M.epoch e.1 ∈ T)
    (hS : ∀ e ∈ M.selectedAt n keep on, M.epoch e.2 ∈ S) :
    (M.selectedAt n keep on).card = ∑ t ∈ T, ∑ s ∈ S, M.onCount t s (M.pairs n t s keep) on := by
  classical
  let g := fun e : ℕ × ℕ ↦ (M.epoch e.1, M.epoch e.2)
  have hg : Set.MapsTo g ↑(M.selectedAt n keep on) ↑(T ×ˢ S) := fun e he ↦
    mem_product.mpr ⟨hT e he, hS e he⟩
  rw [← sum_product', Finset.card_eq_sum_card_fiberwise hg]
  apply sum_congr rfl
  rintro ⟨t,s⟩ _
  unfold onCount
  congr 1
  ext e
  simp only [mem_filter, g, Prod.mk.injEq, M.mem_selectedAt_iff, M.mem_pairs_iff, M.mem_selected_iff]
  constructor
  · rintro ⟨⟨hsum,⟨hA,ra,oa⟩,⟨hB,rb,ob⟩,hkeep⟩,rfl,rfl⟩
    exact ⟨⟨hsum, M.N_epoch_le hA, M.lt_N_epoch_succ _, M.N_epoch_le hB, M.lt_N_epoch_succ _, ra, rb, hkeep⟩, oa, ob⟩
  · rintro ⟨⟨hsum,la,ua,lb,ub,ra,rb,hkeep⟩,oa,ob⟩
    have ha := M.epoch_eq_of_mem hl la ua
    have hb := M.epoch_eq_of_mem hl lb ub
    rw [ha, hb]
    exact ⟨⟨hsum,⟨(M.N_mono hl (Nat.zero_le _)).trans la,ra,oa⟩,⟨(M.N_mono hl (Nat.zero_le _)).trans lb,rb,ob⟩,hkeep⟩,rfl,rfl⟩

/-- Realization-by-realization complete finite reduction (no probabilities).
`I` is common to all epochs and all `n≤B`. -/
theorem sumRep_finite_key_reduction (hl : Monotone M.left) (B n : ℕ) (hn : n ≤ B) (on : Key → Bool) :
    sumRep (M.selected on) n = ∑ t ∈ range (n+1), ∑ s ∈ range (n+1),
      ∑ i ∈ M.keyUniverse B, ∑ j ∈ M.keyUniverse B,
      if on i = true ∧ on j = true then M.edges t s (M.pairs n t s (fun _ _ ↦ True)) i j else 0 := by
  classical
  rw [M.sumRep_eq_selectedAt, M.card_selectedAt_eq_sum_onCount hl n _ on (range (n+1)) (range (n+1))]
  · refine sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ ?_
    exact M.onCount_eq_sum_edges t s _ _ _ on
      (fun e he ↦ (M.pairs_keyUniverse hn he).1) (fun e he ↦ (M.pairs_keyUniverse hn he).2)
  all_goals
    intro e he
    obtain ⟨hsum,ha,hb,-⟩ := M.mem_selectedAt_iff.mp he
    have h1 := M.epoch_le_self ((M.mem_selected_iff on _).mp ha).1
    have h2 := M.epoch_le_self ((M.mem_selected_iff on _).mp hb).1
    exact mem_range.mpr (by omega)

end Erdos66.Roll.Model
