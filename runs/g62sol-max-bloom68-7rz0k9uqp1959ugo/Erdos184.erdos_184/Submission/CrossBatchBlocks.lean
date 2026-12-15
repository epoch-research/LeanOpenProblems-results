import Submission.CutDense
import Mathlib.Logic.Equiv.Fin.Rotate

/-! # Finite coloring and batching

A proper coloring can be refined into nonempty ordered batches, of bounded size, with a
cyclic successor in each batch. The number of batches is bounded by the number of colors
plus the total number of elements divided by the batch size bound. -/

namespace Erdos184.CrossBatch

open scoped BigOperators

variable {I : Type*}

/-- Greedy coloring in a finite graph with every degree strictly below the color budget. -/
theorem exists_color [Fintype I] (G : SimpleGraph I) {k : ℕ}
    (hd : ∀ i, CutDense.degreeIn G Finset.univ i < k) :
    ∃ c : I → Fin k, ∀ ⦃i j⦄, G.Adj i j → c i ≠ c j := by
  classical
  by_cases hk : 0 < k
  · have hpartial (U : Finset I) : ∃ c : I → Fin k,
        ∀ i ∈ U, ∀ j ∈ U, G.Adj i j → c i ≠ c j := by
      induction U using Finset.induction_on with
      | empty => exact ⟨fun _ ↦ ⟨0, hk⟩, by simp⟩
      | @insert i U hi ih =>
        obtain ⟨c, hc⟩ := ih
        let B := (U.filter (G.Adj i)).image c
        have hB : B.card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact (Finset.card_image_le.trans (CutDense.degreeIn_mono G (Finset.subset_univ U) i)).trans_lt
            (hd i)
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
        refine ⟨fun j ↦ if j = i then a else c j, ?_⟩
        intro j hj l hl hjl
        by_cases hji : j = i
        · subst j
          have hn : l ≠ i := hjl.ne.symm
          have hl' : l ∈ U := (Finset.mem_insert.mp hl).resolve_left hn
          simpa [hn] using show a ≠ c l from
            fun h ↦ ha (h ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hl', hjl⟩))
        · have hj' : j ∈ U := (Finset.mem_insert.mp hj).resolve_left hji
          by_cases hli : l = i
          · subst l
            simpa [hji] using show c j ≠ a from
              fun h ↦ ha (h ▸ Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hj', hjl.symm⟩))
          · have hl' : l ∈ U := (Finset.mem_insert.mp hl).resolve_left hli
            simpa [hji, hli] using hc j hj' l hl' hjl
    obtain ⟨c, hc⟩ := hpartial Finset.univ
    exact ⟨c, fun {i j} h ↦ hc i (Finset.mem_univ i) j (Finset.mem_univ j) h⟩
  · have he (i : I) : False := by have := hd i; omega
    exact ⟨fun i ↦ (he i).elim, fun {i _} _ ↦ (he i).elim⟩

/-- The batches are numbered, nonempty, and equipped with a linear order of their members.
Writing the size as `last j + 1` makes the cyclic indexing canonical. -/
structure Batching (I : Type*) (b : ℕ) where
  count : ℕ
  last : Fin count → ℕ
  order : (Σ j : Fin count, Fin (last j + 1)) ≃ I
  size_le : ∀ j, last j + 1 ≤ b

namespace Batching

variable {b : ℕ} (B : Batching I b)

abbrev Batch := Fin B.count
abbrev Position (j : B.Batch) := Fin (B.last j + 1)

def batch (i : I) : B.Batch := (B.order.symm i).1

def atPos (j : B.Batch) (r : B.Position j) : I := B.order ⟨j,r⟩

@[simp] theorem batch_atPos (j : B.Batch) (r : B.Position j) : B.batch (B.atPos j r) = j := by
  simp [batch, atPos]

@[simp] theorem atPos_pos (i : I) : B.atPos (B.batch i) (B.order.symm i).2 = i := by
  exact B.order.apply_symm_apply i

theorem atPos_injective (j : B.Batch) : Function.Injective (B.atPos j) := by
  intro a c h
  have he := B.order.injective h
  cases he
  rfl

/-- The cyclic successor in the order of a batch, transported to the request index type. -/
def next : Equiv.Perm I :=
  (B.order.symm.trans (Equiv.sigmaCongrRight fun j ↦ finRotate (B.last j + 1))).trans B.order

@[simp] theorem next_atPos (j : B.Batch) (r : B.Position j) :
    B.next (B.atPos j r) = B.atPos j (finRotate (B.last j + 1) r) := by
  simp [next, atPos]

@[simp] theorem batch_next (i : I) : B.batch (B.next i) = B.batch i := by
  simp [batch, next]

@[simp] theorem batch_next_symm (i : I) : B.batch (B.next.symm i) = B.batch i := by
  simpa only [Equiv.apply_symm_apply] using (B.batch_next (B.next.symm i)).symm

/-- The finite set of members of a batch, without any decidable equality on `I`. -/
def members (j : B.Batch) : Finset I :=
  Finset.univ.map ⟨B.atPos j, B.atPos_injective j⟩

@[simp] theorem mem_members {j : B.Batch} {i : I} : i ∈ B.members j ↔ B.batch i = j := by
  constructor
  · intro hi
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
    exact B.batch_atPos j r
  · rintro rfl
    exact Finset.mem_map.mpr ⟨(B.order.symm i).2, Finset.mem_univ _, B.atPos_pos i⟩

@[simp] theorem card_members (j : B.Batch) : (B.members j).card = B.last j + 1 := by
  simp [members]

end Batching

/-- Split each color class into blocks of consecutive ranks of size at most `b`. Empty
blocks are not counted; for a class of size `m` the bound `1 + m / b` is sufficient. -/
theorem exists_batching [Fintype I] {k b : ℕ} (c : I → Fin k) (hb : 0 < b) :
    ∃ B : Batching I b, (∀ ⦃i j⦄, B.batch i = B.batch j → c i = c j) ∧
      (B.count : ℝ) ≤ (k : ℝ) + (Fintype.card I : ℝ) / (b : ℝ) := by
  classical
  let m (a : Fin k) := Fintype.card {i : I // c i = a}
  let rank (a : Fin k) : {i : I // c i = a} ≃ Fin (m a) := Fintype.equivFin _
  let r (i : I) : ℕ := (rank (c i) ⟨i, rfl⟩).val
  have hrank (i : I) (a : Fin k) (h : c i = a) :
      (rank a ⟨i, h⟩).val = r i := by subst a; rfl
  let key (i : I) := (c i, r i / b)
  let J := Finset.univ.image key
  let f (i : I) : ↥J := ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ i)⟩
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
    exact ⟨i, Subtype.ext hi⟩
  have hr (i : I) : r i < m (c i) := (rank (c i) ⟨i, rfl⟩).isLt
  have hpart (j : ↥J) : Fintype.card {i : I // f i = j} ≤ b := by
    let g (i : {i : I // f i = j}) : Fin b := ⟨r i.val % b, Nat.mod_lt _ hb⟩
    have hg : Function.Injective g := by
      intro i l h
      have hkey : key i.val = key l.val := congrArg Subtype.val (i.property.trans l.property.symm)
      have hc : c i.val = c l.val := congrArg Prod.fst hkey
      have hd : r i.val / b = r l.val / b := congrArg Prod.snd hkey
      have hm : r i.val % b = r l.val % b := congrArg Fin.val h
      have hval : r i.val = r l.val := by
        rw [← Nat.mod_add_div (r i.val) b, ← Nat.mod_add_div (r l.val) b, hd, hm]
      apply Subtype.ext
      have he : rank (c l.val) ⟨i.val, hc⟩ = rank (c l.val) ⟨l.val, rfl⟩ :=
        Fin.ext ((hrank i.val _ hc).trans hval)
      exact congrArg (fun t : {i : I // c i = c l.val} ↦ t.val) ((rank _).injective he)
    simpa using Fintype.card_le_of_injective g hg
  let q := Fintype.card ↥J
  let E : Fin q ≃ ↥J := (Fintype.equivFin ↥J).symm
  let last (j : Fin q) := Fintype.card {i : I // f i = E j} - 1
  have hsize (j : Fin q) : Fintype.card {i : I // f i = E j} = last j + 1 := by
    obtain ⟨i, hi⟩ := hsurj (E j)
    have hp : 0 < Fintype.card {i : I // f i = E j} := Fintype.card_pos_iff.mpr ⟨⟨i, hi⟩⟩
    dsimp [last]
    omega
  let D (j : Fin q) : Fin (last j + 1) ≃ {i : I // f i = E j} :=
    (Fintype.equivFinOfCardEq (hsize j)).symm
  let B : Batching I b := {
    count := q
    last := last
    order := (Equiv.sigmaCongr E D).trans (Equiv.sigmaFiberEquiv f)
    size_le := fun j ↦ (hsize j) ▸ hpart (E j) }
  have heach (j : B.Batch) (t : B.Position j) : f (B.atPos j t) = E j := (D j t).property
  have hbatch (i : I) : f i = E (B.batch i) := by
    rw [← heach (B.batch i) (B.order.symm i).2, B.atPos_pos]
  refine ⟨B, fun {i j} h ↦ ?_, ?_⟩
  · have h' : f i = f j := (hbatch i).trans ((congrArg E h).trans (hbatch j).symm)
    exact congrArg (fun x : ↥J ↦ x.val.1) h'
  · let g (j : ↥J) : Σ a : Fin k, Fin (m a / b + 1) :=
      ⟨j.val.1, ⟨j.val.2, by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
        rw [← hi]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (hr i).le)⟩⟩
    have hg : Function.Injective g := by
      intro i j h
      exact Subtype.ext (congrArg (fun t : (Σ a : Fin k, Fin (m a / b + 1)) ↦ (t.1, t.2.val)) h)
    have hq : q ≤ ∑ a : Fin k, (m a / b + 1) := by
      simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_le_of_injective g hg
    have hm : ∑ a : Fin k, m a = Fintype.card I := by
      simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv c)
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have hdiv (a : Fin k) : ((m a / b : ℕ) : ℝ) ≤ (m a : ℝ) / (b : ℝ) :=
      (le_div_iff₀ hb').mpr (by exact_mod_cast Nat.div_mul_le_self (m a) b)
    change (q : ℝ) ≤ _
    calc
      (q : ℝ) ≤ ((∑ a : Fin k, (m a / b + 1) : ℕ) : ℝ) := by exact_mod_cast hq
      _ = ∑ a : Fin k, (((m a / b : ℕ) : ℝ) + 1) := by simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
      _ ≤ ∑ a : Fin k, ((m a : ℝ) / (b : ℝ) + 1) :=
        Finset.sum_le_sum (fun a _ ↦ add_le_add (hdiv a) le_rfl)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Nat.cast_sum, hm]
        simp [add_comm]

end Erdos184.CrossBatch
