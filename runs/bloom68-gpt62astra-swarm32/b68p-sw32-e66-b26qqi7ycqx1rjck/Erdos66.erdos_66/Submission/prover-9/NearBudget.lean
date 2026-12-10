import Submission.Chart
import Submission.DigitDP

/-! # Fine-target signatures on a full stage of the rolling chart

A local compressed signature is needed only where all near charts are active
(`active k ∩ active (k-1)`). At every other slot the full digit suffices. We
record one table for all four stage combinations. No estimate on the frequency
of tags, and no injectivity assumption on the indexed slot construction.
-/

namespace Erdos66.DigitDP
open Finset
variable {κ ι : Type*}

/-- Restrict or relabel the pairs of keys queried. -/
def Slot.rekey (s : Slot κ) (f : ι → κ) : Slot ι :=
  ⟨s.r,s.hr,s.left ∘ f,s.right ∘ f⟩

@[simp] theorem localWays_rekey (s : Slot κ) (f : ι → κ) (n : ℕ) (v : ι) (c o : Fin 2) :
  localWays (s.rekey f) n v c o = localWays s n (f v) c o := rfl

def Code.rekey {s : Slot κ} (D : Code s) (f : ι → κ) : Code (s.rekey f) where
  size := D.size
  encode := D.encode
  complete h v := D.complete h (f v)

@[simp] theorem ways_rekey (l : List (Slot κ)) (f : ι → κ) (v : ι) (n : ℕ) (c o : Fin 2) :
    ways (l.map fun s => s.rekey f) n v c o = ways l n (f v) c o := by
  induction l generalizing n c with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, ways_cons, localWays_rekey]
    apply sum_congr rfl; intro m _; rw [ih]; rfl

private theorem size_achieved (s : Slot κ) : ∃ d, ∃ D : Code s, D.size=d := ⟨_,fullCode s,rfl⟩

/-- Minimal budget: convenient when one physical `Slot κ` occurs at several
indices in a `List.map`, and different encoders have been provided there. -/
noncomputable def canonicalCode (s : Slot κ) : Code s := by
  classical
  exact (Nat.find_spec (size_achieved s)).choose

theorem canonicalCode_le {s : Slot κ} (D : Code s) : (canonicalCode s).size ≤ D.size := by
  classical
  change (Nat.find_spec (size_achieved s)).choose.size ≤ _
  exact (Nat.find_spec (size_achieved s)).choose_spec.le.trans (Nat.find_min' _ ⟨D,rfl⟩)

theorem codeSize_pos {s : Slot κ} (D : Code s) : 0 < D.size :=
  (Nat.zero_le ((D.encode 0).val)).trans_lt (D.encode 0).isLt

/-- Cardinality budget in index notation. -/
theorem budget_ofFn {d : ℕ} (S : Fin d → Slot κ) (D : (s : Slot κ) → Code s) :
    budget D (List.ofFn S) = ∏ i, (D (S i)).size := by
  simp only [budget,List.map_ofFn,List.prod_ofFn, Function.comp_apply]

/-- Record one representative tested target per signature, chosen from the actual
finite set of targets. (`β` can itself be a family of all chart edge counts.) -/
theorem sparse_test_set {X β : Type*} {B : ℕ} (s : Finset X) (E : X → Fin B) (W : X → β)
    (h : ∀ x ∈ s, ∀ y ∈ s, E x=E y → W x=W y) :
    ∃ t ⊆ s, #t ≤ B ∧ ∀ x ∈ s, ∃ y ∈ t, W y=W x := by
  classical
  let good (i : Fin B) := ∃ x ∈ s, E x=i
  let I := (univ : Finset (Fin B)).filter good
  let v (i : I) : X := ((mem_filter.mp i.property).2 : good i).choose
  have hv (i : I) : v i ∈ s ∧ E (v i)=i := ((mem_filter.mp i.property).2 : good i).choose_spec
  let T := (univ : Finset I).image v
  refine ⟨T, ?_,?_,?_⟩
  · intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact (hv i).1
  · calc
      #T ≤ #(univ : Finset I) := card_image_le
      _ = #I := by simp
      _ ≤ B := by simpa using card_le_card (filter_subset good (univ : Finset (Fin B)))
  · intro x hx
    let i : I := ⟨E x, mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩⟩
    exact ⟨v i, mem_image_of_mem _ (mem_univ _), h _ (hv i).1 _ hx (hv i).2⟩

end Erdos66.DigitDP

namespace Erdos66.Roll.Chart
open Finset
open Erdos66.DigitDP
variable {κ : Type*}

/-- Slots constrained on both sides for every possible pair of near-stage keys. -/
def shared (c : Chart) (k : ℕ) := c.active k ∩ c.active (k-1)

def commonLo (c : Chart) (k : ℕ) := max (c.lo k) (c.lo (k-1))
def commonHi (c : Chart) (k : ℕ) := min (c.hi k) (c.hi (k-1))

theorem mem_shared (c : Chart) (k j : ℕ) :
    j ∈ c.shared k ↔ c.commonLo k ≤ j ∧ j < c.commonHi k := by
  simp only [shared,active,commonLo,commonHi,mem_inter,mem_Ico,max_le_iff,lt_min_iff]
  tauto

private theorem lo_le_end (c : Chart) (k : ℕ) : c.commonLo k ≤ k+1 := by
  have := c.hlo k; have := c.hhi k; have := c.hlo (k-1); have := c.hhi (k-1)
  unfold commonLo; omega

private theorem hi_le_end (c : Chart) (k : ℕ) : c.commonHi k ≤ k+1 :=
  ((min_le_left _ _).trans (c.hhi k)).trans (Nat.le_succ _)

theorem sum_log_place (c : Chart) (d : ℕ) :
    (∑ j ∈ range d, Real.log (c.slot j).r) = Real.log (c.place d) := by
  rw [place,Nat.cast_prod]
  exact (Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (c.slot j).pos.ne')).symm

private theorem prefix_sum {d m : ℕ} (hm : m ≤ d) (f : ℕ → ℝ) :
    (∑ j ∈ range d, if j < m then f j else 0) = ∑ j ∈ range m, f j := by
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_range]; omega

/-- Deterministic fine-target entropy estimate on a stage. Can tolerate an empty
shared interval; in that case the first two terms pay for the whole radix. -/
theorem fine_entropy (c : Chart) (k : ℕ) (z : ℕ → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (h₁ : ∀ j < k+1, j ∈ c.shared k → z j ≤ η*Real.log (c.slot j).r)
    (h₂ : ∀ j < k+1, j ∉ c.shared k → z j ≤ Real.log (c.slot j).r) :
    ∑ j ∈ range (k+1), z j ≤ Real.log (c.place (c.commonLo k)) +
      (Real.log (c.place (k+1))-Real.log (c.place (c.commonHi k))) + η*Real.log (c.place (k+1)) := by
  let f (j : ℕ) := Real.log (c.slot j).r
  let m := c.commonLo k
  let h := c.commonHi k
  have hpt (j : ℕ) (hj : j < k+1) : z j ≤
      (if j < m then f j else 0) + (f j - (if j < h then f j else 0)) + η*f j := by
    have hf : 0 ≤ f j := Real.log_natCast_nonneg _
    have hpos := mul_nonneg hη hf
    by_cases ha : j < m <;> by_cases hb : j < h
    · have : j ∉ c.shared k := by rw [mem_shared]; exact fun H => ha.not_ge H.1
      have := h₂ j hj this
      simp [ha,hb]; dsimp [f] at *; linarith
    · have : j ∉ c.shared k := by rw [mem_shared]; exact fun H => ha.not_ge H.1
      have := h₂ j hj this
      simp [ha,hb]; dsimp [f] at *; linarith
    · have : j ∈ c.shared k := (mem_shared ..).mpr ⟨le_of_not_gt ha,hb⟩
      simpa [ha,hb] using h₁ j hj this
    · have : j ∉ c.shared k := by rw [mem_shared]; exact fun H => hb H.2
      have := h₂ j hj this
      simp [ha,hb]; dsimp [f] at *; linarith
  calc
    _ ≤ ∑ j ∈ range (k+1), ((if j < m then f j else 0)+(f j-(if j < h then f j else 0))+η*f j) :=
      sum_le_sum (fun j hj => hpt j (mem_range.mp hj))
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      prefix_sum (lo_le_end ..), prefix_sum (hi_le_end ..)]; simp only [f, sum_log_place]

/-- Entropy envelope in natural logarithms. -/
noncomputable def stageCost (c : Chart) (k : ℕ) (η : ℝ) : ℝ :=
  Real.log (c.place (c.commonLo k)) +
      (Real.log (c.place (k+1))-Real.log (c.place (c.commonHi k))) + η*Real.log (c.place (k+1))

/-- Full stage, including *all* passive and mismatched digits through the high outer digit. -/
def slotList (S : ℕ → DigitDP.Slot κ) (k : ℕ) := (List.range (k+1)).map S

private theorem budget_range (S : ℕ → DigitDP.Slot κ) (D : (s : DigitDP.Slot κ) → Code s) (d : ℕ) :
    budget D ((List.range d).map S) = ∏ j ∈ range d, (D (S j)).size := by
  induction d with
  | zero => simp [budget]
  | succ d ih => simp [budget, List.range_succ, prod_range_succ] at ih ⊢; simp [ih]

/-- Uniform code across a stage, for a restricted family of queried key pairs
`P`. Active-slot encoders may be index-dependent. On every other digit, the
local table need not have *any* structure beyond deterministic digit addition. -/
theorem stage_codes (c : Chart) (k : ℕ) (P : κ → Prop) (η : ℝ) (hη : 0 ≤ η)
    (S : ℕ → DigitDP.Slot κ) (hr : ∀ j<k+1, (S j).r=(c.slot j).r)
    (hcomp : ∀ j < k+1, j ∈ c.shared k → ∃ D : Code ((S j).rekey (Subtype.val : Subtype P → κ)),
      Real.log D.size ≤ η*Real.log (c.slot j).r) :
    ∃ B : ℕ, 0 < B ∧ Real.log B ≤ c.stageCost k η ∧ ∃ E : ℕ → Fin B, ∀ {n m}, E n=E m →
      ∀ u, P u → ∀ a b, ways (slotList S k) n u a b = ways (slotList S k) m u a b := by
  classical
  let f := (Subtype.val : Subtype P → κ)
  let C (j : ℕ) := (S j).rekey f
  let L := (slotList S k).map (fun s => s.rekey f)
  have hL : L = (List.range (k+1)).map C := by simp [L,slotList,C,Function.comp_def]
  let B := budget canonicalCode L
  let E (n : ℕ) : Fin B := ⟨signature canonicalCode L n,signature_lt _ _ _⟩
  have hlog j (D : Code (C j)) :
      Real.log (canonicalCode (C j)).size ≤ Real.log D.size :=
    Real.log_le_log (by exact_mod_cast codeSize_pos _) (by exact_mod_cast canonicalCode_le D)
  refine ⟨B,(Nat.zero_le _).trans_lt (E 0).isLt, ?_, E, ?_⟩
  · change Real.log (budget canonicalCode L : ℕ) ≤ _
    rw [hL, budget_range, Nat.cast_prod, Real.log_prod (fun j _ => Nat.cast_ne_zero.mpr (codeSize_pos _).ne')]
    apply fine_entropy c k _ η hη
    · intro j hj hm; obtain ⟨D,hD⟩ := hcomp j hj hm; exact (hlog j D).trans hD
    · intro j hj _
      have h := hlog j (fullCode (C j))
      change _ ≤ Real.log (S j).r at h
      rwa [hr j hj] at h
  · intro n m he u hu a b
    have hx := congrArg Fin.val he
    have hs := ways_eq_of_signature canonicalCode (l := L) (n := n) (m := m) hx
    have := congrFun (congrFun (congrFun hs (⟨u,hu⟩ : Subtype P)) a) b
    simpa only [L,ways_rekey] using this

/-- Test actual kernel/score witnesses from a finite set of target integers.
If equal digit tables force equal scores, `T` suffices for the union bound.
This includes an upper-triangular off-diagonal score, its deterministic mean,
and any 'some equal raw' tag test that depends only on the key pair. -/
theorem sparse_stage_tests {X : Type*} (c : Chart) (k : ℕ) (P : κ → Prop) (η : ℝ) (hη : 0 ≤ η)
    (S : ℕ → DigitDP.Slot κ) (hr : ∀ j<k+1, (S j).r=(c.slot j).r)
    (hcomp : ∀ j < k+1, j ∈ c.shared k → ∃ D : Code ((S j).rekey (Subtype.val : Subtype P → κ)),
      Real.log D.size ≤ η*Real.log (c.slot j).r)
    (N : Finset ℕ) (W : ℕ → X)
    (hW : ∀ n ∈ N, ∀ m ∈ N,
      (∀ u, P u → ∀ a b, ways (slotList S k) n u a b = ways (slotList S k) m u a b) → W n=W m) :
    ∃ T ⊆ N, (#T : ℝ) ≤ Real.exp (c.stageCost k η) ∧ ∀ n ∈ N, ∃ m ∈ T, W m=W n := by
  obtain ⟨B,hB,hBound,E,hh⟩ := stage_codes c k P η hη S hr hcomp
  obtain ⟨T,hsub,hcard,hm⟩ := sparse_test_set N E W (fun n hn m hₘ he => hW n hn m hₘ (hh he))
  refine ⟨T,hsub,le_trans (show (#T : ℝ) ≤ (B : ℝ) by exact_mod_cast hcard) ?_,hm⟩
  exact (Real.log_le_iff_le_exp (by exact_mod_cast hB)).mp hBound

end Erdos66.Roll.Chart
