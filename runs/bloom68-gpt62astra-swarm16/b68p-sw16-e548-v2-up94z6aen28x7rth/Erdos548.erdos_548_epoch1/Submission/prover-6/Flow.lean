import Submission.Ghost

/-! An inequality for branching weights along a finite sequence of observations. -/

set_option linter.unusedSectionVars false
open Finset
namespace Erdos548.Flow

/-- A list of child masses is broad when its deficit dominates each child. -/
def Broad {X : Type*} [Fintype X] (m : ℚ) (a : X → ℚ) : Prop :=
  (∀ x, 0 ≤ a x) ∧ ∀ x, (∑ i, a i) + a x ≤ m

def Kernel (X : Type*) [Fintype X] : Prop := ∀ (m : ℚ) (a b : X → ℚ),
  Broad m a → Broad m b → ∃ c : X → X → ℚ,
    (∀ y, Broad (a y) (c y)) ∧ (∀ t, Broad (b t) (fun y => c y t)) ∧
    (∀ x, c x x = 0) ∧ (∑ y, ∑ t, c y t) + m ≥ (∑ y, a y) + ∑ t, b t

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]

def cut (h : I → X) (x : X) (w : I → ℚ) (i : I) : ℚ := if h i = x then w i else 0

/-- `Chain` gives a witness for weights `w` relative to observations `h :: hs`, starting with
mass `M`. Children need not use the entire parent mass. -/
def Chain : List (I → X) → (I → ℚ) → ℚ → Prop
  | [], w, M => ∑ i, w i ≤ M
  | h :: l, w, M => ∃ b : X → ℚ, Broad M b ∧ ∀ x, Chain l (cut h x w) (b x)

theorem broad_sum_le {m : ℚ} {a : X → ℚ} (h : Broad m a) (x : X) : (∑ z, a z) ≤ m :=
  (le_add_of_nonneg_right (h.1 x)).trans (h.2 x)

theorem broad_entry_le {m : ℚ} {a : X → ℚ} (h : Broad m a) (x : X) : a x ≤ m :=
  (le_add_of_nonneg_left (sum_nonneg fun i _ => h.1 i)).trans (h.2 x)

theorem localKernel [Nonempty X] : Kernel X := by
  intro m a b ha hb
  let x := Classical.arbitrary X
  obtain ⟨c,hc,hd,_,_,hr,hs,hm⟩ := ES15.ghost ((ha.1 x).trans (broad_entry_le ha x))
    ha.1 hb.1 (broad_sum_le ha x) (broad_sum_le hb x)
    (fun i => by simpa [add_comm] using ha.2 i) (fun i => by simpa [add_comm] using hb.2 i)
  exact ⟨c, fun y => ⟨hc y, fun t => (add_comm ..).trans_le (hr y t)⟩,
    fun t => ⟨fun y => hc y t, fun y => (add_comm ..).trans_le (hs y t)⟩, hd,
    hm.trans_eq (add_comm ..)⟩

theorem cut_nonneg (h : I → X) (x : X) {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) (i : I) :
    0 ≤ cut h x w i := by simp [cut]; split <;> simp_all

@[simp] theorem sum_cut (h : I → X) (w : I → ℚ) (i : I) : ∑ x, cut h x w i = w i := by
  classical simp [cut]

lemma total_cut (h : I → X) (w : I → ℚ) : (∑ x, ∑ i, cut h x w i) = ∑ i, w i := by
  rw [sum_comm]; simp

theorem sum_le_of_chain [Nonempty X] {l : List (I → X)} {M : ℚ} {w : I → ℚ}
    (h : Chain l w M) : ∑ i, w i ≤ M := by
  induction l generalizing M w with
  | nil => exact h
  | cons t l ih =>
    obtain ⟨b,hb,ht⟩ := h
    rw [← total_cut t w]
    exact (sum_le_sum fun x _ => ih (ht x)).trans (broad_sum_le hb (Classical.arbitrary X))

/-- Couple an additional observation to a given branching law. -/
theorem extend [Nonempty X] (hk : Kernel X) (l : List (I → X)) (w : I → ℚ) (M : ℚ) (a : X → ℚ)
    (hw : ∀ i, 0 ≤ w i) (h : Chain l w M) (ha : Broad M a) :
    ∃ g : I → X → ℚ,
      (∀ i, Broad (w i) (g i)) ∧ (∀ y, Chain l (fun i => g i y) (a y)) ∧
      (∀ i y, 0 < g i y → 0 < a y ∧ ∀ t ∈ l, t i ≠ y) ∧
      (∑ i, w i) - (∑ i, ∑ y, g i y) ≤ M - ∑ y, a y := by
  classical
  induction l generalizing w M a with
  | nil =>
    change (∑ i, w i) ≤ M at h
    have hM : 0 ≤ M := (sum_nonneg fun i _ => hw i).trans h
    let g (i : I) (y : X) := (w i / M) * a y
    have rat (i : I) : 0 ≤ w i / M := div_nonneg (hw i) hM
    have totalrat : (∑ i, w i / M) ≤ 1 := by
      rw [← sum_div]
      by_cases he : M = 0
      · simp [he]
      · exact (div_le_one (lt_of_le_of_ne hM (Ne.symm he))).mpr h
    have hrat (i : I) : (w i / M) * M = w i := by
      by_cases he : M = 0
      · have hi : w i ≤ ∑ j, w j := single_le_sum (fun j _ => hw j) (mem_univ _)
        have : w i = 0 := by linarith [hw i]
        simp [he,this]
      · exact div_mul_cancel₀ _ he
    refine ⟨g, fun i => ⟨fun y => mul_nonneg (rat i) (ha.1 y), ?_⟩, ?_, ?_, ?_⟩
    · intro y
      dsimp only [g]; rw [← mul_sum, ← mul_add]
      exact (mul_le_mul_of_nonneg_left (ha.2 y) (rat i)).trans_eq (hrat i)
    · intro y
      change (∑ i, w i / M * a y) ≤ a y
      simpa only [← sum_mul, one_mul] using mul_le_mul_of_nonneg_right totalrat (ha.1 y)
    · intro i y hg
      refine ⟨?_, by simp⟩
      by_contra! hy
      have := le_antisymm hy (ha.1 y)
      simp [g,this] at hg
    · have hsub : 0 ≤ M - ∑ y, a y := sub_nonneg.mpr (broad_sum_le ha (Classical.arbitrary X))
      calc
        _ = (∑ i, w i / M) * (M - ∑ y, a y) := by
          dsimp only [g]; rw [mul_sub, sum_mul, sum_mul]; simp only [← mul_sum, hrat]
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right totalrat hsub
  | cons t l ih =>
    obtain ⟨b,hb,hb'⟩ := h
    obtain ⟨c,hc1,hc2,hc0,hcost⟩ := hk M a b ha hb
    choose gt hgt hgt' hprop hgtM using fun z => ih (cut t z w) (b z) (fun y => c y z)
      (cut_nonneg t z hw) (hb' z) (hc2 z)
    let g (i : I) (y : X) := gt (t i) i y
    have g0 (z : X) (i : I) (hz : t i ≠ z) (y : X) : gt z i y = 0 := by
      have h1 := broad_entry_le (hgt z i) y
      simp [cut,hz] at h1
      exact le_antisymm h1 ((hgt z i).1 y)
    have sliceEq (z y) : cut t z (fun i => g i y) = fun i => gt z i y := by
      funext i; by_cases hi : t i = z
      · simp [cut,g,hi]
      · simp [cut,hi,g0 z i hi]
    refine ⟨g, fun i => ?_, fun y => ⟨c y,hc1 y,fun z => by rw [sliceEq]; exact hgt' z y⟩, ?_, ?_⟩
    · simpa [cut,g] using hgt (t i) i
    · intro i y hg
      obtain ⟨hc, hrest⟩ := hprop (t i) i y hg
      refine ⟨hc.trans_le (broad_entry_le (hc1 y) (t i)), ?_⟩
      intro θ hθ
      rcases List.mem_cons.mp hθ with rfl | hh
      · exact fun he => by simp [he, hc0] at hc
      · exact hrest _ hh
    · have hsumg : (∑z,∑i,∑y,gt z i y) = ∑ i, ∑ y, g i y := by
        rw [sum_comm]; apply sum_congr rfl
        intro i _; rw [sum_comm]; apply sum_congr rfl
        intro y _; simp_rw [← congrFun (sliceEq _ _) i]; exact sum_cut _ _ _
      have hsum := sum_le_sum (s := (univ : Finset X)) (fun z _ => hgtM z)
      simp only [sum_sub_distrib,total_cut, hsumg] at hsum
      rw [show (∑ z, ∑ y, c y z) = ∑ y, ∑ z, c y z from sum_comm] at hsum
      linarith

/-- Pull a chain up to a product outcome, on a single sheet. -/
lemma sheet (l : List (I → X)) (w : I → ℚ) (M) (h : Chain l w M) (y : X) :
    Chain (l.map fun t => t ∘ Prod.fst) (fun j : I × X => if j.2 = y then w j.1 else 0) M := by
  classical
  induction l generalizing w M with
  | nil => simpa [Chain, Fintype.sum_prod_type] using h
  | cons t l ih =>
    obtain ⟨b, hb, h'⟩ := h
    refine ⟨b,hb,?_⟩
    intro z
    convert ih (cut t z w) _ (h' z) using 2
    simp only [cut, Function.comp_apply]
    split <;> split <;> simp_all

lemma broad_zero : Broad (0 : ℚ) (fun _ : X => 0) := by simp [Broad]

/-- Retain any old chain, adding an observation of the second coordinate at the end. -/
lemma append_coordinate (l : List (I → X)) (w : I → ℚ) (M) (h : Chain l w M) (g : I → X → ℚ)
    (hb : ∀ i, Broad (w i) (g i)) :
    Chain ((l.map fun t => t ∘ Prod.fst) ++ [Prod.snd]) (fun j : I × X => g j.1 j.2) M := by
  classical
  induction l generalizing w M g with
  | nil =>
    refine ⟨fun y => ∑ i, g i y, ⟨fun y => sum_nonneg fun i _ => (hb i).1 y, ?_⟩, ?_⟩
    · intro y
      rw [sum_comm, ← sum_add_distrib]
      exact (sum_le_sum fun i _ => (hb i).2 y).trans h
    · intro y; simp [Chain,cut,Fintype.sum_prod_type]
  | cons t l ih =>
    obtain ⟨b,hb',hc'⟩ := h
    refine ⟨b,hb',fun x => ih (cut t x w) (b x) (hc' x) (fun i y => cut t x (fun i => g i y) i) ?_⟩
    intro i; by_cases hi : t i = x
    · simpa [cut,hi] using hb i
    · simpa [cut,hi] using (broad_zero (X := X))

end Erdos548.Flow
