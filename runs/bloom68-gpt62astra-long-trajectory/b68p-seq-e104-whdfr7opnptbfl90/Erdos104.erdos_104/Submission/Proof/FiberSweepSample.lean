import Mathlib

/-! Independent bits on the *labels*, shared by all slices. The conditional
run estimate also prices edits whose distinguished labels have to be sampled. -/
namespace Research104.FiberSweep
noncomputable section
set_option linter.unusedSimpArgs false
open Finset
open scoped Classical
variable {G : Type*} [Fintype G]

abbrev Bits (G : Type*) := G → Bool

def weight (p : ℝ) (s : Bits G) : ℝ := ∏ a, if s a then p else 1-p

def mean (p : ℝ) (f : Bits G → ℝ) : ℝ := ∑ s, weight p s * f s

def Fits (H M : Finset G) (s : Bits G) : Prop :=
  (∀ a ∈ H, s a = true) ∧ (∀ a ∈ M, s a = false)

theorem cylinder (p : ℝ) (H M : Finset G) (hm : Disjoint H M) :
    mean p (fun s => if Fits H M s then 1 else 0) = p ^ H.card * (1-p) ^ M.card := by
  let w (i : G) (b : Bool) : ℝ := if i ∈ H then (if b then p else 0)
    else if i ∈ M then (if b then 0 else 1-p) else if b then p else 1-p
  have term (s : Bits G) : weight p s * (if Fits H M s then 1 else 0) = ∏ i, w i (s i) := by
    by_cases h : Fits H M s
    · rw [if_pos h, mul_one]; apply prod_congr rfl; intro i _
      by_cases hi : i ∈ H
      · simp [w,hi,h.1 i hi]
      · by_cases hj : i ∈ M
        · simp [w,hi,hj,h.2 i hj]
        · simp [w,hi,hj]
    · rw [if_neg h, mul_zero]; symm; simp only [Fits, not_and_or, not_forall] at h
      rcases h with ⟨i,hi,hn⟩ | ⟨i,hi,hn⟩
      · exact prod_eq_zero (mem_univ i) (by cases eq : s i <;> simp_all [w])
      · have nh := Disjoint.notMem_of_mem_right_finset hm hi
        exact prod_eq_zero (mem_univ i) (by cases eq : s i <;> simp_all [w])
  unfold mean; simp_rw [term]; rw [← Fintype.prod_sum]
  have single (i : G) : (∑ b : Bool, w i b) = (if i ∈ H then p else 1) *
      (if i ∈ M then 1-p else 1) := by
    by_cases hi : i ∈ H
    · have nh := Disjoint.notMem_of_mem_left_finset hm hi
      simp [w,hi,nh,Fintype.sum_bool]
    · by_cases hj : i ∈ M <;> simp [w,hi,hj,Fintype.sum_bool]
  simp_rw [single]; rw [prod_mul_distrib]; simp [prod_ite]

theorem mean_one (p : ℝ) : mean p (fun _ : Bits G => 1) = 1 := by
  simpa [Fits] using cylinder p (∅ : Finset G) ∅ (by simp)

theorem mean_const (p c : ℝ) : mean p (fun _ : Bits G => c) = c := by
  have h := mean_one (G := G) p
  simp [mean] at h; simp [mean,← sum_mul,h]

theorem mean_add (p : ℝ) (f g : Bits G → ℝ) :
    mean p (fun s => f s + g s) = mean p f + mean p g := by simp [mean,mul_add,sum_add_distrib]

theorem mean_mul (p c : ℝ) (f : Bits G → ℝ) :
    mean p (fun s => c * f s) = c * mean p f := by simp [mean, mul_left_comm, mul_sum]

theorem mean_sum {J : Type*} (p : ℝ) (S : Finset J) (f : J → Bits G → ℝ) :
    mean p (fun s => ∑ i ∈ S, f i s) = ∑ i ∈ S, mean p (f i) := by
  simp only [mean, mul_sum]; rw [sum_comm]

theorem weight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Bits G) : 0 ≤ weight p s := by
  apply prod_nonneg; intros; split <;> linarith

theorem mean_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {f g : Bits G → ℝ}
    (h : ∀ s, f s ≤ g s) : mean p f ≤ mean p g :=
  sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (weight_nonneg hp hp' s)

/-- A realisation paying both bills. The `+1` avoids separate zero-budget cases. -/
theorem simultaneous {p A B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f g : Bits G → ℝ) (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s)
    (ha : mean p f ≤ A) (hb : mean p g ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ s, f s ≤ 2*(A+1) ∧ g s ≤ 2*(B+1) := by
  let F (s : Bits G) := (A+1)⁻¹*f s + (B+1)⁻¹*g s
  have h₁ : 0 < A+1 := by linarith
  have h₂ : 0 < B+1 := by linarith
  have h : mean p F ≤ mean p (fun _ : Bits G => 2) := by
    rw [mean_const]; dsimp only [F]; rw [mean_add,mean_mul,mean_mul]
    have l : (A+1)⁻¹*mean p f ≤ 1 := (inv_mul_le_iff₀ h₁).2 (by linarith)
    have r : (B+1)⁻¹*mean p g ≤ 1 := (inv_mul_le_iff₀ h₂).2 (by linarith)
    linarith
  have hex : ∃ s, F s ≤ 2 := by
    by_contra! hn
    have pos : ∃ s : Bits G, 0 < weight p s := by
      by_contra! hall
      have := mean_one (G := G) p
      simp [mean,fun s => (hall s).antisymm (weight_nonneg hp hp' s)] at this
    obtain ⟨s,hs⟩ := pos
    exact h.not_gt (sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hn a).le (weight_nonneg hp hp' a))
      ⟨s,mem_univ _,mul_lt_mul_of_pos_left (hn s) hs⟩)
  obtain ⟨s,hs⟩ := hex
  have u := mul_nonneg (inv_nonneg.mpr h₁.le) (hf s)
  have v := mul_nonneg (inv_nonneg.mpr h₂.le) (hg s)
  dsimp only [F] at hs; refine ⟨s, ?_, ?_⟩ <;> rw [mul_comm 2]
  · exact (inv_mul_le_iff₀ h₁).1 (by linarith)
  · exact (inv_mul_le_iff₀ h₂).1 (by linarith)

/-- Number of initial nonsampled entries in a fixed, oriented word. -/
def run (s : Bits G) : List G → ℕ
  | [] => 0
  | a :: l => if s a then 0 else 1 + run s l

theorem mean_condRun {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (H M : Finset G)
    (l : List G) (hm : Disjoint H M) (hn : l.Nodup)
    (fresh : ∀ i ∈ l, i ∉ H ∧ i ∉ M) :
    mean p (fun s => if Fits H M s then (run s l : ℝ) else 0) ≤
      p^H.card * (1-p)^M.card / p := by
  induction l generalizing M with
  | nil =>
    simp only [run,Nat.cast_zero,ite_self,mean_const]; positivity [sub_nonneg.mpr hp']
  | cons a l ih =>
    obtain ⟨na,nm⟩ := fresh a (by simp)
    obtain ⟨nal,hn⟩ := List.nodup_cons.mp hn
    have hd : Disjoint H (insert a M) := by simpa using And.intro na hm
    have eq (s : Bits G) : (if Fits H M s then (run s (a::l) : ℝ) else 0) =
        (if Fits H (insert a M) s then 1 else 0) +
        (if Fits H (insert a M) s then (run s l : ℝ) else 0) := by
      have ins : Fits H (insert a M) s ↔ Fits H M s ∧ s a = false := by simp [Fits]; tauto
      by_cases h : Fits H M s <;> cases e : s a <;> simp [ins,h,e,run]
    simp_rw [eq]; rw [mean_add,cylinder _ _ _ hd]
    have next := ih (insert a M) hd hn (fun i hi => by
      obtain ⟨x,y⟩ := fresh i (List.mem_cons_of_mem _ hi)
      exact ⟨x,by simp only [mem_insert,not_or]; exact ⟨fun (e : i=a) => nal (e ▸ hi),y⟩⟩)
    apply (add_le_add_right next _).trans
    rw [card_insert_of_notMem nm,pow_succ]
    apply (le_div_iff₀ hp).mpr; field_simp; nlinarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr hp') M.card) (sq_nonneg p)]

/-- First-run bills at an unconditional seam, at a sampled endpoint, or after
both distinguished labels of a swap were sampled. -/
theorem run_bill {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (H : Finset G) (l : List G)
    (hn : l.Nodup) (fresh : ∀ i ∈ l, i ∉ H) :
    mean p (fun s => if ∀ a ∈ H, s a = true then (run s l : ℝ) else 0) ≤ p^H.card / p := by
  simpa [Fits] using mean_condRun hp hp' H ∅ l (by simp) hn (by simpa)

end
end Research104.FiberSweep
