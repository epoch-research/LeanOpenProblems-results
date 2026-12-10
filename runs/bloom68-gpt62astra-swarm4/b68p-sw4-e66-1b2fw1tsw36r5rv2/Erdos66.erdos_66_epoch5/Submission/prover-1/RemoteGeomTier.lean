import Submission.RemoteGeomWeighted

/-! A single finite tier overhead, over the active windows only (no gap charge).
This is optional: the separate squared charges in RemoteGeomScale are sharper. -/
namespace Erdos66.Geom.Remote
open Finset Layout
variable {A : Layout} {s t H : ℕ} {R : ℕ → ℕ}

def tier (A : Layout) (s t H : ℕ) := H^(2*((A.hi s-A.lo s)+(A.hi t-A.lo t)))

lemma span_cap {l u : ℕ} (g : ℕ → ℕ) (hc : ∀ f, l ≤ f → f < u → g f ≤ H) : span g l u ≤ H^(u-l) := by
  simpa only [Nat.card_Ico] using (Ico l u).prod_le_pow_card g H (fun i hi => hc i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)

/-- One budget bounds all three squared charges. Local `4 K² R²` need only be
bounded on the two active windows; `hi s < lo t` costs no powers for the gap. -/
theorem charges_le_tier (h : Windows A s t) (hr : ∀ f, 0<R f) (hH : 0<H)
    (hc : ∀ f, A.Active s f ∨ A.Active t f → 4*(A.K f)^2*(R f)^2 ≤ H) :
    totalCharge A s t ≤ tier A s t H ∧ oldCharge A s t R ≤ tier A s t H ∧ bigCharge A s t R ≤ tier A s t H := by
  have caps (f) (hf : A.Active s f ∨ A.Active t f) : A.K f ≤ H ∧ codeW A f ≤ H ∧
      (A.K f)^2*(R f)^2 ≤ H ∧ twoCost A (pairV R) f ≤ H := by
    have h₁ : codeW A f ≤ 4*(A.K f)^2*(R f)^2 := Nat.le_mul_of_pos_right _ (pow_pos (hr f) _)
    have h₂ := h₁.trans (hc f hf)
    refine ⟨le_trans ?_ h₂,h₂,?_,?_⟩
    · have := A.hK f; dsimp only [codeW]; nlinarith
    · apply le_trans _ (hc f hf); rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    · apply le_of_eq_of_le _ (hc f hf); dsimp only [twoCost,pairV]; ring
  let o := min (A.hi s) (A.lo t) - A.lo s
  let c := A.hi s-A.lo t; let u := A.hi t-Zidx A s t
  have hs (f) (hl : A.lo s ≤ f) (hu : f < min (A.hi s) (A.lo t)) : A.Active s f := ⟨hl,hu.trans_le (min_le_left ..)⟩
  have ht (f) (hl : Zidx A s t ≤ f) (hu : f < A.hi t) : A.Active t f := ⟨(le_max_right ..).trans hl,hu⟩
  have ho : os A s t A.K ≤ H^o := span_cap _ (fun f hl hu => (caps f (Or.inl (hs f hl hu))).1)
  have hor : os A s t (fun f => (A.K f)^2*(R f)^2) ≤ H^o := span_cap _ (fun f hl hu => (caps f (Or.inl (hs f hl hu))).2.2.1)
  have hc₁ : ov A s t (codeW A) ≤ H^c := span_cap _ (fun f hl hu => (caps f (Or.inl ⟨h.lo.trans hl,hu⟩)).2.1)
  have hc₂ : ov A s t (twoCost A (pairV R)) ≤ H^c := span_cap _ (fun f hl hu => (caps f (Or.inl ⟨h.lo.trans hl,hu⟩)).2.2.2)
  have hu₁ : ts A s t (codeW A) ≤ H^u := span_cap _ (fun f hl hu => (caps f (Or.inr (ht f hl hu))).2.1)
  have hu₂ : ts A s t (twoCost A (pairV R)) ≤ H^u := span_cap _ (fun f hl hu => (caps f (Or.inr (ht f hl hu))).2.2.2)
  have head : boost A A.K s ≤ H^(A.hi s-A.lo s) := span_cap _ (fun f hl hu => (caps f (Or.inl ⟨hl,hu⟩)).1)
  obtain ⟨ws,wt,ls,lt'⟩ := h
  refine ⟨max_le ?_ ?_,?_,?_⟩
  · apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ho 2) (Nat.pow_le_pow_left hc₁ 2)) hu₁).trans
    simp only [←pow_mul,←pow_add,tier]; apply Nat.pow_le_pow_right hH; dsimp [o,c,u,Zidx]; omega
  · apply (Nat.pow_le_pow_left head 2).trans; rw [←pow_mul]; apply Nat.pow_le_pow_right hH; omega
  · apply (Nat.mul_le_mul hor (Nat.pow_le_pow_left hc₁ 2)).trans
    simp only [←pow_mul,←pow_add,tier]; apply Nat.pow_le_pow_right hH; dsimp [o,c]; omega
  · apply (Nat.mul_le_mul (Nat.pow_le_pow_left hc₂ 2) hu₂).trans
    simp only [←pow_mul,←pow_add,tier]; apply Nat.pow_le_pow_right hH; dsimp [c,u,Zidx]; omega

end Erdos66.Geom.Remote
