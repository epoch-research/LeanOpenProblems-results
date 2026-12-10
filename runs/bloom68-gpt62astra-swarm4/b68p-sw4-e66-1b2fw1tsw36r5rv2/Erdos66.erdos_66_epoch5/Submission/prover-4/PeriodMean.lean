import Submission.StageData

/-! Weighted transfer from full-period counts on a contiguous interval.  The
last incomplete period is bounded using the *same* full-period upper density,
not trivially by its length. -/

noncomputable section
namespace Erdos66.PeriodMean
open Finset

/-- Sum in a half-open interval of given length. -/
def total (u m : ℕ) (w : ℕ → ℝ) : ℝ := ∑ x ∈ Ico u (u+m), w x

open Classical in
def raw (Q : ℕ → Prop) (u C : ℕ) : ℕ := ((Ico u (u+C)).filter Q).card

open Classical in
def select (Q : ℕ → Prop) (p : ℕ → ℝ) (x : ℕ) : ℝ := if Q x then p x else 0

lemma total_add (u i k : ℕ) (w : ℕ → ℝ) : total u (i+k) w = total u i w + total (u+i) k w := by
  unfold total; rw [← Nat.add_assoc, sum_Ico_consecutive _ (by omega) (by omega)]

open Classical in
lemma total_select (Q : ℕ → Prop) (p : ℕ → ℝ) (u m : ℕ) :
    total u m (select Q p) = ∑ x ∈ (Ico u (u+m)).filter Q, p x := by
  classical simp [total,select,sum_filter]
  -- The `DecidablePred` used by this statement is classical.

theorem one_block {Q : ℕ → Prop} {u C : ℕ} {d lo hi α β : ℝ} {w p : ℕ → ℝ}
    (hC : 0 < C) (hw : ∀ x, 0 ≤ w x) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hl : lo*C ≤ d*raw Q u C) (hh : d*raw Q u C ≤ hi*C)
    (hflat : ∀ x ∈ Ico u (u+C), ∀ y ∈ Ico u (u+C),
      d*α*w y ≤ p x ∧ p x ≤ d*β*w y) :
    lo*α*total u C w ≤ total u C (select Q p) ∧
    total u C (select Q p) ≤ hi*β*total u C w := by
  classical
  let I := Ico u (u+C); let Z := I.filter Q
  have hcard : I.card = C := by simp [I]
  have hpos : 0 < (C:ℝ) := by exact_mod_cast hC
  have hb (y) (hy : y ∈ I) : (C:ℝ)*(lo*α*w y) ≤ ∑ x ∈ Z, p x := calc
    _ = (lo*C)*(α*w y) := by ring
    _ ≤ (d*(Z.card:ℝ))*(α*w y) := mul_le_mul_of_nonneg_right hl (mul_nonneg hα (hw _))
    _ = ∑ _x ∈ Z, d*α*w y := by simp; ring
    _ ≤ _ := sum_le_sum fun x hx ↦ (hflat x (mem_filter.mp hx).1 y hy).1
  have ht (y) (hy : y ∈ I) : ∑ x ∈ Z, p x ≤ (C:ℝ)*(hi*β*w y) := calc
    _ ≤ ∑ _x ∈ Z, d*β*w y := sum_le_sum fun x hx ↦ (hflat x (mem_filter.mp hx).1 y hy).2
    _ = (d*(Z.card:ℝ))*(β*w y) := by simp; ring
    _ ≤ (hi*C)*(β*w y) := mul_le_mul_of_nonneg_right hh (mul_nonneg hβ (hw _))
    _ = _ := by ring
  have eq (l m : ℝ) : (∑ y ∈ I, (C:ℝ)*(l*m*w y)) = (C:ℝ)*(l*m*total u C w) := by
    dsimp only [total]; rw [← mul_sum, ← mul_sum]
  have L := sum_le_sum hb; have H := sum_le_sum ht
  simp only [sum_const,nsmul_eq_mul,hcard,eq] at L H
  rw [total_select]
  exact ⟨(le_of_mul_le_mul_left L hpos),(le_of_mul_le_mul_left H hpos)⟩

/-- General near-interval transfer. Only `u ≤ v < u+m` need complete counts;
the last such count can extend beyond the chosen stage interval. The probability
and smoothness tests, in contrast, are required *only inside* the interval.
`E` is an envelope for the smooth weight per site. -/
theorem interval {Q : ℕ → Prop} {u m C : ℕ} {d lo hi α β E : ℝ} {w p : ℕ → ℝ}
    (hC : 0 < C) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (hd : 0 ≤ d) (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hE : 0 ≤ E)
    (henv : ∀ x ∈ Ico u (u+m), w x ≤ E)
    (hcounts : ∀ v ∈ Ico u (u+m), lo*C ≤ d*raw Q v C ∧ d*raw Q v C ≤ hi*C)
    (hflat : ∀ x ∈ Ico u (u+m), ∀ y ∈ Ico u (u+m), x ≤ y+C → y ≤ x+C →
      d*α*w y ≤ p x ∧ p x ≤ d*β*w y) :
    lo*α*(total u m w - C*E) ≤ total u m (select Q p) ∧
    total u m (select Q p) ≤ hi*β*(total u m w + C*E) := by
  classical
  have full (q : ℕ) (hq : q*C ≤ m) :
      lo*α*total u (q*C) w ≤ total u (q*C) (select Q p) ∧
      total u (q*C) (select Q p) ≤ hi*β*total u (q*C) w := by
    induction q with
    | zero => simp [total]
    | succ q ih =>
      rw [Nat.succ_mul] at hq ⊢
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have hv : u+q*C ∈ Ico u (u+m) := mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨hl,hh⟩ := hcounts _ hv
      have hb := one_block hC hw hα hβ hl hh (fun x hx y hy ↦ by
        obtain ⟨hx,hx'⟩ := mem_Ico.mp hx; obtain ⟨hy,hy'⟩ := mem_Ico.mp hy
        exact hflat x (mem_Ico.mpr ⟨by omega,by omega⟩) y (mem_Ico.mpr ⟨by omega,by omega⟩)
          (by omega) (by omega))
      rw [total_add,total_add]; constructor <;> linarith only [h₁,h₂,hb.1,hb.2]
  let q := m/C; let k := m%C; let v := u+q*C
  have hm : q*C+k = m := Nat.div_add_mod' ..
  have hk : k < C := Nat.mod_lt _ hC
  obtain ⟨h₁,h₂⟩ := full q (by omega)
  have hsub {x} (hx : x ∈ Ico v (v+k)) : x ∈ Ico u (u+m) := by
    obtain ⟨h,h'⟩ := mem_Ico.mp hx; dsimp only [v] at *; exact mem_Ico.mpr ⟨by omega,by omega⟩
  have f₁ : total v k w ≤ C*E := calc
    _ ≤ ∑ _ ∈ Ico v (v+k), E := sum_le_sum fun x hx ↦ henv x (hsub hx)
    _ = k*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hE
  have f₀ : 0 ≤ total v k (select Q p) := sum_nonneg fun x _ ↦ by simp [select,apply_ite, hp]
  have f₂ : total v k (select Q p) ≤ hi*β*(C*E) := by
    by_cases hk0 : k=0
    · simp only [hk0,total,Nat.add_zero,Ico_self,sum_empty]; positivity
    have hv : v ∈ Ico u (u+m) := by dsimp only [v]; exact mem_Ico.mpr ⟨by omega,by omega⟩
    rw [total_select]
    let Z := (Ico v (v+k)).filter Q
    have hc : Z.card ≤ raw Q v C := card_le_card fun x hx ↦ mem_filter.mpr
      ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hx).1).1, (mem_Ico.mp (mem_filter.mp hx).1).2.trans_le (by omega)⟩,(mem_filter.mp hx).2⟩
    calc
      _ ≤ ∑ _ ∈ Z, d*β*E := sum_le_sum fun x hx ↦ by
        have hx' := hsub (mem_filter.mp hx).1
        exact (hflat x hx' x hx' (by omega) (by omega)).2.trans
          (mul_le_mul_of_nonneg_left (henv _ hx') (mul_nonneg hd hβ))
      _ = (d*(Z.card:ℝ))*(β*E) := by simp; ring
      _ ≤ (hi*C)*(β*E) := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hd).trans (hcounts v hv).2) (mul_nonneg hβ hE)
      _ = _ := by ring
  have fw : 0 ≤ total v k w := sum_nonneg fun x _ ↦ hw x
  rw [←hm,total_add,total_add]
  change _ ≤ _ + total v k _ ∧ _ + total v k _ ≤ _
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [f₁] : total u (q*C) w + total v k w - C*E ≤ _) (mul_nonneg hlo hα)).trans
    (h₁.trans (le_add_of_nonneg_right f₀)), by nlinarith only [h₂,f₂,mul_nonneg (mul_nonneg hhi hβ) fw]⟩

end Erdos66.PeriodMean
