import Submission.R970.SteeringBand2

/-! # Bounded steering for ascending Rosser pairs

Starting with log-height `Y ∈ [.01 L,.1 L]` and previous prime-log `t ≤ Y/3`, a rectangle
of two to five prime pairs of absolute reciprocal mass arrives at log-height in `[.60L,.61L]`.
The polynomial cutoffs are *strict* even if the input state only satisfies weak regularity.
The number of paths is counted with the original (unconditioned) weights. -/

namespace Erdos970.Steer2
open Finset Real
noncomputable section

abbrev Pair := ℕ × ℕ

/-- Product of the chronological prime pairs in a steering word. -/
def val : List Pair → ℕ
  | [] => 1
  | (p,q)::w => (p*q)*val w

/-- Physical log-state after a chronological word; all logarithms are true prime logs. -/
def height (z : ℝ) : List Pair → ℝ
  | [] => z
  | (p,q)::w => height (z+log p+log q) w

def last (t : ℝ) : List Pair → ℝ
  | [] => t
  | (_,q)::w => last (log q) w

/-- Literal rising-prime choices with the strict cube test. -/
def Admits (z t : ℝ) : List Pair → Prop
  | [] => True
  | (p,q)::w => p.Prime ∧ q.Prime ∧ t < log p ∧ log p < log q ∧
      2*log q < z+log p ∧ Admits (z+log p+log q) (log q) w

def bp (r : ℝ) : ℝ := (r-1)/2 - 1/100
def bq (r : ℝ) : ℝ := (r-1)/2 + 1/100

def ps (y r : ℝ) := primes (bp r*y) ((bp r+1/1000)*y)
def qs (y r : ℝ) := primes (bq r*y) ((bq r+1/1000)*y)

/-- A global Cartesian rectangle: the bands at later steps depend only on the *intended*
height, never on which primes were chosen. -/
def rect (n : ℕ) (y r : ℝ) : Finset (List Pair) :=
  match n with
  | 0 => {[]}
  | j+1 => (((ps y r ×ˢ qs y r) ×ˢ rect j (r*y) r).map
      ⟨fun u => u.1 :: u.2, fun _ _ h => Prod.ext_iff.mpr (List.cons.inj h)⟩)

lemma mem_rect_succ {n y r w} : w ∈ rect (n+1) y r ↔
    ∃ p ∈ ps y r, ∃ q ∈ qs y r, ∃ tail ∈ rect n (r*y) r, w=(p,q)::tail := by
  constructor
  · intro hw
    obtain ⟨⟨⟨p,q⟩,v⟩, h, heq⟩ := mem_map.mp hw
    simp only [mem_product] at h
    exact ⟨p,h.1.1,q,h.1.2,v,h.2,heq.symm⟩
  · rintro ⟨p,hp,q,hq,v,hv,rfl⟩
    exact mem_map.mpr ⟨((p,q),v),mem_product.mpr ⟨mem_product.mpr ⟨hp,hq⟩,hv⟩,rfl⟩

lemma rect_length {n : ℕ} {y r w} (hw : w ∈ rect n y r) : w.length = n := by
  induction n generalizing y w with
  | zero =>
    obtain rfl : w=[] := by simpa [rect] using hw
    rfl
  | succ n ih =>
    obtain ⟨p,_,q,_,v,hv,rfl⟩ := mem_rect_succ.mp hw
    simp [ih hv]

lemma val_pos {z t w} (h : Admits z t w) : 0 < val w := by
  induction w generalizing z t with
  | nil => simp [val]
  | cons a w ih =>
    rcases a with ⟨p,q⟩
    exact Nat.mul_pos (Nat.mul_pos h.1.pos h.2.1.pos) (ih h.2.2.2.2.2)

lemma height_eq {z t w} (h : Admits z t w) : height z w = z+log (val w) := by
  induction w generalizing z t with
  | nil => simp [val,height]
  | cons a w ih =>
    rcases a with ⟨p,q⟩
    have ht := h.2.2.2.2.2
    have hv : (val w : ℝ) ≠ 0 := by exact_mod_cast (val_pos ht).ne'
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne_zero
    simp only [height,val,Nat.cast_mul,ih ht,log_mul (mul_ne_zero hp hq) hv,log_mul hp hq]
    ring

lemma rates {r : ℝ} (hr : 1.85 ≤ r) (hr' : r ≤ 2.55) :
    1/3 ≤ bp r ∧ bp r ≤ 4/5 ∧ 1/3 ≤ bq r ∧ bq r ≤ 4/5 := by
  dsimp [bp,bq]; constructor <;> (try constructor) <;> (try constructor) <;> linarith

lemma step {y r z t : ℝ} (hy : 0 < y) (hr : 1.85 ≤ r) (hr' : r ≤ 2.55)
    (hzy : y ≤ z) (hyz : z ≤ 1.003*y) (hreg : 3*t ≤ z) {p q}
    (hp : p ∈ ps y r) (hq : q ∈ qs y r) :
    p.Prime ∧ q.Prime ∧ t < log p ∧ log p < log q ∧ 2*log q < z+log p ∧
    r*y ≤ z+log p+log q ∧ z+log p+log q ≤ 1.003*(r*y) ∧
    3*log q ≤ z+log p+log q := by
  obtain ⟨hp',hpl,hpu⟩ := mem_primes hp
  obtain ⟨hq',hql,hqu⟩ := mem_primes hq
  dsimp [bp,bq] at hpl hpu hql hqu
  have hry := mul_le_mul_of_nonneg_right hr hy.le
  have hry' := mul_le_mul_of_nonneg_right hr' hy.le
  exact ⟨hp',hq',by nlinarith,by nlinarith,by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

lemma rect_spec {n : ℕ} {r y z t : ℝ} (hy : 0 < y) (hr : 1.85 ≤ r) (hr' : r ≤ 2.55)
    (hzy : y ≤ z) (hyz : z ≤ 1.003*y) (hreg : 3*t ≤ z) {w} (hw : w ∈ rect n y r) :
    Admits z t w ∧ r^n*y ≤ height z w ∧ height z w ≤ 1.003*(r^n*y) ∧
    3*last t w ≤ height z w := by
  induction n generalizing y z t w with
  | zero =>
    obtain rfl : w = [] := by simpa only [rect,mem_singleton] using hw
    simpa only [Admits,height,last,pow_zero,one_mul,true_and] using And.intro hzy (And.intro hyz hreg)
  | succ n ih =>
    obtain ⟨p,hp,q,hq,v,hv,rfl⟩ := mem_rect_succ.mp hw
    obtain ⟨hp',hq',h₁,h₂,h₃,h₄,h₅,h₆⟩ := step hy hr hr' hzy hyz hreg hp hq
    obtain ⟨hA,hB,hC,hD⟩ := ih (mul_pos (by linarith) hy) h₄ h₅ h₆ hv
    exact ⟨⟨hp',hq',h₁,h₂,h₃,hA⟩,by simpa [pow_succ,mul_assoc,height] using hB,
      by simpa [pow_succ,mul_assoc,height] using hC,hD⟩

lemma rect_mass_succ (n : ℕ) (y r : ℝ) :
    (∑ w ∈ rect (n+1) y r, (val w : ℝ)⁻¹) =
      (∑ p ∈ ps y r, (p:ℝ)⁻¹)*(∑ q ∈ qs y r, (q:ℝ)⁻¹)*
        (∑ v ∈ rect n (r*y) r, (val v:ℝ)⁻¹) := by
  rw [rect,sum_map,sum_product]
  simp_rw [sum_product]
  change (∑ p ∈ ps y r, ∑ q ∈ qs y r, ∑ v ∈ rect n (r*y) r,
      (((p*q*val v:ℕ):ℝ))⁻¹) = _
  rw [mul_assoc, sum_mul_sum]; simp_rw [sum_mul_sum, mul_sum]
  simp only [Nat.cast_mul,mul_inv_rev]; congr! 3; ring


lemma rect_mass {Y0 : ℝ} (hY0 : 1 ≤ Y0)
    (mass : ∀ Y:ℝ, Y0 ≤ Y → ∀ c:ℝ, 1/3 ≤ c → c ≤ 4/5 →
        (1/10000 : ℝ) ≤ ∑ p ∈ primes (c*Y) ((c+1/1000)*Y), (p:ℝ)⁻¹)
    (n : ℕ) {y r : ℝ} (hy : Y0 ≤ y) (hr : 1.85 ≤ r) (hr' : r ≤ 2.55) :
    (1/10000:ℝ)^(2*n) ≤ ∑ w ∈ rect n y r, (val w:ℝ)⁻¹ := by
  induction n generalizing y with
  | zero => simp [rect,val]
  | succ n ih =>
    rw [rect_mass_succ, Nat.mul_succ, pow_add]
    obtain ⟨hpc,hpc',hqc,hqc'⟩ := rates hr hr'
    have h1 := mass y hy (bp r) hpc hpc'
    have h2 := mass y hy (bq r) hqc hqc'
    have h3 := ih (y := r*y) (hy.trans (le_mul_of_one_le_left (by linarith) (by linarith)))
    calc
      _ = (1/10000:ℝ)*(1/10000)*(1/10000)^(2*n) := by ring
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3 (by positivity) (by positivity)

private lemma pow_choice {T : ℝ} (hT : 6 ≤ T) (hT' : T ≤ 60) :
    ∃ j:ℕ, 2 ≤ j ∧ j ≤ 5 ∧ (1.85:ℝ)^j ≤ T ∧ T ≤ (2.55:ℝ)^j := by
  by_cases h : T ≤ 6.4
  · exact ⟨2,by decide,by decide,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h' : T ≤ 16
  · exact ⟨3,by decide,by decide,by norm_num; linarith,by norm_num; linarith⟩
  by_cases h'' : T ≤ 40
  · exact ⟨4,by decide,by decide,by norm_num; linarith,by norm_num; linarith⟩
  exact ⟨5,by decide,by decide,by norm_num; linarith,by norm_num; linarith⟩

lemma radius {L y : ℝ} (hL : 0 < L) (hlo : L/100 ≤ y) (hhi : y ≤ L/10) :
    ∃ j : ℕ, 2 ≤ j ∧ j ≤ 5 ∧ ∃ r:ℝ, 1.85 ≤ r ∧ r ≤ 2.55 ∧ r^j*y=0.6*L := by
  have hy : 0 < y := by linarith
  let T : ℝ := 0.6*L/y
  have hT : 6 ≤ T := (le_div_iff₀ hy).mpr (by linarith)
  have hT' : T ≤ 60 := (div_le_iff₀ hy).mpr (by linarith)
  obtain ⟨j,hj,hj',hl,hu⟩ := pow_choice hT hT'
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  let r : ℝ := T ^ (j:ℝ)⁻¹
  have hr0 : 0 ≤ r := rpow_nonneg (by linarith) _
  have heq : r^j = T := by
    dsimp [r]; rw [← rpow_natCast, ← rpow_mul (by linarith : 0 ≤ T),inv_mul_cancel₀ hj0.ne',rpow_one]
  refine ⟨j,hj,hj',r,?_,?_,?_⟩
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ) ≤ 1.85) hr0 (by omega : j ≠ 0)).mp
    simpa only [heq] using hl
  · apply (pow_le_pow_iff_left₀ hr0 (by norm_num : (0:ℝ) ≤ 2.55) (by omega : j ≠ 0)).mp
    simpa only [heq] using hu
  · rw [heq]; exact div_mul_cancel₀ _ hy.ne'

/-- Main finite steering theorem. The mass lower is the same for every macro height, and
all allowed words have the same length, between 2 and 5. -/
theorem steering : ∃ L0 : ℝ, 0 < L0 ∧ ∀ {L y t : ℝ}, L0 ≤ L → L/100 ≤ y → y ≤ L/10 →
    3*t ≤ y → ∃ j : ℕ, 2 ≤ j ∧ j ≤ 5 ∧ ∃ r : ℝ,
    1.85 ≤ r ∧ r ≤ 2.55 ∧ (r^j*y = 0.6*L) ∧
    (1/10000:ℝ)^10 ≤ ∑ w ∈ rect j y r, (val w:ℝ)⁻¹ ∧
    ∀ w ∈ rect j y r, w.length = j ∧ Admits y t w ∧
      0.6*L ≤ height y w ∧ height y w ≤ 0.61*L ∧ 3*last t w ≤ height y w := by
  obtain ⟨Y0,hY0,mY⟩ := band_floor
  refine ⟨100*Y0,by linarith,?_⟩
  intro L y t hL hlo hhi hreg
  have hl : 0 < L := by linarith
  have hy : Y0 ≤ y := by linarith
  obtain ⟨j,hj,hj',r,hr,hr',heq⟩ := radius hl hlo hhi
  refine ⟨j,hj,hj',r,hr,hr',heq,?_,?_⟩
  · apply le_trans _ (rect_mass hY0 mY j hy hr hr')
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · intro w hw
    have hs := rect_spec (show 0 < y by linarith) hr hr' (le_refl y) (by linarith) hreg hw
    rw [heq] at hs
    exact ⟨rect_length hw,hs.1,hs.2.1,by linarith [hs.2.2.1],hs.2.2.2⟩

end
end Erdos970.Steer2
