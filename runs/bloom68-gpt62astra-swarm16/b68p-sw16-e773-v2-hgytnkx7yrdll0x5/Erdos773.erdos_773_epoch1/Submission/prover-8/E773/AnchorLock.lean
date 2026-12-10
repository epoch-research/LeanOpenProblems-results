import Submission.E773.Reciprocal
import Submission.E773.SqReturns

/-! Cross-anchored phases on the dense row set. -/
noncomputable section
namespace E773.Reciprocal
open Finset

/-- Cross multiplication eliminates the row phase, without lifting it beforehand. -/
theorem cross_anchors {u d₁ d₂ x w : ℝ} {y₁ y₂ : ℤ}
    (h₁ : AlmostInt w ((y₁:ℝ)*u-x*d₁)) (h₂ : AlmostInt w ((y₂:ℝ)*u-x*d₂)) :
    AlmostInt ((|(y₁:ℝ)|+|(y₂:ℝ)|)*w) (((y₂:ℝ)*d₁-(y₁:ℝ)*d₂)*x) := by
  convert (h₂.zmul y₁).sub (h₁.zmul y₂) using 1 <;> ring

lemma two_anchor_error {u d x lam w er : ℝ} {y xᵢ q : ℤ} (hx : (xᵢ:ℝ)=x)
    (h : AlmostInt w ((y:ℝ)*u-x*d)) (h' : AlmostInt er ((y:ℝ)*lam-(q:ℝ)*d)) :
    AlmostInt (|(q:ℝ)| * w + |x| * er) ((y:ℝ)*((q:ℝ)*u-lam*x)) := by
  subst x
  convert (h.zmul q).sub (h'.zmul xᵢ) using 1; ring

/-- The pure two-column slope lock. The larger upstream simplification below
replaces all the displayed budgets by powers of one cost. -/
theorem lock_columns {Y K : ℕ} {M : Finset ℤ} {m₀ y₁ y₂ : ℤ} {A : ℤ → ℝ}
    {d₁ d₂ w B C E : ℝ} (hK : 1 ≤ K) (hWY : 8*K ≤ Y) (hden : Y ≤ K*M.card)
    (hM : ∀ m ∈ M, 0 ≤ m ∧ m ≤ (Y:ℤ)) (hw : 0 ≤ w)
    (hy : y₁ ≠ 0) (hw₁ : 1024*(K:ℝ)^3 * ((|(y₁:ℝ)|+|(y₂:ℝ)|)*w) * (Y:ℝ)^2 ≤ 1)
    (hh : ∀ m ∈ M,
      AlmostInt w ((y₁:ℝ)*A m-((m:ℝ)^2-(m₀:ℝ)^2)*d₁) ∧
      AlmostInt w ((y₂:ℝ)*A m-((m:ℝ)^2-(m₀:ℝ)^2)*d₂))
    (herr : (Int.gcd y₁ y₂:ℝ)*(512*(K:ℝ)^5*((|(y₁:ℝ)|+|(y₂:ℝ)|)*w)/(Y:ℝ)^2)/|(y₁:ℝ)| ≤ C)
    (hx : ∀ m ∈ M, |(m:ℝ)^2-(m₀:ℝ)^2| ≤ B)
    (hE : (64*(K:ℝ)^3)*(Int.gcd y₁ y₂:ℝ)*w+B*C ≤ E)
    (hw₂ : (|(y₂:ℝ)|+|(y₁:ℝ)|)*E < 1) :
    ∃ (Q : ℕ) (γ : ℝ), 1 ≤ Q ∧ Q ≤ (64*K^3)*(Int.gcd y₁ y₂)^2 ∧
      ∀ m ∈ M, AlmostInt ((Int.gcd y₁ y₂:ℝ)*E/|(y₁:ℝ)|)
        ((Q:ℝ)*A m-γ*((m:ℝ)^2-(m₀:ℝ)^2)) := by
  let g := Int.gcd y₁ y₂
  let T := 512*(K:ℝ)^5*((|(y₁:ℝ)|+|(y₂:ℝ)|)*w)/(Y:ℝ)^2
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hC : 0 ≤ C := (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) (abs_nonneg _)).trans herr
  obtain ⟨q,hq,hq',h⟩ := SqReturns.square_shift_returns (α:=(y₂:ℝ)*d₁-(y₁:ℝ)*d₂)
      (b:=0) (c:=(m₀:ℝ)^2) hK hWY hden hM (by positivity) hw₁
      (by intro m hm; simpa [AlmostInt] using cross_anchors (hh m hm).1 (hh m hm).2)
  have hnear : AlmostInt T ((q:ℝ)*((y₂:ℝ)*d₁-(y₁:ℝ)*d₂)) := h
  obtain ⟨lam,h₁,h₂⟩ := bezout_sloper (q:=(q:ℤ)) hy (by simpa using hnear)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by intro h; exact hy ((Int.gcd_eq_zero_iff.mp h).1))
  refine ⟨q*g^2, (g:ℝ)*lam, Nat.mul_pos (by omega) (pow_pos (by omega) _), Nat.mul_le_mul_right _ hq', ?_⟩
  intro m hm
  let x := (m:ℝ)^2-(m₀:ℝ)^2
  have hqg : ((q*g:ℕ):ℝ) ≤ 64*(K:ℝ)^3*(g:ℝ) := by
    push_cast; gcongr; exact_mod_cast hq'
  have hb : |x| ≤ B := hx m hm
  have bound {y : ℤ} {d : ℝ} (hyu : AlmostInt w ((y:ℝ)*A m-x*d))
      (hyl : AlmostInt C ((y:ℝ)*lam-(q*g:ℕ)*d)) :
      AlmostInt E ((y:ℝ)*(((q*g:ℕ):ℝ)*A m-lam*x)) := by
    have ht := two_anchor_error (xᵢ:=m^2-m₀^2) (q:=(q*g:ℕ))
      (show ((m^2-m₀^2:ℤ):ℝ)=x by push_cast; rfl) hyu (by simpa using hyl)
    simp only [Int.cast_natCast, Nat.abs_cast] at ht
    exact ht.mono ((add_le_add (mul_le_mul_of_nonneg_right hqg hw)
      (mul_le_mul_of_nonneg_right hb hC)).trans hE)
  have ht := gcd_fine hy
    (bound (hh m hm).1 (by simpa [g] using h₁.mono hC))
    (bound (hh m hm).2 (by simpa [g] using h₂.mono herr)) hw₂
  convert ht using 1; push_cast; change _ = (g:ℝ)*(_-_); dsimp [x]; ring

/-- Elementary size bound for a square difference inside the root interval. -/
theorem abs_sq_sub_sq_le {Y : ℕ} {a b : ℤ} (ha : a ∈ Icc (0:ℤ) Y)
    (hb : b ∈ Icc (0:ℤ) Y) : |(a:ℝ)^2-(b:ℝ)^2| ≤ (Y:ℝ)^2 := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp ha
  obtain ⟨h₃,h₄⟩ := mem_Icc.mp hb
  have h₅ := pow_le_pow_left₀ h₁ h₂ 2
  have h₆ := pow_le_pow_left₀ h₃ h₄ 2
  exact_mod_cast abs_le.mpr (show -(Y:ℤ)^2 ≤ a^2-b^2 ∧ a^2-b^2 ≤ (Y:ℤ)^2 by
    constructor <;> linarith [sq_nonneg a, sq_nonneg b])

/-- A single integer upper bound on the density cost, inverse tooth separation,
gcd, and cross-error numerator suffices. In particular the final denominator
and error numerator do not involve any power of the prime scale. -/
theorem lock_poly {Y K : ℕ} {M : Finset ℤ} {m₀ y₁ y₂ : ℤ} {A : ℤ → ℝ} {d₁ d₂ : ℝ}
    (hK : 1 ≤ K) (hWY : 8*K ≤ Y) (hden : Y ≤ K*M.card) (hM : M ⊆ Icc (0:ℤ) Y)
    (hm₀ : m₀ ∈ Icc (0:ℤ) Y) (h₁ : |(y₁:ℝ)| ≤ (Y:ℝ)^2) (h₂ : |(y₂:ℝ)| ≤ (Y:ℝ)^2)
    (hgap : (Y:ℝ)^2 ≤ (K:ℝ) * |(y₁:ℝ)|) (hg : Int.gcd y₁ y₂ ≤ K)
    (hh : ∀ m ∈ M,
      AlmostInt ((K:ℝ)*(Y:ℝ)^2/rootN Y) ((y₁:ℝ)*A m-((m:ℝ)^2-(m₀:ℝ)^2)*d₁) ∧
      AlmostInt ((K:ℝ)*(Y:ℝ)^2/rootN Y) ((y₂:ℝ)*A m-((m:ℝ)^2-(m₀:ℝ)^2)*d₂)) :
    ∃ (Q : ℕ) (γ : ℝ), 1 ≤ Q ∧ Q ≤ 64*K^5 ∧ ∀ m ∈ M,
      AlmostInt ((2048*(K:ℝ)^10)/rootN Y) ((Q:ℝ)*A m-γ*((m:ℝ)^2-(m₀:ℝ)^2)) := by
  have hY : 2 ≤ Y := by omega
  have hypos : (0:ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hy1 : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hg' : (Int.gcd y₁ y₂:ℝ) ≤ K := by exact_mod_cast hg
  have hKY : (K:ℝ) ≤ Y := by exact_mod_cast (by omega : K ≤ Y)
  let N : ℝ := rootN Y
  have hn : N = (Y:ℝ)^100 := by dsimp [N,rootN]; norm_cast
  have hN : 0 < N := by rw [hn]; positivity
  have hs : |(y₁:ℝ)|+|(y₂:ℝ)| ≤ 2*(Y:ℝ)^2 := by linarith only [h₁,h₂]
  have hp : 0 < |(y₁:ℝ)| := by
    by_contra! hb
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K (α:=ℝ)) hb
    nlinarith [sq_pos_of_pos hypos]
  have hbudget : 8192*(K:ℝ)^8*(Y:ℝ)^6 ≤ N := by
    calc
      _ ≤ (Y:ℝ)^13*(Y:ℝ)^8*(Y:ℝ)^6 := by
        gcongr
        exact (by norm_num : (8192:ℝ) = 2^13).le.trans (pow_le_pow_left₀ (by norm_num) hy1 _)
      _ = (Y:ℝ)^27 := by ring
      _ ≤ N := by rw [hn]; exact pow_le_pow_right₀ (by linarith) (by decide)
  let w : ℝ := (K:ℝ)*(Y:ℝ)^2/N
  let C : ℝ := 1024*(K:ℝ)^8/N
  let E : ℝ := 2048*(K:ℝ)^8*(Y:ℝ)^2/N
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hK48 : (K:ℝ)^4 ≤ (K:ℝ)^8 := pow_le_pow_right₀ hK' (by decide)
  have hK58 : (K:ℝ)^5 ≤ (K:ℝ)^8 := pow_le_pow_right₀ hK' (by decide)
  have hY46 : (Y:ℝ)^4 ≤ (Y:ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
  have hbudget' : 2048*(K:ℝ)^4*(Y:ℝ)^6 ≤ N := calc
    _ ≤ 8192*(K:ℝ)^8*(Y:ℝ)^6 := by gcongr; norm_num
    _ ≤ N := hbudget
  have hbudget'' : 4096*(K:ℝ)^8*(Y:ℝ)^4 < N := calc
    _ < 8192*(K:ℝ)^8*(Y:ℝ)^4 := by gcongr; norm_num
    _ ≤ 8192*(K:ℝ)^8*(Y:ℝ)^6 := by gcongr
    _ ≤ N := hbudget
  have hsmall : 1024*(K:ℝ)^3*((|(y₁:ℝ)|+|(y₂:ℝ)|)*w)*(Y:ℝ)^2 ≤ 1 := by
    calc
      _ ≤ 1024*(K:ℝ)^3*(2*(Y:ℝ)^2*w)*(Y:ℝ)^2 := by gcongr
      _ = 2048*(K:ℝ)^4*(Y:ℝ)^6/N := by dsimp [w]; ring
      _ ≤ 1 := (div_le_one hN).2 hbudget'
  have hdiv : ∀ r : ℝ, 0 ≤ r → r*(Y:ℝ)^2/|(y₁:ℝ)| ≤ r*K := by
    intro r hr
    apply (div_le_iff₀ hp).2
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgap hr
  have he : (Int.gcd y₁ y₂:ℝ)*(512*(K:ℝ)^5*((|(y₁:ℝ)|+|(y₂:ℝ)|)*w)/(Y:ℝ)^2)/|(y₁:ℝ)| ≤ C := calc
    _ ≤ (K:ℝ)*(512*(K:ℝ)^5*(2*(Y:ℝ)^2*w)/(Y:ℝ)^2)/|(y₁:ℝ)| := by gcongr
    _ = ((1024*(K:ℝ)^7/N)*(Y:ℝ)^2)/|(y₁:ℝ)| := by dsimp [w]; field_simp; ring
    _ ≤ _ := (hdiv _ (by positivity)).trans_eq (by dsimp [C]; ring)
  have hE : (64*(K:ℝ)^3)*(Int.gcd y₁ y₂:ℝ)*w+(Y:ℝ)^2*C ≤ E := calc
    _ ≤ (64*(K:ℝ)^3)*(K:ℝ)*w+(Y:ℝ)^2*C := by gcongr
    _ = (64*(K:ℝ)^5+1024*(K:ℝ)^8)*(Y:ℝ)^2/N := by dsimp [w,C]; ring
    _ ≤ _ := by dsimp [E]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg K (α:=ℝ)) 8]
  have hlast : (|(y₂:ℝ)|+|(y₁:ℝ)|)*E < 1 := calc
    _ ≤ (2*(Y:ℝ)^2)*E := by rw [add_comm]; gcongr
    _ = 4096*(K:ℝ)^8*(Y:ℝ)^4/N := by dsimp [E]; ring
    _ < 1 := (div_lt_one hN).2 hbudget''
  obtain ⟨Q,γ,hQ,hQ',h⟩ := lock_columns hK hWY hden (fun _ hm => mem_Icc.mp (hM hm)) hw
    (by intro hz; simp [hz] at hp) hsmall hh he (fun _ hm => abs_sq_sub_sq_le (hM hm) hm₀) hE hlast
  refine ⟨Q,γ,hQ,hQ'.trans ?_,fun m hm => (h m hm).mono ?_⟩
  · calc
      _ ≤ (64*K^3)*K^2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (K:ℝ)*E/|(y₁:ℝ)| := by gcongr
      _ = ((2048*(K:ℝ)^9/N)*(Y:ℝ)^2)/|(y₁:ℝ)| := by dsimp [E]; ring
      _ ≤ _ := (hdiv _ (by positivity)).trans_eq (by dsimp [N]; ring)

end E773.Reciprocal
