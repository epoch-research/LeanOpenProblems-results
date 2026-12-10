import Submission.E773.PrimeTrim19
import Submission.E773.ReflectAnchor19
import Submission.E773.TrimCount

/-! # From a large absolute physical form to a signed nonzero-lag mass

The average retains the *original* denominator. Both the angular trim and the zero
lag are removed while the inputs at the free positions are merely `L²`-normalized.
The error bounds in the statement include the norm-to-time and index costs. -/

namespace E773
namespace Trim19
noncomputable section
open Finset

/-- Large minors, with cutoff imposed against the common height `M²`. -/
abbrev good (M J : ℕ) (a : Ang) : Prop :=
  (M:ℤ)^2 ≤ (J:ℤ)*U a ∧ (M:ℤ)^2 ≤ (J:ℤ)*V a

/-- The original (not conditionally normalized) average of nonzero signed lags
or any upper bound on them, after removing the exceptional angles. -/
def mass (A : Finset Ang) (M N J : ℕ) (B : Ang → ℤ → ℝ) : ℝ :=
  avg A fun a => if good M J a then
    (D a:ℝ)/N * ∑ k ∈ (Reflect19.lags N a).erase 0, B a k else 0

theorem mass_mono {A : Finset Ang} {M N J : ℕ} {B C : Ang → ℤ → ℝ}
    (h : ∀ a ∈ A, good M J a → ∀ k ∈ (Reflect19.lags N a).erase 0, B a k ≤ C a k) :
    mass A M N J B ≤ mass A M N J C := by
  unfold mass avg
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum; intro a ha
  split_ifs with hg
  · apply mul_le_mul_of_nonneg_left (sum_le_sum (h _ ha hg))
    simp only [D, Int.cast_add, Int.cast_pow]; positivity
  · rfl

private lemma avg_affine {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (c d : ℝ) (f : ι → ℝ) :
    avg A (fun i => c*f i + d) = c*avg A f + d := by
  have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hA
  simp only [avg, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  field_simp

/-- Signed angular trim lemma on a general family of primitive angles.
No bound on either free supremum, and no lower bound on an unbounded slot's
fixed-time Wigner fiber. -/
theorem signed_mass {A : Finset Ang} {M N K H J : ℕ} {s : Bool}
    (hN : 0 < N) (hK : 0 < K) (hJ : 0 < J) (hden : M^2 ≤ H*A.card)
    (hcut : 192*K^2*H ≤ J) (hscale : 8*K^2*M^2 ≤ N)
    (hgeo : ∀ a ∈ A, 0<a.2 ∧ a.2<a.1 ∧ a.1≤(M:ℤ) ∧
      (M:ℤ)^2≤16*D a ∧ D a≤(M:ℤ)^2 ∧ IsCoprime (U a) (V a))
    {f₁ f₂ f₃ f₄ : RF} (hf₁ : supp (pos N) f₁) (hf₂ : supp (pos N) f₂)
    (hf₃ : supp (Reflect19.win N s) f₃) (hf₄ : supp (Reflect19.win N s) f₄)
    (l₁ : l2sq N f₁ ≤ 1) (l₂ : l2sq N f₂ ≤ 1)
    (b₃ : ∀ n, |f₃ n|≤1) (b₄ : ∀ n, |f₄ n|≤1)
    (hbig : 1/(K:ℝ) < avg A fun a => |form N a f₁ f₂ f₃ f₄|) :
    1/(2*(K:ℝ)^2) < mass A M N J (fun a k => signedLag6 N a k f₃ f₄ f₁) := by
  have kpos : 0<(K:ℝ) := by exact_mod_cast hK
  have jpos : 0<(J:ℝ) := by exact_mod_cast hJ
  have npos : 0<(N:ℝ) := by exact_mod_cast hN
  have hsR : 8*(K:ℝ)^2*(M:ℝ)^2 ≤ N := by exact_mod_cast hscale
  have hJR : 192*(K:ℝ)^2*H ≤ J := by exact_mod_cast hcut
  have k1 : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have mn : (M:ℝ)^2 ≤ N := by
    refine (le_mul_of_one_le_left (sq_nonneg _) (show (1:ℝ) ≤ 8*(K:ℝ)^2 by nlinarith only [k1,sq_nonneg ((K:ℝ)-1)])).trans hsR
  have Apos : A.Nonempty := by
    by_contra! hn
    simp [hn, avg] at hbig
    linarith [one_div_pos.mpr kpos]
  let F (a : Ang) := form N a f₁ f₂ f₃ f₄
  let G (a : Ang) := (D a:ℝ)/N * ∑ k ∈ (Reflect19.lags N a).erase 0, signedLag6 N a k f₃ f₄ f₁
  let gate (F' : Ang → ℝ) (a : Ang) := if good M J a then F' a else 0
  have lpos (f : RF) : 0≤l2sq N f := by dsimp [l2sq,mean]; positivity
  have dpos (a : Ang) : 0≤(D a:ℝ)/N := by simp only [D,Int.cast_add,Int.cast_pow]; positivity
  have dsmall (a : Ang) (ha : a∈A) : (D a:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast (hgeo _ ha).2.2.2.2.1
  have dle (a : Ang) (ha : a∈A) : (D a:ℝ)/N ≤ 1 := (div_le_one npos).mpr ((dsmall _ ha).trans mn)
  have hbound (a : Ang) (ha : a∈ A) : |F a ^ 2| ≤ 6 := by
    obtain ⟨he,hed,_,_,_,hc⟩ := hgeo _ ha
    rw [abs_of_nonneg (sq_nonneg _)]
    calc
      F a ^2 ≤ _ := Reflect19.formSqUniform hN a ⟨he,hed⟩ hc _ _ _ _ hf₁ hf₂ hf₃ hf₄ b₃ b₄
      _ ≤ 1*((2+1)*((1+1)*1)) := by
        have := dpos a; have := lpos f₁
        gcongr <;> exact dle a ha
      _ = (6:ℝ) := by norm_num
  have htrim := trimCount_avg_sub_le_of_density A M J
    (fun a ha => ⟨(hgeo a ha).1,(hgeo a ha).2.1,(hgeo a ha).2.2.1⟩)
    (fun a ha => (hgeo a ha).2.2.2.1) hJ (fun a => F a ^2) (by norm_num) hbound H hden
  change |avg A (fun a => F a ^2) - avg A (gate fun a => F a ^2)| ≤ _ at htrim
  have hjens : (avg A (fun a => |F a|))^2 ≤ avg A (fun a => F a^2) := by
    simpa only [avg, sq_abs] using (sum_div_card_sq_le_sum_sq_div_card (f := fun a => |F a|) (s := A))
  have hsq : (1/(K:ℝ))^2 < avg A (fun a => F a^2) := by
    refine lt_of_lt_of_le ?_ hjens
    gcongr
  have hterr : 8*(H:ℝ)*6/J ≤ 1/(4*(K:ℝ)^2) := by
    rw [div_le_div_iff₀ jpos (by positivity)]
    linarith only [hJR]
  have hzero (a : Ang) (ha : a∈A) :
      l2sq N f₂ * (((D a:ℝ)/N) * ((1+(D a:ℝ)/N)*l2sq N f₁)) ≤ 1/(4*(K:ℝ)^2) := calc
    _ ≤ 1*(((M:ℝ)^2/N)*((1+1)*1)) := by
      have := dpos a; have := lpos f₁
      gcongr <;> first | exact dle a ha | exact dsmall a ha
    _ ≤ _ := by field_simp; linarith only [hsR]
  have hp (a : Ang) (ha : a∈A) : gate (fun a => F a^2) a ≤
      l2sq N f₂ * gate G a + 1/(4*(K:ℝ)^2) := by
    dsimp [gate]
    split_ifs
    · obtain ⟨he,hed,_,_,_,hc⟩ := hgeo a ha
      have hphysical := Reflect19.anchorNonzero hN a ⟨he,hed⟩ hc _ _ _ _
        (Reflect19.supp_box (s := false) hf₁) (Reflect19.supp_box (s := false) hf₂) hf₃ hf₄ b₃ b₄
      dsimp only [F,G]; linarith only [hphysical,hzero a ha]
    · simp
  have havg : avg A (gate fun a => F a^2) ≤ l2sq N f₂ * avg A (gate G) + 1/(4*(K:ℝ)^2) := by
    rw [← avg_affine A Apos (l2sq N f₂) (1/(4*(K:ℝ)^2)) (gate G)]
    exact div_le_div_of_nonneg_right (sum_le_sum hp) (Nat.cast_nonneg _)
  have hhalf : 1/(2*(K:ℝ)^2) < l2sq N f₂ * avg A (gate G) := by
    have he : 1/(2*(K:ℝ)^2) + 1/(4*(K:ℝ)^2) + 1/(4*(K:ℝ)^2) = (1/(K:ℝ))^2 := by field_simp; ring
    linarith only [he,havg,hsq,hterr,(abs_le.mp htrim).2]
  have hg : 0 < avg A (gate G) := by
    by_contra! hh
    linarith only [mul_nonpos_of_nonneg_of_nonpos (lpos f₂) hh, hhalf, one_div_pos.mpr (show (0:ℝ)<2*(K:ℝ)^2 by positivity)]
  exact hhalf.trans_le (by simpa only [mass, gate,G,one_mul] using mul_le_mul_of_nonneg_right l₂ hg.le)

/-- Specialization to the literal prime ensemble of `HybridLaw` with cutoff `J=K^14`. -/
theorem signed_mass_prime {l K : ℕ} (B : PrimeBand l) (hK : 2 ≤ K) (hB : B.enough K)
    (hl : K^6 ≤ l) {s : Bool} {f₁ f₂ f₃ f₄ : RF}
    (hf₁ : supp (pos (bigN l)) f₁) (hf₂ : supp (pos (bigN l)) f₂)
    (hf₃ : supp (Reflect19.win (bigN l) s) f₃) (hf₄ : supp (Reflect19.win (bigN l) s) f₄)
    (l₁ : l2sq (bigN l) f₁ ≤ 1) (l₂ : l2sq (bigN l) f₂ ≤ 1)
    (b₃ : ∀ n, |f₃ n|≤1) (b₄ : ∀ n, |f₄ n|≤1)
    (hbig : (K:ℝ)⁻¹ < avg B.angles fun a => |form (bigN l) a f₁ f₂ f₃ f₄|) :
    1/(2*(K:ℝ)^2) < mass B.angles (short l) (bigN l) (K^14)
      (fun a k => signedLag6 (bigN l) a k f₃ f₄ f₁) := by
  obtain ⟨hN,hden,hscale,hgeo⟩ := B.trim19_hypotheses hK hB hl
  have hp : 0 < K := by omega
  exact signed_mass hN hp (pow_pos hp _) hden (trim19_le_pow14 hK) hscale hgeo
    hf₁ hf₂ hf₃ hf₄ l₁ l₂ b₃ b₄ (by rwa [one_div])

/-- The unsigned common-grid mass needed for the bounded-slot sieve.
Only the plane orthogonality identity is supplied to this theorem. The two
bounded output spectra are on the positive interval, including in the second
target slot branch; the denominator remains `#B.angles`. -/
theorem grid_mass_prime {ι : Type*} {l K : ℕ} (B : PrimeBand l) (hK : 2 ≤ K) (hB : B.enough K)
    (hl : K^6 ≤ l) {s : Bool} {f₁ f₂ f₃ f₄ : RF}
    (hf₁ : supp (pos (bigN l)) f₁) (hf₂ : supp (pos (bigN l)) f₂)
    (hf₃ : supp (Reflect19.win (bigN l) s) f₃) (hf₄ : supp (Reflect19.win (bigN l) s) f₄)
    (l₁ : l2sq (bigN l) f₁ ≤ 1) (l₂ : l2sq (bigN l) f₂ ≤ 1)
    (b₃ : ∀ n, |f₃ n|≤1) (b₄ : ∀ n, |f₄ n|≤1)
    (hbig : (K:ℝ)⁻¹ < avg B.angles fun a => |form (bigN l) a f₁ f₂ f₃ f₄|)
    (I : Ang → Finset ι) (ξD ξU ξV : Ang → ι → T) (C : Ang → ℝ)
    (hC : ∀ a ∈ B.angles, good (short l) (K^14) a → 0 ≤ C a ∧ C a ≤ 1)
    (heq : ∀ a ∈ B.angles, good (short l) (K^14) a → ∀ k ∈ (Reflect19.lags (bigN l) a).erase 0,
      (signedLag6 (bigN l) a k f₃ f₄ f₁ : ℂ) = (C a : ℂ) *
        Reflect19.gridProduct (bigN l) a k (I a) (ξD a) (ξU a) (ξV a) f₃ f₄ f₁) :
    1/(2*(K:ℝ)^2) < mass B.angles (short l) (bigN l) (K^14) (fun a k =>
      Reflect19.gridMass (bigN l) a k (I a) (ξD a) (ξU a) (ξV a)
        (Reflect19.onPos s f₃) (Reflect19.onPos s f₄) f₁) := by
  refine (signed_mass_prime B hK hB hl hf₁ hf₂ hf₃ hf₄ l₁ l₂ b₃ b₄ hbig).trans_le (mass_mono ?_)
  intro a ha hg k hk
  have h := Reflect19.signedLag_le_gridMass_of_eq (hC a ha hg).1 (heq a ha hg k hk)
  have hnonneg : 0 ≤ Reflect19.gridMass (bigN l) a k (I a) (ξD a) (ξU a) (ξV a) f₃ f₄ f₁ := by
    unfold Reflect19.gridMass; positivity
  have hu := h.trans (mul_le_of_le_one_left hnonneg (hC a ha hg).2)
  simpa only [Reflect19.gridMass, Reflect19.norm_W_onPos hf₃, Reflect19.norm_W_onPos hf₄] using hu

end
end Trim19
end E773
