import Submission.Periodic
import Submission.Boxes

/-!
# The diffuse part of a hypothetical obstruction

The positive-frequency representation of a bad slope has a lower bound
*after deleting any prescribed sparse set of ordinates*. The key feature
is that the required trigonometric deficit cannot be accounted for even
by a power of the band scale many frequencies. The coefficients in this
formulation are explicit, and the frequency cutoff grows linearly in the
prime scale.
-/
noncomputable section
namespace Erdos972.Spectral.Circle
open Erdos972.Analytic Finset Real Sparse Filter
open scoped ComplexConjugate

variable {a b B X Y M N : ℕ} {ω γ C x L : ℝ} {E : Finset ℕ}

/-- A uniform upper bound on sparse collections of Mellin energies. -/
def Gap (a b B X Y : ℕ) := ∀ S : Finset ℝ, SparseSet a b Y S →
  score B X S ≤ (1-1/1000000)*(log b)^2

private lemma symmetry (B X : ℕ) (t : ℝ) : energy B X (-t) = energy B X t := by
  have he : poly B X (-t) = conj (poly B X t) := by
    simp only [poly,map_sum,map_mul,Complex.conj_ofReal,VDC.osc_conj,neg_mul]
  rw [energy,energy,he,Complex.norm_conj]

private lemma harmonics (hw : 0 < ω) (he : ω * log b = 2*π)
    (hh : 2 * N * ω ≤ hi a Y) (hGap : Gap a b B X Y)
    (hE : E ⊆ Icc 1 N) (hcard : 2 * #E < Y) (hl : ∀ k ∈ E, 1010000 ≤ log b * (k*ω)) :
    2 * ∑ k ∈ E, energy B X (k*ω) ≤ (1-1/1000000)*(log b)^2 := by
  let U := E.image fun k : ℕ => (k:ℝ)*ω
  let V := U.image Neg.neg
  have hu (t) (ht : t ∈ U) : 0 < t ∧ t ≤ N*ω ∧ 1010000 ≤ log b * t ∧ osc (t*log b) = 1 := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ht
    obtain ⟨hk₀,hk₁⟩ := mem_Icc.mp (hE hk)
    refine ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast hk₁) hw.le,hl k hk,?_⟩
    rw [mul_assoc,he,osc,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_mul,
      Complex.ofReal_ofNat,mul_assoc]
    simpa only [Complex.ofReal_natCast,Complex.ofReal_intCast,Int.cast_natCast] using Complex.exp_int_mul_two_pi_mul_I (k:ℤ)
  have hh₁ : ∀ t ∈ U ∪ V, 0 < |t| ∧ |t| ≤ N*ω ∧ 1010000 ≤ log b*|t| ∧ osc (t*log b) = 1 := by
    intro t ht
    rcases mem_union.mp ht with ht|ht
    · rw [abs_of_pos (hu t ht).1]; exact hu t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hu s hs
    rw [abs_neg,abs_of_pos h₁,neg_mul,← VDC.osc_conj,h₄,map_one]
    exact ⟨h₁,h₂,h₃,rfl⟩
  have h₁ (t) (ht : t ∈ insert 0 (U ∪ V)) : |t| ≤ N*ω ∧ osc (t*log b) = 1 := by
    obtain ht|ht := mem_insert.mp ht
    · rw [ht,abs_zero]; exact ⟨by positivity,by simp [osc]⟩
    exact ⟨(hh₁ t ht).2.1,(hh₁ t ht).2.2.2⟩
  have h₂ : SparseSet a b Y (U ∪ V) := by
    refine ⟨?_,?_,?_,?_⟩
    · have h₁ : #U ≤ #E := card_image_le
      have h₂ : #V ≤ #U := card_image_le
      have h₃ := card_union_le U V
      omega
    · intro h
      simpa using (hh₁ 0 h).1
    · intro s hs t ht
      refine ⟨Or.inl ?_,(abs_sub ..).trans ?_⟩
      · rw [sub_mul,VDC.osc_sub,(h₁ s hs).2,(h₁ t ht).2,map_one,mul_one]
      linarith only [hh,(h₁ s hs).1,(h₁ t ht).1]
    · exact fun t ht => ⟨(hh₁ t ht).2.2.1,by linarith only [hh,(hh₁ t ht).2.1]⟩
  have hdis : Disjoint U V := by
    rw [disjoint_left]
    intro t ht ht'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht'
    exact (hu _ ht).1.not_ge (neg_nonpos.mpr (hu s hs).1.le)
  have hin : Set.InjOn (fun k : ℕ => (k:ℝ)*ω) ↑E := by
    intro i hi j hj h
    exact_mod_cast (mul_right_cancel₀ hw.ne' h : (i:ℝ) = j)
  have h := hGap _ h₂
  rw [score,sum_union hdis,show V = U.image Neg.neg from rfl,sum_image neg_injective.injOn] at h
  simp_rw [symmetry,show U = E.image (fun k : ℕ => (k:ℝ)*ω) from rfl,sum_image hin] at h
  rwa [two_mul]

def term (B X M N : ℕ) (ω γ x : ℝ) (k : ℕ) := defect M N ω γ x k * energy B X (k*ω)

private lemma remove (hw : 0 < ω) (he : ω * log b = 2*π)
    (hh : 2 * N * ω ≤ hi a Y) (hGap : Gap a b B X Y)
    (hE : E ⊆ Icc 1 N) (hcard : 2 * #E < Y)
    (h₀ : 0 ≤ x) (hx : x ≤ C) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hL : 2020000*(C+1) ≤ log b) (hn : 10*M ≤ N) :
    2 * ∑ k ∈ E, term B X M N ω γ x k ≤
      (N+5*(M:ℝ)) * ((1-1/1000000)*(log b)^2) := by
  let U := E.filter fun k : ℕ => 1010000 ≤ log b * (k*ω)
  have hu : U ⊆ E := filter_subset ..
  have h₁ := harmonics hw he hh hGap (hu.trans hE) (lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (card_le_card hu)) hcard) (fun _ ht => (mem_filter.mp ht).2)
  have h₂ : ∑ k ∈ E, term B X M N ω γ x k ≤ ∑ k ∈ U, term B X M N ω γ x k := by
    rw [← sum_sdiff hu]
    refine add_le_of_nonpos_left (sum_nonpos ?_)
    intro k hkk
    obtain ⟨hk,hk'⟩ := mem_sdiff.mp hkk
    have hm : log b * (k*ω) < 1010000 := lt_of_not_ge (fun h => hk' (mem_filter.mpr ⟨hk,h⟩))
    apply mul_nonpos_of_nonpos_of_nonneg _ (energy_nonneg ..)
    apply low_defect hn
    have hv : |x-γ| ≤ C+1 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)*ω)]
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (k:ℝ)*ω)).trans ?_
    have hc : 0 < C+1 := by linarith
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2020000)
    linarith only [mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ (k:ℝ)*ω),hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (N:ℝ)+5*M by positivity))
  rw [mul_left_comm ((N:ℝ)+5*M),mul_sum U _ ((N:ℝ)+5*M)]
  exact mul_le_mul_of_nonneg_left (h₂.trans (sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_right (defect_le ..) (energy_nonneg ..))) (by norm_num)

/-- A band fits inside a log period `L` leaving a guard interval at each
end. `M` is large enough that the positive part detects a true floor hit. -/
structure Geometry (b B X M : ℕ) (C ω γ : ℝ) : Prop where
  base : 1 ≤ B
  xpos : 0 < X
  large : 2020000*(C+1) ≤ log b
  guard : C+log B+2 ≤ log b
  mass : (1-1/10000000)*log b ≤ weightSum B X
  freq : 0 < ω
  period : ω * log b = 2*π
  shift : 0 < γ
  small : 2*γ*((B:ℝ)*X+1) ≤ 1
  half : M*(ω*γ) = π

lemma diffuse (h : Geometry b B X M C ω γ) (hGap : Gap a b B X Y)
    (hh : 2*N*ω ≤ hi a Y) (hn : 10000000000*M = N)
    (hx : miss B X x) (h₀ : 0 ≤ x) (hc : x ≤ C) (hE : E ⊆ Icc 1 N) (he : 2*#E < Y) :
    N * (log b)^2 / 10000000 ≤ 2 * ∑ k ∈ Icc 1 N \ E, term B X M N ω γ x k := by
  have hg := h.small
  have h₁ := h.shift
  have hg' : γ ≤ 1 := by nlinarith only [hg,h₁,mul_nonneg h₁.le (show 0 ≤ (B:ℝ)*X by positivity)]
  have h₂ : 10*M ≤ N := by omega
  have ht := remove h.freq h.period hh hGap hE he h₀ hc h₁ hg' h.large h₂
  have ha := bad_sum hx h.base h.xpos h₀ (by linarith only [hc,h.guard]) h.freq h.period
    h₁ hg h.half (show M ≤ N by omega)
  have hl : 0 < log b := by linarith [h.large]
  have hr : 5*(M:ℝ) ≤ N := by exact_mod_cast (by omega : 5*M ≤ N)
  have hu := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.mass 2)
    (sub_nonneg.mpr hr)).trans ha
  change _ ≤ 2 * ∑ k ∈ Icc 1 N, term B X M N ω γ x k at hu
  rw [← sum_sdiff hE] at hu
  have hnr : (N:ℝ) = 10000000000*M := by exact_mod_cast hn.symm
  rw [hnr] at hu ht ⊢
  linarith only [hu,ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg (log b))]

/-- The number of terms is a constant times `X`. -/
def mulCount (d : ℕ) : ℕ := 10000000000*d

def spacing (b : ℕ) := 2*π / log b
def width (b M : ℕ) := log b / (2*M)

private lemma pick (hc : 0 ≤ C) :
    ∃ A B d : ℕ, 2 ≤ A ∧ 1 ≤ B ∧ 0 < d ∧ B ≤ A^101 ∧ logLoss ≤ log A/100 ∧
      ∀ X : ℕ, 0 < X → Geometry (A^101) B X (d*X) C (spacing (A^101)) (width (A^101) (d*X)) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (exp (C+2+|logLoss|))
  have hd := lt_trans (exp_pos _) hD
  have hd' : 0 < D := by exact_mod_cast hd
  have hL : C+2+|logLoss| < log D := by simpa using log_lt_log (exp_pos _) hD
  have h₀ : 1 < (D:ℝ) := one_lt_exp_iff.mpr (by positivity : 0 < C+2+|logLoss|) |>.trans hD
  have h₂ : 2 ≤ D := by exact_mod_cast h₀
  obtain ⟨k,hk,_⟩ := Nat.exists_infinite_primes 100000000
  have hk' : (100000000:ℝ) ≤ k := by exact_mod_cast hk
  let A := D^k
  let B := D^(101*k-1)
  let b := A^101
  have ha : 2 ≤ A := h₂.trans (Nat.le_self_pow (by omega : k ≠ 0) D)
  have hb : 1 ≤ B := Nat.one_le_pow _ _ hd'
  have hA : log A = k*log D := by rw [show A=D^k from rfl,Nat.cast_pow,log_pow]
  have hB : log B = (101*k-1:ℝ)*log D := by
    unfold B; rw [Nat.cast_pow,log_pow,Nat.cast_sub (by omega)]; push_cast; rfl
  have he : B ≤ b := by
    unfold b B A; rw [← pow_mul]; exact Nat.pow_le_pow_right hd' (by omega)
  have h₃ : log b = 101*k*log D := by
    unfold b; rw [Nat.cast_pow,log_pow,hA]; push_cast; ring
  have h₄ := Real.log_pos h₀
  have h₅ := mul_le_mul_of_nonneg_right hk' h₄.le
  have h₆ : 0 < log b := by linarith
  obtain ⟨d,hd₁⟩ := exists_nat_gt (log b*(B+1))
  have h₇ : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity) hd₁.le
  have h₈ : 0 < d := by exact_mod_cast h₇
  refine ⟨A,B,d,ha,hb,h₈,he,?_,?_⟩
  · linarith only [h₅,hL,hA,le_abs_self logLoss,hc,abs_nonneg logLoss]
  intro X hx
  change Geometry b B X (d*X) C (spacing b) (width b (d*X))
  refine ⟨hb,hx,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₅,h₃,hL,hc,abs_nonneg logLoss]
  · linarith only [h₃,hB,hL,abs_nonneg logLoss]
  · exact le_trans (by linarith only [h₃,hB,hL,hc,le_abs_self logLoss,h₅,abs_nonneg logLoss])
      (band_lower hb hx)
  · unfold spacing; positivity
  · exact div_mul_cancel₀ _ h₆.ne'
  · unfold width; positivity
  · unfold width
    rw [Nat.cast_mul]
    field_simp
    have h := mul_le_mul_of_nonneg_right hd₁.le (Nat.cast_nonneg X)
    have h' := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ X by exact_mod_cast hx) h₆.le
    linarith only [h,h']
  · unfold spacing width; field_simp

/-- Fix all constants except the prime scale, and discard *any* set of
`< Y/2` positive frequencies. Here `X = Y^(6*a)` and `N = mulCount d * X`. -/
def deficit (b B d X Y : ℕ) (C : ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 C, miss B X x → ∀ E ⊆ Icc 1 (mulCount d * X), 2*#E < Y →
    ↑(mulCount d * X : ℕ) * (log b)^2 / 10000000 ≤
      2 * ∑ k ∈ Icc 1 (mulCount d * X) \ E,
        term B X (d*X) (mulCount d * X) (spacing b) (width b (d*X)) x k

structure Law (a A B d : ℕ) (C : ℝ) : Prop where
  exp : 2 ≤ a
  base : 2 ≤ A
  inputs : 1 ≤ B
  scale : 0 < d
  params : ∀ X : ℕ, 0 < X →
    Geometry (A^101) B X (d*X) C (spacing (A^101)) (width (A^101) (d*X))
  tail : ∀ᶠ m : ℕ in atTop, deficit (A^101) B d (A^(12*(a*m))) (A^(2*m)) C

/-- Uniform diffuse spectral obstruction on any compact interval of log slopes. -/
theorem diffuse_law_uniform : ∃ a : ℕ, 2 ≤ a ∧ ∀ C : ℝ, 0 ≤ C → ∃ A B d, Law a A B d C := by
  obtain ⟨a,ha',hg⟩ := sparse_gap_uniform
  refine ⟨a,ha',?_⟩
  intro C hc
  obtain ⟨A,B,d,ha,hb,hd,hB,hL,h⟩ := pick hc
  have hgap := hg A ha hL
  refine ⟨A,B,d,ha',ha,hb,hd,h,?_⟩
  let b := A^101
  obtain ⟨K,hK⟩ := exists_nat_gt (2*mulCount d * spacing b)
  filter_upwards [hgap,eventually_ge_atTop K] with m hgap hm
  let X := A^(12*(a*m))
  have hx : 0 < X := by unfold X; positivity
  have ht : m ≤ X := by
    have h₀ : m < 2^m := Nat.lt_two_pow_self
    have h₁ := Nat.le_mul_of_pos_left m (by omega : 0 < a)
    exact h₀.le.trans ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hh : 2 * (↑(mulCount d * X:ℕ):ℝ) * spacing b ≤ hi a (A^(2*m)) := by
    have h₁ : hi a (A^(2*m)) = (X:ℝ)^5 := by
      unfold hi X
      rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,show 2*m*(30*a)=12*(a*m)*5 by ring]
    have h₂ := hK.le.trans (show (K:ℝ) ≤ X by exact_mod_cast hm.trans ht)
    rw [h₁,Nat.cast_mul]
    refine le_trans ?_ (pow_le_pow_right₀ (by exact_mod_cast hx : (1:ℝ) ≤ X) (show 2 ≤ 5 by decide))
    linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg X)]
  intro x hx' hbad E he hcard
  exact diffuse (h X hx) (hgap B hB) hh (by rw [mulCount,mul_assoc]) hbad hx'.1 hx'.2 he hcard

theorem diffuse_law (hc : 0 ≤ C) : ∃ a A B d, Law a A B d C := by
  obtain ⟨a,_,h⟩ := diffuse_law_uniform
  exact ⟨a,h C hc⟩

end Erdos972.Spectral.Circle
