import Submission.Samples

/-!
# Small transfer coefficients from the two second-moment estimates

The fourth moment uses nonnegative differences rather than sums, so that
we can apply `energy_bound` directly.
-/
namespace Erdos431
open Real Finset
open scoped ComplexConjugate
noncomputable section
variable {V : Finset ℕ} {A : Set ℕ} {p a X P r : ℕ}

def expSum (V : Finset ℕ) (m a : ℕ) := trig V (fun _ ↦ 1) m a

theorem norm_root (p : ℕ) : ‖root p‖ = 1 := by
  unfold root; rw [Complex.norm_exp]; simp [Complex.div_re]

private theorem root_cancel (p a x y : ℕ) (h : x ≤ y) :
    (root p ^ y) ^ a * conj ((root p ^ x) ^ a) = (root p ^ (y-x)) ^ a := by
  have h1 : ‖(root p ^ x)^a‖ = 1 := by simp [norm_pow,norm_root]
  have h2 := Complex.mul_conj ((root p ^ x)^a)
  rw [Complex.normSq_eq_norm_sq,h1,one_pow,Complex.ofReal_one] at h2
  conv_lhs => lhs; rw [← Nat.sub_add_cancel h,pow_add,mul_pow]
  rw [mul_assoc,h2,mul_one]

private theorem sum_overlap (hV : ∀ v ∈ V, v ≤ X) (f : ℕ → ℂ) :
    (∑ x ∈ V, ∑ y ∈ V, if x ≤ y then f (y-x) else 0) =
      ∑ d ∈ range (X+1), (#(overlap V d):ℂ) * f d := by
  have hd (d : ℕ) : (#(overlap V d):ℂ) * f d =
      ∑ x ∈ V, if x+d ∈ V then f d else 0 := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [hd]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← sum_filter,← sum_filter]
  refine sum_nbij (fun y ↦ y-x) (fun y hy ↦ ?_) ?_ ?_ (by intros; rfl)
  · obtain ⟨hy,hle⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_range.mpr (by have := hV y hy; omega),by rwa [Nat.add_sub_of_le hle]⟩
  · intro y hy z hz he
    have := (mem_filter.mp hy).2; have := (mem_filter.mp hz).2
    dsimp at he; omega
  · intro d hd
    exact ⟨x+d,mem_filter.mpr ⟨(mem_filter.mp hd).2,by omega⟩,Nat.add_sub_cancel_left ..⟩

private theorem overlap_fourier (hV : ∀ v ∈ V, v ≤ X) (p a : ℕ) :
    ‖expSum V p a‖^4 ≤ 4 * ‖trig (range (X+1)) (fun d ↦ #(overlap V d)) p a‖^2 := by
  let F d := (root p ^ d) ^ a
  let g x y := if x ≤ y then F (y-x) else 0
  have he (x y : ℕ) : F y * conj (F x) + (if x = y then 1 else 0) = g x y + conj (g y x) := by
    unfold g F
    rcases lt_trichotomy x y with h|h|h
    · rw [if_neg h.ne,if_pos h.le,if_neg h.not_ge,root_cancel _ _ _ _ h.le]; simp
    · rw [h,root_cancel _ _ _ _ le_rfl]; simp
    · rw [if_neg h.ne',if_neg h.not_ge,if_pos h.le,← root_cancel _ _ _ _ h.le]; simp [mul_comm]
  let D := trig (range (X+1)) (fun d ↦ #(overlap V d)) p a
  have hh : ∑ x ∈ V, ∑ y ∈ V, g x y = D := sum_overlap hV F
  have heq : expSum V p a * conj (expSum V p a) + #V = D + conj D := by
    have h₀ : (#V : ℂ) = ∑ x ∈ V, ∑ y ∈ V, if x = y then 1 else 0 := by
      simp
    have h₁ : expSum V p a = ∑ x ∈ V, F x := by simp [expSum,trig,F]
    rw [h₀,h₁, map_sum,mul_sum]
    simp only [sum_mul,← sum_add_distrib,he]
    simp only [sum_add_distrib,hh]
    rw [sum_comm]; simp [← map_sum,hh]
  have hh' : ‖expSum V p a‖^2 ≤ 2*‖D‖ := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at heq
    have h := congrArg Complex.re heq
    simp only [Complex.add_re,Complex.ofReal_re,Complex.natCast_re,Complex.conj_re] at h
    linarith [Complex.re_le_norm D, Nat.cast_nonneg (α := ℝ) #V]
  change _ ≤ 4*‖D‖^2
  nlinarith only [sq_le_sq₀ (sq_nonneg _) (by positivity) |>.mpr hh']

private theorem prime_shell (hp : p.Prime) (U : Finset ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ (range p).erase 0, ‖trig U (fun u ↦ f u) p j‖^2) = ramForm U f {p} := by
  rw [sum_erase_eq_sub (mem_range.mpr hp.pos)]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,trig_sum hp.pos, Complex.sq_norm,← Complex.mul_conj]
  have he : trig U (fun u ↦ f u) p 0 = ∑ u ∈ U, (f u : ℂ) := by simp [trig]
  rw [he,map_sum]
  simp only [ramForm,prod_singleton,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_natCast,Complex.ofReal_one,Complex.conj_ofReal,mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ by ring

def lsConstant := 3 * (2 + 8 * π^2)

theorem prime_sieve (hP : 0 < P) (U : Finset ℕ) (f : ℕ → ℝ) (hU : ∀ u ∈ U, u ≤ P^2) :
    (∑ p ∈ P.primesLE, ∑ a ∈ (range p).erase 0, ‖trig U (fun u ↦ f u) p a‖^2) ≤
    lsConstant * (P:ℝ)^2 * ∑ u ∈ U, f u ^ 2 := by
  let F := P.primesLE.image fun p ↦ ({p} : Finset ℕ)
  have hp (D : Finset ℕ) (hD : D ∈ F) (p : ℕ) (hp : p ∈ D) : p.Prime := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
    simpa [mem_singleton.mp hp] using Nat.prime_of_mem_primesLE hq
  have hq (D : Finset ℕ) (hD : D ∈ F) : ∏ p ∈ D, p ≤ P := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hD
    rw [prod_singleton]; exact (Nat.mem_primesLE.mp hq).1
  have he : ∑ D ∈ F, ramForm U f D =
      ∑ p ∈ P.primesLE, ∑ a ∈ (range p).erase 0, ‖trig U (fun u ↦ f u) p a‖^2 := by
    unfold F
    rw [sum_image (by intro i _ j _ he; simpa using he)]
    exact sum_congr rfl fun p hp ↦ (prime_shell (Nat.prime_of_mem_primesLE hp) _ _).symm
  rw [← he]
  apply (large_sieve U f hU F hp hq).trans
  rw [Nat.cast_pow]
  have hh : 1 ≤ (P:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hP)
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold lsConstant
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2+8*π^2)]

/-- Index all nonzero shifts by reduced fractions with prime denominator. -/
def moves (P : ℕ) : Finset (ℕ × ℕ) :=
  (P.primesLE ×ˢ range P).filter fun x ↦ x.2 ∈ (range x.1).erase 0

theorem sum_moves {T : Type} [AddCommMonoid T] (P : ℕ) (F : ℕ × ℕ → T) :
    ∑ x ∈ moves P, F x = ∑ p ∈ P.primesLE, ∑ a ∈ (range p).erase 0, F (p,a) := by
  rw [moves,sum_filter,sum_product]
  refine sum_congr rfl fun p hp ↦ ?_
  have hh : (range p).erase 0 ⊆ range P := (erase_subset ..).trans
    (range_mono (Nat.mem_primesLE.mp hp).1)
  change ∑ a ∈ range P, (if a ∈ (range p).erase 0 then F (p,a) else 0) = _
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hh]

def kernel (V : Finset ℕ) (x : ℕ × ℕ) : ℝ := ‖expSum V x.1 x.2‖

theorem Sample.ls (h : Sample A P r V) (hp : 0 < P) :
    (∑ x ∈ moves P, kernel V x ^ 3)^2 * (r:ℝ)^8 ≤
      8*lsConstant^2 * (P:ℝ)^5 * (#V:ℝ)^3 := by
  have h2 : (∑ x ∈ moves P, kernel V x ^ 2) ≤ lsConstant * (P:ℝ)^2 * #V := by
    rw [sum_moves]; simpa [kernel,expSum] using prime_sieve hp V (fun _ ↦ 1) h.bound
  have h4 : (∑ x ∈ moves P, kernel V x ^ 4) ≤ 4*(lsConstant * (P:ℝ)^2 * halfEnergy V (P^2)) := by
    have hu := prime_sieve hp (range (P^2+1)) (fun d ↦ #(overlap V d))
      (fun d hd ↦ Nat.le_of_lt_succ (mem_range.mp hd))
    unfold halfEnergy
    push_cast
    rw [sum_moves]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4))
    simp only [mul_sum]
    exact sum_le_sum fun _ _ ↦ sum_le_sum fun a _ ↦ overlap_fourier h.bound _ a
  have hh : (∑ x ∈ moves P, kernel V x ^ 3)^2 ≤
      (lsConstant * (P:ℝ)^2 * #V) * (4*(lsConstant * (P:ℝ)^2 * halfEnergy V (P^2))) := by
    have hc := sum_mul_sq_le_sq_mul_sq (moves P) (kernel V) (fun x ↦ (kernel V x)^2)
    simp only [← pow_mul,show (2:ℕ)*2 = 4 by decide, ← pow_succ'] at hc
    exact hc.trans (mul_le_mul h2 h4 (sum_nonneg fun x _ ↦ by positivity)
      (by unfold lsConstant; positivity))
  have ht : (halfEnergy V (P^2):ℝ)*(r:ℝ)^8 ≤ 2*P*(#V:ℝ)^2 := by exact_mod_cast h.energy
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (r:ℝ)^8)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*lsConstant^2 * (P:ℝ)^4 * #V)]
end
end Erdos431
