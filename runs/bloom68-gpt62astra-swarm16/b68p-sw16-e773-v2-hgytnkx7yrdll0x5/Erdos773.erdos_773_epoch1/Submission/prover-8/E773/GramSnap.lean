import FormalConjecturesUtil

/-! Exact arithmetic and finite BV estimates used to compare the two grids of the matched
ordered-pair Gram. Standalone scratch module; no reliance on an unfinished theorem. -/
noncomputable section
namespace E773.MixedGram
open Finset

/-- The CRT makes the centred sparse selector orthogonal to every `q`-periodic weight. -/
theorem crt_period_cancel (q t : ℕ) [NeZero q] [NeZero t] (hc : q.Coprime t)
    (s : ZMod q → ℂ) (r : ZMod t) :
    ∑ x : ZMod (q*t),
      (((if ((ZMod.chineseRemainder hc x).2 = r) then (t:ℂ) else 0) - 1) *
        s ((ZMod.chineseRemainder hc x).1)) = 0 := by
  classical
  let F : ZMod q × ZMod t → ℂ := fun z => ((if z.2 = r then (t:ℂ) else 0)-1) * s z.1
  change ∑ x, F ((ZMod.chineseRemainder hc).toEquiv x) = 0
  rw [Equiv.sum_comp, Fintype.sum_prod_type]; apply Finset.sum_eq_zero
  intro a _; dsimp [F]; rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  simp

/-- A bounded periodic array with zero complete sum has bounded sums on arbitrary prefixes. -/
theorem periodic_prefix {q : ℕ} (hq : 0 < q) (b : ℕ → ℂ)
    (bp : Function.Periodic b q) (bz : ∑ i ∈ range q, b i = 0)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (n : ℕ) :
    ‖∑ i ∈ range n, b i‖ ≤ q*B := by
  have ind : ∀ k r : ℕ, ∑ i ∈ range (q*k+r), b i = ∑ i ∈ range r, b i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro r
      rw [show q * (k+1) + r = q + (q*k+r) by ring, sum_range_add, bz, zero_add]
      have hp (i : ℕ) : b (q+i) = b i := by rw [add_comm]; exact bp i
      simpa only [hp] using ih r
  have h : ∑ i ∈ range n, b i = ∑ i ∈ range (n % q), b i := by
    simpa only [Nat.div_add_mod] using ind (n/q) (n%q)
  rw [h]; calc
    _ ≤ ∑ i ∈ range (n%q), ‖b i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (n%q), B := sum_le_sum (fun i _ => hb i)
    _ = (n%q:ℕ)*B := by simp [nsmul_eq_mul]
    _ ≤ q*B := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hq).le) hB

/-- Summation by parts: only *one* variation in the long coordinate is paid. -/
theorem bv_sum {n : ℕ} (w b : ℕ → ℂ) (G : ℝ) (hg : ∀ k, ‖∑ i ∈ range k, b i‖ ≤ G) :
    ‖∑ i ∈ range n, w i * b i‖ ≤ G * (‖w (n-1)‖ + ∑ i ∈ range (n-1), ‖w (i+1)-w i‖) := by
  have hh := Finset.sum_range_by_parts w b n
  simp only [smul_eq_mul] at hh
  rw [hh, mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul, mul_comm G]; exact mul_le_mul_of_nonneg_left (hg n) (norm_nonneg _)
  · rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _; rw [norm_mul, mul_comm G];
    exact mul_le_mul_of_nonneg_left (hg (i+1)) (norm_nonneg _)

/-- Unthinning a residue class with an arbitrary bounded `q`-periodic multiplier and
arbitrary arch envelope on the segment. Shifts of the segment are absorbed in `r,s`. -/
theorem grid_unthin (q t : ℕ) [NeZero q] [NeZero t] (hc : q.Coprime t)
    (s : ZMod q → ℂ) (hs : ∀ x, ‖s x‖ ≤ 1) (r : ZMod t) (w : ℕ → ℂ) (n : ℕ) :
 ‖∑ i ∈ range n, w i * (((if ((i:ZMod t) = r) then (t:ℂ) else 0)-1) * s i)‖ ≤
 ((q*t:ℕ):ℝ) * ((t:ℝ)+1) * (‖w (n-1)‖ + ∑ i ∈ range (n-1), ‖w (i+1)-w i‖) := by
  classical
  let F : ZMod (q*t) → ℂ := fun x => ((if ((ZMod.chineseRemainder hc x).2 = r) then (t:ℂ) else 0)-1) * s ((ZMod.chineseRemainder hc x).1)
  let b : ℕ → ℂ := fun i => F i
  have bf (i : ℕ) : b i = ((if ((i:ZMod t) = r) then (t:ℂ) else 0)-1) * s i := by
    simp only [b,F,map_natCast,Prod.fst_natCast,Prod.snd_natCast]
  have bz : ∑ i ∈ range (q*t), b i = 0 := by
    rw [← Fin.sum_univ_eq_sum_range];
    have cc : (∑ i : Fin (q*t), F ((ZMod.finEquiv (q*t)) i)) = ∑ x : ZMod (q*t), F x :=
      (ZMod.finEquiv (q*t)).toEquiv.sum_comp F
    have idZ (M : ℕ) [NeZero M] (i : Fin M) : (ZMod.finEquiv M i) = (i.val : ZMod M) := by
      cases M with
      | zero => exact Fin.elim0 i
      | succ k => exact (ZMod.natCast_zmod_val (n:=k+1) i).symm
    have eqf (i : Fin (q*t)) : ((ZMod.finEquiv (q*t)) i) = (i.val : ZMod (q*t)) := by
      exact idZ _ _
    simp only [b, ← eqf] ; exact cc.trans (crt_period_cancel q t hc s r)
  have bp : Function.Periodic b (q*t) := by
    intro x; simp [b,Nat.cast_add]
  have bb (i : ℕ) : ‖b i‖ ≤ (t:ℝ) + 1 := by
    rw [bf,norm_mul]; apply (mul_le_mul_of_nonneg_left (hs _) (norm_nonneg _)).trans
    rw [mul_one]; split_ifs <;> apply (norm_sub_le _ _).trans <;> simp
  have z := bv_sum w b (((q*t:ℕ):ℝ)*((t:ℝ)+1)) (periodic_prefix (Nat.pos_of_ne_zero (NeZero.ne _)) b bp bz ((t:ℝ)+1) (by positivity) bb) (n:=n)
  simpa only [bf] using z

/-- The exact substitution needed for the parity mean once the dense y-grid has been
sampled on mZ: (u,v) ↔ (a,b)=(m u+v,m u-v). No division by 2 in a residue ring. -/
theorem hadamard_image (m : ℤ) (a b : ℤ) :
    (∃ u v : ℤ, a = m*u+v ∧ b=m*u-v) ↔ 2*m ∣ a+b ∧ 2 ∣ a-b := by
  constructor
  · rintro ⟨u,v,rfl,rfl⟩; exact ⟨⟨u,by ring⟩,⟨v,by ring⟩⟩
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩; exact ⟨u,v,by linarith,by linarith⟩

theorem hadamard_inj (m : ℤ) (hm : m≠0) {u v u' v' : ℤ}
    (h₁ : m*u+v=m*u'+v') (h₂ : m*u-v=m*u'-v') : u=u' ∧ v=v' := by
  have h : m*u=m*u' := by linarith
  exact ⟨mul_left_cancel₀ hm h,by linarith⟩
/-- The same ordered pair on both sides of the matched lift gives a Gram, even when
that pair is made from different real unary inputs. The right-hand side is real and nonnegative. -/
theorem matched_gram {ι κ : Type*} (S : Finset ι) (R : Finset κ)
    (A : ι → κ → ℂ) :
  (∑ m ∈ S, ∑ n ∈ S, ∑ x ∈ R, A m x * star (A n x)) =
    ∑ x ∈ R, ((‖∑ m ∈ S, A m x‖ ^ 2 : ℝ) : ℂ) := by
  have prod (x : κ) : (∑ m ∈ S, ∑ n ∈ S, A m x * star (A n x)) =
      ((‖∑ m ∈ S, A m x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← mul_sum]; rw [← sum_mul, ← star_sum];
    change ((∑ m ∈ S, A m x) * starRingEnd ℂ (∑ m ∈ S, A m x)) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc _ = ∑ m ∈ S, ∑ x ∈ R, ∑ n ∈ S, A m x * star (A n x) := by
             apply sum_congr rfl; intro i _; exact sum_comm
       _ = _ := by rw [sum_comm]; exact sum_congr rfl (fun x _ => prod x)

/-- The rectangular Gram has a positive constant mode, by finite Cauchy. -/
theorem gram_density {κ : Type*} (R : Finset κ) (k : κ → ℂ) :
    ‖∑ x ∈ R, k x‖^2 ≤ (R.card : ℝ)*∑ x ∈ R, ‖k x‖^2 := by
  calc ‖∑ x ∈ R, k x‖^2 ≤ (∑ x ∈ R, ‖k x‖)^2 :=
         pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
       _ ≤ _ := by simpa using R.sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ)) (fun x => ‖k x‖)

/-- Absolute coarse/fine parity mean errors of size ≤δ/10 leave a positive parity dot
for any nonnegative reference parity vector of mass 2δ. -/
theorem two_parity_dot {a b a₁ b₁ a₂ b₂ δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : a+b=2*δ) (u₁ : |a₁-a| ≤ δ/10) (v₁ : |b₁-b| ≤ δ/10)
    (u₂ : |a₂-a| ≤ δ/10) (v₂ : |b₂-b| ≤ δ/10) :
    δ^2 ≤ a₁*a₂ + b₁*b₂ := by
  have hδ : 0 ≤ δ := by linarith
  have e (t x y : ℝ) (ht : 0 ≤ t) (hx : |x-t| ≤ δ/10) (hy : |y-t| ≤ δ/10) :
      t^2 - 2*t*(δ/10) - (δ/10)^2 ≤ x*y := by
    have hu := (abs_le.mp hx).1
    have hv := (abs_le.mp hy).1
    have prod : |(x-t)*(y-t)| ≤ (δ/10)*(δ/10) := by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
    have h' := (abs_le.mp prod).1
    nlinarith [mul_nonneg ht (show 0 ≤ x-t + (y-t) + 2*(δ/10) by linarith)]
  have e₁ := e _ _ _ ha u₁ u₂; have e₂ := e _ _ _ hb v₁ v₂
  nlinarith [sq_nonneg (a-b), congrArg (fun x : ℝ => x^2) hm,
    congrArg (fun x : ℝ => x*δ) hm, sq_nonneg δ]

end E773.MixedGram
#print axioms E773.MixedGram.grid_unthin
#print axioms E773.MixedGram.matched_gram
#print axioms E773.MixedGram.two_parity_dot
