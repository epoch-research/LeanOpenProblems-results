import Submission.PrimeColor
import Submission.PairEnergy

/-!
# A prime-power energy inequality

The signed kernel at a residue modulus counts equal pairs positively and
opposite pairs negatively. Its sum over a square (also when the square is
partitioned into color classes) is nonnegative. Coherent colorings of the
successive levels of one prime isolate its contribution to projective height.
-/

namespace Erdos126

private abbrev ind (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

/-- Nonnegativity of the signed kernel for an involution on a finite set. -/
private lemma pos_kernel {ι α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset ι) (f : ι → α) (e : α ≃ α) (he : ∀ a, e (e a) = a) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, (ind (f a = f b) - ind (f a = e (f b))) := by
  let F := fun z => ((A.filter (f · = z)).card : ℝ)
  have hrow (a : ι) : (∑ b ∈ A, (ind (f a = f b) - ind (f a = e (f b)))) =
      F (f a) - F (e (f a)) := by
    have hh (b : ι) : f a = e (f b) ↔ f b = e (f a) :=
      ⟨fun h => by rw [h, he], fun h => by rw [h, he]⟩
    have hswap (b : ι) : f a = f b ↔ f b = f a := eq_comm
    simp only [ind, Finset.sum_sub_distrib, hh, Finset.sum_boole, F]
    congr 3
    ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => hswap x)
  simp_rw [hrow]
  rw [← Finset.sum_fiberwise A f (fun a => F (f a) - F (e (f a)))]
  have gg (i : α) : (∑ a ∈ A with f a = i, (F (f a) - F (e (f a)))) = F i * (F i - F (e i)) := by
    calc _ = ∑ _a ∈ A with f _a = i, (F i - F (e i)) :=
           Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2])
         _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, F]
  simp_rw [gg]
  have he2 := e.sum_comp (fun i => (F i)^2)
  have hsq := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (F i - F (e i)))
  have hs (a : α) : (F a - F (e a))^2 = (F a)^2 - 2*(F a*F (e a)) + (F (e a))^2 := by ring
  simp only [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, he2] at hsq
  simp_rw [mul_sub, ← sq, Finset.sum_sub_distrib]
  linarith

private lemma eq_mod_dist (q a b : ℕ) :
    (a : ZMod q) = b ↔ q ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · rw [ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hab, Nat.dist_eq_sub_of_le hab]
  · rw [eq_comm, ZMod.natCast_eq_natCast_iff, Nat.modEq_iff_dvd' hba, Nat.dist_eq_sub_of_le_right hba]

private lemma opp_mod_sum (q a b : ℕ) :
    (a : ZMod q) = -(b : ZMod q) ↔ q ∣ a+b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]

private abbrev kernel (q a b : ℕ) := ind (q ∣ Nat.dist a b) - ind (q ∣ a+b)

/-- Nonnegativity even when we count only pairs of the same color. -/
private lemma same_kernel_nonneg (A : Finset ℕ) (q : ℕ) [NeZero q] (c : ℕ → Bool) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, (if c a = c b then kernel q a b else 0) := by
  let e := (Equiv.refl Bool).prodCongr (Equiv.neg (ZMod q))
  let f (a : ℕ) := (c a, (a : ZMod q))
  have h := pos_kernel A f e (fun ⟨i,j⟩ => by simp [e])
  have h' (a b : ℕ) : (ind (f a = f b) - ind (f a = e (f b))) =
      if c a = c b then kernel q a b else 0 := by
    by_cases h : c a = c b <;> simp [f,e,ind,kernel,Prod.ext_iff,h,eq_mod_dist,opp_mod_sum]
  simpa only [h'] using h

private abbrev active (p k a b : ℕ) := ind (p^k ∣ a+b ∧ ¬ p^k ∣ 2*a)

/-- At an active level, opposite residues have different colors while equal
residues have the same color. Self-opposite classes cancel from the kernel. -/
private lemma active_identity {p : ℕ} (hp : 0 < p) (k a b : ℕ) :
    (if powerColor p a = powerColor p b then kernel (p^k) a b else 0) - active p k a b =
      kernel (p^k) a b := by
  let q := p^k
  have h2 : q ∣ 2*a ↔ (a : ZMod q) = -(a : ZMod q) := by rw [two_mul, opp_mod_sum]
  have eqif := eq_mod_dist q a b
  have oppif := opp_mod_sum q a b
  change (if _ then kernel q a b else 0) - ind (q ∣ a+b ∧ ¬ q ∣ 2*a) = _
  change _ = kernel q a b
  unfold kernel
  unfold ind
  simp only [← oppif, ← eqif, h2]
  by_cases ha : (a : ZMod q) = -(a : ZMod q)
  · have hiff : (a : ZMod q) = (b : ZMod q) ↔ (a : ZMod q) = -(b : ZMod q) :=
      ⟨fun h => by simpa [← h] using ha, fun h => by simpa [h] using ha⟩
    split_ifs <;> (norm_num at * <;> grind)
  · by_cases h₁ : (a : ZMod q) = (b : ZMod q)
    · have hne : (a : ZMod q) ≠ -(b : ZMod q) := by simpa only [← h₁] using ha
      have hc := powerColor_eq ha h₁
      split_ifs <;> (norm_num at * <;> grind)
    · by_cases h₂ : (a : ZMod q) = -(b : ZMod q)
      · have hc := powerColor_ne hp ha h₂
        split_ifs <;> (norm_num at * <;> grind)
      · split_ifs <;> (norm_num at * <;> grind)

private noncomputable def cw (c : ℕ → Bool) (p k a b : ℕ) : ℝ :=
  (if c a = c b then kernel (p^k) a b else 0) * Real.log p

private noncomputable def aw (p k a b : ℕ) : ℝ := active p k a b * Real.log p

private lemma cw_nonneg (A : Finset ℕ) (c : ℕ → Bool) (p k : ℕ) (hp : 0 < p) :
    0 ≤ ∑ a ∈ A, ∑ b ∈ A, cw c p k a b := by
  let : NeZero (p^k) := ⟨pow_ne_zero _ hp.ne'⟩
  simpa only [cw, ← Finset.sum_mul] using
    mul_nonneg (same_kernel_nonneg A (p^k) c) (Real.log_natCast_nonneg p)

private lemma aw_le_cw (A : Finset ℕ) (p k : ℕ) (hp : 0 < p) :
    (∑ a ∈ A, ∑ b ∈ A, aw p k a b) ≤ ∑ a ∈ A, ∑ b ∈ A, cw (powerColor p) p k a b := by
  have he (a b : ℕ) : cw (powerColor p) p k a b - aw p k a b = cw (fun _ => true) p k a b := by
    simp only [cw, aw, ← sub_mul, active_identity hp, ↓reduceIte]
  have h := cw_nonneg A (fun _ => true) p k hp
  simp_rw [← he, Finset.sum_sub_distrib] at h
  exact sub_nonneg.mp h

private lemma four_sum_swap (S A : Finset ℕ) (K : ℕ → Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ p ∈ S, ∑ k ∈ K p, ∑ a ∈ A, ∑ b ∈ A, f p k a b =
      ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ S, ∑ k ∈ K p, f p k a b := by
  simpa only [Finset.sum_sigma, Finset.sum_product] using
    (Finset.sum_comm (s := S.sigma K) (t := A ×ˢ A)
      (f := fun (u : Sigma fun _ : ℕ => ℕ) (z : ℕ × ℕ) => f u.1 u.2 z.1 z.2))

private lemma cw_indi_bound (S : Finset ℕ) (c : ℕ → Bool) (N a b : ℕ)
    (ha : 0 < a) (hsum : a+b ≤ N) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsm : a ≠ b → (a+b).primeFactors ⊆ S) :
    (∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N), cw c p k a b) ≤
      if a = b then (S.card : ℝ)*Real.log N else 0 := by
  have hdN : Nat.dist a b ≤ N := by dsimp [Nat.dist]; omega
  by_cases h : c a = c b
  · simp only [cw, kernel, ind, h, ↓reduceIte, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
    by_cases he : a = b
    · subst b
      simp only [Nat.dist_self, dvd_zero, ↓reduceIte]
      have hL : (∑ p ∈ S, ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log p) ≤ ∑ _p ∈ S, Real.log N :=
        Finset.sum_le_sum fun p hp => full_level_sum_le_log (by omega) (hS p hp)
      have hnn : 0 ≤ ∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N),
            if p^k ∣ a+a then Real.log p else 0 := by
        apply Finset.sum_nonneg; intro p hp; apply Finset.sum_nonneg; intro k hk; positivity
      simpa only [Finset.sum_const, nsmul_eq_mul] using (sub_le_self _ hnn).trans hL
    · simp only [he, ↓reduceIte, sub_nonpos]
      have hdpos : 0 < Nat.dist a b := Nat.pos_of_ne_zero <| mt Nat.eq_of_dist_eq_zero he
      have hL := levels_le_log S hdpos hdN hS
      rw [← log_eq_levels S (by omega) hsum hS (hsm he)]
      refine hL.trans (Real.log_le_log (by exact_mod_cast hdpos) ?_)
      exact_mod_cast (show Nat.dist a b ≤ a+b by dsimp [Nat.dist]; omega)
  · have hne : a ≠ b := fun he => h (congrArg c he)
    simp [cw,h,hne]

private lemma cw_all_bound (A S : Finset ℕ) (N : ℕ) (c : ℕ → Bool)
    (hpos : ∀ a ∈ A, 0<a) (hle : ∀ a∈A, ∀ b∈A, a+b ≤ N)
    (hS : ∀ p ∈ S, Nat.Prime p) (hsm : ∀ a∈A, ∀ b∈A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (∑ p ∈ S, ∑ k ∈ Finset.Icc 1 (Nat.log p N), ∑ a ∈ A, ∑ b ∈ A, cw c p k a b) ≤
      (A.card : ℝ) * ((S.card : ℝ)*Real.log N) := by
  rw [four_sum_swap]
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, if a = b then (S.card : ℝ)*Real.log N else 0 :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        cw_indi_bound S c N a b (hpos a ha) (hle a ha b hb) hS (hsm a ha b hb)
    _ = _ := by simp [nsmul_eq_mul]

/-- Summing the height contributions at each prime, bounded by signed-kernel
energy on its color classes. -/
theorem energy_bound (A S : Finset ℕ) (H : ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hle : ∀ a ∈ A, a ≤ H) (hS : ∀ p ∈ S, Nat.Prime p)
    (hsm : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (a+b).primeFactors ⊆ S) :
    (∑ a ∈ A, ∑ b ∈ A, Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ)) ≤
      4 * (A.card : ℝ) * (S.card : ℝ)^2 * Real.log (2 * (H : ℝ)) := by
  let N := 2*H
  let K (p : ℕ) := Finset.Icc 1 (Nat.log p N)
  have hu (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) : a+b ≤ N := by
    dsimp [N]; have := hle a ha; have := hle b hb; omega
  have hpbound (p : ℕ) (hp : p ∈ S) :
      (∑ k ∈ K p, ∑ a ∈ A, ∑ b ∈ A, aw p k a b) ≤ (A.card : ℝ)*(S.card * Real.log N) := by
    let c := powerColor p
    calc
      _ ≤ ∑ k ∈ K p, ∑ a ∈ A, ∑ b ∈ A, cw c p k a b :=
        Finset.sum_le_sum fun k _ => aw_le_cw A p k (hS p hp).pos
      _ ≤ ∑ p' ∈ S, ∑ k ∈ K p', ∑ a ∈ A, ∑ b ∈ A, cw c p' k a b :=
        Finset.single_le_sum (fun q hq => Finset.sum_nonneg (fun k _ => cw_nonneg A c q k (hS q hq).pos)) hp
      _ ≤ _ := cw_all_bound A S N c hpos hu hS hsm
  have hpair (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) :
      Real.log ((max a b / Nat.gcd a b : ℕ) : ℝ) ≤ 2 * (∑ p ∈ S, ∑ k ∈ K p, aw p k a b) := by
    by_cases he : a = b
    · subst b; simp [Nat.div_self (hpos a ha), aw, active, ind, two_mul]
    · simpa only [K, aw, active, ind, ite_mul, one_mul, zero_mul] using
        logHt_le_active a b N S (hpos a ha) (hpos b hb) (hu a ha b hb) hS (hsm a ha b hb he)
  calc
    _ ≤ ∑ a ∈ A, ∑ b ∈ A, 2 * (∑ p ∈ S, ∑ k ∈ K p, aw p k a b) :=
      Finset.sum_le_sum fun a ha => Finset.sum_le_sum (hpair a ha)
    _ = 2 * (∑ p ∈ S, ∑ k ∈ K p, ∑ a ∈ A, ∑ b ∈ A, aw p k a b) := by
      rw [four_sum_swap]; simp only [Finset.mul_sum]
    _ ≤ 2 * (∑ _p ∈ S, (A.card : ℝ) * (S.card * Real.log N)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpbound) (by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, N, Nat.cast_mul, Nat.cast_ofNat]
      have hlog : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2*H)
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg A.card) (sq_nonneg (S.card : ℝ))) hlog]

end Erdos126
