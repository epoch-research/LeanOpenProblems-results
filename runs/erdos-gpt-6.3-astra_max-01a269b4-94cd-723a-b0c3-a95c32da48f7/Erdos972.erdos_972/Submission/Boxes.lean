import Submission.SemiprimeMass

/-!
# Packing semiprime boxes and a strict gap in the sparse energy bound

At scale `X = A^(12*n)` we use one box for each of `n` possible
logarithmic sizes for the smaller factor. Products in distinct boxes are
distinct. No distribution theorem for pairs of primes is needed here.
-/
noncomputable section
namespace Erdos972.Spectral.Sparse
open Erdos972.Selberg Finset Filter

variable {a n j A B Y z : ℕ} {S : Finset ℝ}

private def rect (A n j : ℕ) := band A (A^j) ×ˢ band (A^100) (A^(12*n-j))
private def pack (A n : ℕ) := (Ico (3*n) (4*n)).biUnion (rect A n)

private lemma disj (_hn : 10 ≤ n) (ha : 2 ≤ A) :
    (Ico (3*n) (4*n) : Set ℕ).PairwiseDisjoint (rect A n) := by
  have h (i j : ℕ) (hi : i ∈ Ico (3*n) (4*n)) (hij : i < j) :
      Disjoint (rect A n i) (rect A n j) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨⟨_,hx'⟩,hp⟩ := mem_band.mp (mem_product.mp hx).1
    obtain ⟨⟨hy',_⟩,_⟩ := mem_band.mp (mem_product.mp hy).1
    rw [← pow_succ'] at hx'
    have h₁ := (hx'.trans (Nat.pow_le_pow_right (by omega : 0 < A) hij)).antisymm hy'
    have := mem_Ico.mp hi
    exact Nat.Prime.not_prime_pow (x := A) (n := j) (by omega) (h₁ ▸ hp)
  intro i hi j hj he
  rcases lt_or_gt_of_ne he with hij|hji
  · exact h i j hi hij
  · exact (h j i hj hji).symm

private lemma data (_hn : 10 ≤ n) (ha : 2 ≤ A) {x : ℕ × ℕ} (hx : x ∈ pack A n) :
    x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ A^(4*n) ∧ A^(4*n) < x.2 ∧
    A^(12*n) ≤ x.1^4 ∧ A^(12*n) < x.2^2 ∧ A^(12*n) ≤ x.1*x.2 ∧
    x.1*x.2 ≤ A^101 * A^(12*n) := by
  obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  obtain ⟨⟨h₃,h₄⟩,hp⟩ := mem_band.mp (mem_product.mp he).1
  obtain ⟨⟨h₅,h₆⟩,hq⟩ := mem_band.mp (mem_product.mp he).2
  have ha₀ : 1 < A := ha
  rw [← pow_succ'] at h₄
  refine ⟨hp,hq,h₄.trans (Nat.pow_le_pow_right (by omega) h₂),
    (Nat.pow_lt_pow_right ha₀ (by omega : 4*n < 12*n-j)).trans_le h₅,?_,?_,?_,?_⟩
  · refine le_trans ?_ (Nat.pow_le_pow_left h₃ 4)
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left h₅ 2)
    rw [← pow_mul]; exact Nat.pow_lt_pow_right ha₀ (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul h₃ h₅)
    rw [← pow_add,show j+(12*n-j) = 12*n by omega]
  · refine (Nat.mul_le_mul h₄ h₆).trans ?_
    rw [← pow_add,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)

private lemma charge (hn : 10 ≤ n) (ha : 2 ≤ A) (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ x ∈ pack A n, v (x.1*x.2)) ≤
      ∑ m ∈ Icc (A^(12*n)) (A^101*A^(12*n)) with ¬m.Prime, v m := by
  let f (x : ℕ × ℕ) := x.1*x.2
  have h : Set.InjOn f ↑(pack A n) := by
    rintro ⟨p,q⟩ hx ⟨r,s⟩ hy he
    obtain ⟨hp,hq,h₁,h₂,_⟩ := data hn ha hx
    obtain ⟨hr,hs,h₃,h₄,_⟩ := data hn ha hy
    change p*q=r*s at he
    have hd : p ∣ r*s := he ▸ dvd_mul_right ..
    rcases hp.dvd_mul.mp hd with h'|h'
    · have he' : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp h'
      subst r
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos he)
    exact False.elim ((h₁.trans_lt h₄).ne ((Nat.prime_dvd_prime_iff_eq hp hs).mp h'))
  have hs : (pack A n).image f ⊆ (Icc (A^(12*n)) (A^101*A^(12*n))).filter (¬Nat.Prime ·) := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hp,hq,_,_,_,_,h₁,h₂⟩ := data hn ha hx
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,h₂⟩, Nat.not_prime_mul hp.ne_one hq.ne_one⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun i _ _ => hv i)
  rw [sum_image h]

private def Ready (a A Y n : ℕ) :=
  ∀ b ∈ Icc 2 (A^101), ∀ j ∈ Icc (2*n) (12*n), Setup a Y b (A^j)

private lemma summed (hn : 10 ≤ n) (ha : 2 ≤ A) (hy : 3 ≤ Y) (h₀ : Ready a A Y n) (hB : B ≤ A^101)
    (hs : SparseSet a (A^101) Y S) (hh : logLoss ≤ Real.log A / 100) :
    n * ((3/100) * Real.log A * (Real.log (A^101:ℕ))^3) ≤
      ∑ x ∈ pack A n, w x.1 * w x.2 *
        ‖test (insert 0 S) (dualAt (A^101) B (A^(12*n))) (x.1*x.2)‖^2 := by
  have ha₀ : 0 < A := by omega
  have hb : A ≤ A^101 := Nat.le_self_pow (by decide) A
  have hc : A^100 ≤ A^101 := Nat.pow_le_pow_right ha₀ (by decide)
  have h₂ : 98/100 * Real.log (A^101:ℕ) ≤ Real.log (A^100:ℕ) - logLoss := by
    simp only [Nat.cast_pow,Real.log_pow]
    norm_num
    linarith [Real.log_nonneg (show 1 ≤ (A:ℝ) by exact_mod_cast ha₀)]
  have hm := h₀ _ (mem_Icc.mpr ⟨ha.trans hb,le_rfl⟩)
  rw [pack,sum_biUnion (disj hn ha)]
  have he : #(Ico (3*n) (4*n)) = n := by rw [Nat.card_Ico]; omega
  refine le_trans (le_of_eq (show _ = ∑ _ ∈ Ico (3*n) (4*n),
      (3/100) * Real.log A * (Real.log (A^101:ℕ))^3 by rw [sum_const,nsmul_eq_mul,he])) ?_
  refine sum_le_sum fun j hj => ?_
  obtain ⟨h₁,h₃⟩ := mem_Ico.mp hj
  rw [rect,sum_product]
  exact box (h₀ _ (mem_Icc.mpr ⟨ha,hb⟩) _ (mem_Icc.mpr ⟨by omega,by omega⟩))
    (hm _ (mem_Icc.mpr ⟨by omega,by omega⟩)) (hm _ (mem_Icc.mpr ⟨by omega,by omega⟩))
    hB (by simp [Real.log_pow]) hc hy hs (by positivity) (by positivity) (by positivity) hh h₂

private lemma margin (hn : 10 ≤ n) (ha : 2 ≤ A) (hy : 3 ≤ Y) (h₀ : Ready a A Y n) (hB : B ≤ A^101)
    (hs : SparseSet a (A^101) Y S) (hh : logLoss ≤ Real.log A / 100) :
    score B (A^(12*n)) S ≤ (1-1/1000000)*(Real.log (A^101:ℕ))^2 := by
  let b := A^101
  let X := A^(12*n)
  have hb : 2 ≤ b := ha.trans (Nat.le_self_pow (by decide) A)
  have hm := h₀ _ (mem_Icc.mpr ⟨hb,le_rfl⟩) (12*n) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  obtain ⟨r,z,P,h,hz,hK⟩ := hm.build
  have hi : b ≤ X := Nat.pow_le_pow_right (by omega : 0 < A) (by omega : 101 ≤ 12*n)
  have hN : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hL : 1/2 ≤ Real.log A := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast ha : (2:ℝ) ≤ A)
    linarith [Real.log_two_gt_d9]
  have he : Real.log X = (12:ℝ)*n*Real.log A := by unfold X; simp [Real.log_pow]
  have hx : 20 ≤ Real.log X := by rw [he]; nlinarith
  have hh₀ : 0 < Real.log X := by linarith
  have hsl : (Real.log b)^3 / 160000 ≤ slack b B X z S := by
    apply le_of_mul_le_mul_left _ (show 0 < 400*Real.log X by positivity)
    have hh' := charge hn ha (value b X z (insert 0 S) (dualAt b B X)) (h.val_nn _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 400*Real.log X))
    rw [show 400 * Real.log X * ((Real.log b)^3 / 160000) =
        n * ((3/100)*Real.log A*(Real.log (A^101:ℕ))^3) by rw [he]; unfold b; ring]
    refine (summed hn ha hy h₀ hB hs hh).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x h₁ => ?_
    obtain ⟨hp,hq,_,_,h₁,h₂,_,h₃⟩ := data hn ha h₁
    exact semivalue hp hq h.pos hz hx h₁ h₂ (by omega) h₃ hi _ _
  have ht := h.duality hB hs.good hs.root
  have h₁ := ht.trans (mul_le_mul_of_nonneg_right (hK _ (by positivity)
    (by exact_mod_cast hs.size)) (add_nonneg (sq_nonneg _) (score_nn ..)))
  have h₂ := Real.log_pos (by exact_mod_cast hb : (1:ℝ) < b)
  have h₃ : 4 * Real.log b * score B X S + slack b B X z S ≤
      (2+eps)*Real.log b * ((Real.log b)^2 + score B X S) := h₁
  change score B X S ≤ (1-1/1000000)*(Real.log b)^2
  apply le_of_mul_le_mul_left _ (show 0 < (2-eps)*Real.log b from
    mul_pos (by unfold eps; norm_num) h₂)
  unfold eps at h₃ ⊢
  linarith only [h₃,hsl,pow_pos h₂ 3]

/-- A strict sparse spectral gap. `X = Y^(6a)`, so the allowed set size is
a power of the band scale and the accessible frequencies reach `X^5/2`.
The scale `Y = A^(2m)` tends to infinity with `m`. -/
theorem sparse_gap_uniform : ∃ a : ℕ, 2 ≤ a ∧
    ∀ A : ℕ, 2 ≤ A → logLoss ≤ Real.log A / 100 → ∀ᶠ m : ℕ in atTop, ∀ B ≤ A^101, ∀ S : Finset ℝ,
      SparseSet a (A^101) (A^(2*m)) S →
        score B (A^(12*(a*m))) S ≤ (1-1/1000000)*(Real.log (A^101:ℕ))^2 := by
  obtain ⟨a,ha',h⟩ := scales_uniform
  refine ⟨a,ha',?_⟩
  intro A ha hh
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h (A^101))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop 10] with m hm hm'
  have hy : m ≤ A^(2*m) := by
    have ht : 2*m < 2^(2*m) := Nat.lt_two_pow_self
    exact le_trans (by omega : m ≤ 2^(2*m)) (Nat.pow_le_pow_left ha _)
  have hs : Ready a A (A^(2*m)) (a*m) := by
    intro b hb j hj
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    refine hK _ (hm.trans hy) b hb _ ?_ ?_
    · rw [← pow_mul,show 2*m*a=2*(a*m) by ring]
      exact Nat.pow_le_pow_right (by omega) h₁
    rw [← pow_mul,show 2*m*(10*a)=20*(a*m) by ring]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact fun _ hB _ ht => margin (hm'.trans (Nat.le_mul_of_pos_left _ (by omega))) ha (by omega) hs hB ht hh

theorem sparse_gap (ha : 2 ≤ A) (hh : logLoss ≤ Real.log A / 100) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ᶠ m : ℕ in atTop, ∀ B ≤ A^101, ∀ S : Finset ℝ,
      SparseSet a (A^101) (A^(2*m)) S →
        score B (A^(12*(a*m))) S ≤ (1-1/1000000)*(Real.log (A^101:ℕ))^2 := by
  obtain ⟨a,ha',h⟩ := sparse_gap_uniform
  exact ⟨a,ha',h A ha hh⟩

end Erdos972.Spectral.Sparse
