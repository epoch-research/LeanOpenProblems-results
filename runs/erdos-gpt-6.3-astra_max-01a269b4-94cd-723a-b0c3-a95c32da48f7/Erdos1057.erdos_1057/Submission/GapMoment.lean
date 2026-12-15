import Submission.LabelMoment

/-! # Weighted gcd moments on close pairs

An incidence of two products with small nonzero difference incurs a gcd
multiplicity when the residue of the absorbed label is retained. The gcd
can be charged against *either* product or their difference. This gives a
uniform bound logarithmic in the scale, not polynomial in the gap length.
-/

namespace Erdos1057.Dispersion
open Finset
noncomputable section

def τ (n : ℕ) : ℝ := n.divisors.card

theorem tau_nonneg (n : ℕ) : 0 ≤ τ n := Nat.cast_nonneg _

theorem tau_dvd {m n : ℕ} (hn : 0 < n) (h : m ∣ n) : τ m ≤ τ n :=
  Nat.cast_le.mpr (card_divisors_mono_dvd hn h)

theorem tau_mul (m n : ℕ) : τ (m*n) ≤ τ m * τ n := by
  unfold τ
  exact_mod_cast card_divisors_mul_le _ _

lemma tau_moment (X k : ℕ) : ∑ n ∈ Ioc 0 X, (τ n)^k ≤ (X:ℝ) * (1+Real.log X)^(2^k) := by
  have h := divisor_harmonic X k
  rw [Ico_add_one_right_eq_Icc, show Icc 1 X = Ioc 0 X from Icc_add_one_left_eq_Ioc 0 X] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg X))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
  rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr h₁),mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) (pow_nonneg (tau_nonneg _) _)

lemma sum_gcd_bound (X n : ℕ) (hn : 0 < n) :
    ∑ x ∈ Ioc 0 X, (n.gcd x : ℝ) ≤ X * τ n := by
  calc
    _ ≤ ∑ x ∈ Ioc 0 X, ∑ d ∈ n.divisors, if d ∣ x then (d:ℝ) else 0 := by
      refine sum_le_sum fun x _ => ?_
      have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n x,hn.ne'⟩
      simpa only [if_pos (Nat.gcd_dvd_right n x)] using
        single_le_sum (f := fun d => if d ∣ x then (d:ℝ) else 0)
          (fun d _ => by split <;> positivity) hd
    _ ≤ ∑ _d ∈ n.divisors, (X:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      let T := (Ioc 0 X).filter fun x => d ∣ x
      have hm {x} (h : x ∈ T) : 0 < x ∧ x ≤ X ∧ d ∣ x :=
        ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,(mem_Ioc.mp (mem_filter.mp h).1).2,
          (mem_filter.mp h).2⟩
      have hc : T.card ≤ (Ioc 0 (X/d)).card := by
        apply card_le_card_of_injOn (fun i => i/d)
        · intro x hx
          obtain ⟨hp,hx',hd⟩ := hm hx
          exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.pos_of_dvd_of_pos hd hp),
            Nat.div_le_div_right hx'⟩
        · intro x hx y hy he
          exact (Nat.div_mul_cancel (hm hx).2.2).symm.trans
            ((congrArg (· * d) he).trans (Nat.div_mul_cancel (hm hy).2.2))
      rw [Nat.card_Ioc,Nat.sub_zero] at hc
      exact_mod_cast (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self X d)
    _ = _ := by rw [sum_const,nsmul_eq_mul, mul_comm]; rfl

private lemma gcd_weighted (X H k : ℕ) :
    (∑ p ∈ Ioc 0 X ×ˢ Ioc 0 H, (Nat.gcd p.1 p.2 : ℝ) * (τ p.1)^k) ≤
      H * (X * (1+Real.log X)^(2^(k+1))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tau_moment X (k+1)) (Nat.cast_nonneg H))
  rw [sum_product,mul_sum]
  refine sum_le_sum fun x hx => ?_
  dsimp only
  rw [← sum_mul,pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_gcd_bound H x (mem_Ioc.mp hx).1)
    (pow_nonneg (tau_nonneg _) _)

abbrev NPair := ℕ × ℕ

def gap (p : NPair) : ℕ := Nat.dist p.1 p.2

def height (p : NPair) : ℝ := max (τ p.1) (max (τ p.2) (τ (gap p)))

def close (X H : ℕ) (p : NPair) : Prop :=
  p.1 ∈ Ioc 0 X ∧ p.2 ∈ Ioc 0 X ∧ gap p ∈ Ioc 0 H

lemma close.height_one {X H : ℕ} {p : NPair} (h : close X H p) : 1 ≤ height p :=
  (one_le_divisors (mem_Ioc.mp h.1).1).trans (le_max_left ..)

lemma height_fst (p : NPair) : τ p.1 ≤ height p := le_max_left ..
lemma height_snd (p : NPair) : τ p.2 ≤ height p := (le_max_left ..).trans (le_max_right ..)
lemma height_gap (p : NPair) : τ (gap p) ≤ height p := (le_max_right ..).trans (le_max_right ..)

/-- The sign flag bounds the multiplicity of each projection by two. -/
private lemma projection {X H : ℕ} (P : Finset NPair)
    (q : NPair → NPair) (hq : ∀ p ∈ P, q p ∈ Ioc 0 X ×ˢ Ioc 0 H)
    (hi : ∀ p ∈ P, ∀ s ∈ P, q p = q s → (p.1 ≤ p.2 ↔ s.1 ≤ s.2) → p = s)
    (k : ℕ) :
    ∑ p ∈ P, (Nat.gcd (q p).1 (q p).2 : ℝ) * (τ (q p).1)^k ≤
      2 * (H * (X * (1+Real.log X)^(2^(k+1)))) := by
  let f (p : NPair) := (Nat.gcd p.1 p.2 : ℝ) * (τ p.1)^k
  let F (p : NPair) := (decide (p.1 ≤ p.2), q p)
  have hh : Set.InjOn F ↑P := by
    intro p hp s hs he
    exact hi p hp s hs (congrArg Prod.snd he) (by simpa [F] using congrArg Prod.fst he)
  have hm : P.image F ⊆ univ ×ˢ (Ioc 0 X ×ˢ Ioc 0 H) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_univ _,hq p hp⟩
  calc
    _ = ∑ u ∈ P.image F, f u.2 := by rw [sum_image hh]
    _ ≤ ∑ u ∈ univ ×ˢ (Ioc 0 X ×ˢ Ioc 0 H : Finset NPair), f u.2 := by
      refine sum_le_sum_of_subset_of_nonneg hm fun p _ _ => ?_
      unfold f τ; positivity
    _ ≤ _ := by
      rw [sum_product]
      dsimp only
      rw [sum_const,nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left (gcd_weighted X H k) (by norm_num : (0:ℝ) ≤ 2)

lemma gcd_gap (p : NPair) : p.1.gcd (gap p) = p.1.gcd p.2 := by
  rcases le_total p.1 p.2 with h|h
  · rw [gap,Nat.dist_eq_sub_of_le h,Nat.gcd_sub_self_right h]
  · rw [gap,Nat.dist_comm,Nat.dist_eq_sub_of_le h,
      ← Nat.gcd_sub_self_left (show p.1 - p.2 ≤ p.1 by omega),
      Nat.sub_sub_self h,Nat.gcd_sub_self_right h,Nat.gcd_comm]

lemma gcd_gap' (p : NPair) : p.2.gcd (gap p) = p.1.gcd p.2 := by
  simpa only [gap,Nat.dist_comm p.2,Nat.gcd_comm p.2 p.1] using gcd_gap (p.2,p.1)

def pairCost (X H k : ℕ) : ℝ := 6 * H * X * (1+Real.log X)^(2^(k+1))

theorem pair_sum (P : Finset NPair) {X H : ℕ} (hH : H ≤ X)
    (hp : ∀ p ∈ P, close X H p) (k : ℕ) :
    (∑ p ∈ P, (Nat.gcd p.1 p.2 : ℝ) * height p^k) ≤ pairCost X H k := by
  have hi : ∀ p ∈ P, ∀ s ∈ P, ((p.1 = s.1 ∨ p.2 = s.2) ∧ gap p = gap s) →
      (p.1 ≤ p.2 ↔ s.1 ≤ s.2) → p = s := by
    rintro ⟨u,v⟩ _ ⟨a,b⟩ _ he h
    simp only [gap,Nat.dist] at he h
    ext <;> dsimp <;> omega
  have h₁ := projection (X := X) (H := H) P (fun p => (p.1,gap p))
    (fun p h => mem_product.mpr ⟨(hp p h).1,(hp p h).2.2⟩)
    (fun p h s h' e => hi p h s h' ⟨.inl ((Prod.mk.inj e).1),(Prod.mk.inj e).2⟩) k
  have h₂ := projection (X := X) (H := H) P (fun p => (p.2,gap p))
    (fun p h => mem_product.mpr ⟨(hp p h).2.1,(hp p h).2.2⟩)
    (fun p h s h' e => hi p h s h' ⟨.inr ((Prod.mk.inj e).1),(Prod.mk.inj e).2⟩) k
  have h₃ := projection (X := H) (H := X) P (fun p => (gap p,p.1))
    (fun p h => mem_product.mpr ⟨(hp p h).2.2,(hp p h).1⟩)
    (fun p h s h' e => hi p h s h' ⟨.inl ((Prod.mk.inj e).2),(Prod.mk.inj e).1⟩) k
  have hg (p : NPair) : Nat.gcd (gap p) p.1 = p.1.gcd p.2 :=
    (Nat.gcd_comm ..).trans (gcd_gap _)
  simp only [gcd_gap,gcd_gap',hg] at h₁ h₂ h₃
  have hl : Real.log H ≤ Real.log X := by
    rcases H.eq_zero_or_pos with h | h
    · simpa [h] using Real.log_natCast_nonneg X
    exact Real.log_le_log (Nat.cast_pos.mpr h) (Nat.cast_le.mpr hH)
  have h₄ : 2*((X:ℝ)*(H*(1+Real.log H)^(2^(k+1)))) ≤
      2*(X*(H*(1+Real.log X)^(2^(k+1)))) := by
    have := Real.log_natCast_nonneg H
    gcongr
  have ht := add_le_add h₁ (add_le_add h₂ (h₃.trans h₄))
  simp only [← sum_add_distrib] at ht
  refine le_trans ?_ (le_trans ht (le_of_eq (by unfold pairCost; ring)))
  refine sum_le_sum fun p _ => ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have ha := pow_nonneg (tau_nonneg p.1) k
  have hb := pow_nonneg (tau_nonneg p.2) k
  have hc := pow_nonneg (tau_nonneg (gap p)) k
  unfold height
  simp only [max_def]
  split_ifs <;> linarith

variable {ι : Type*}

/-- Sum over arbitrary finite configurations with bounded weighted fibers. -/
theorem gap_moment {X H k : ℕ} {C : ℝ} (hc : 0 ≤ C) (hH : H ≤ X)
    (S : Finset ι) (r : ι → NPair) (f : ι → ℝ)
    (hr : ∀ i ∈ S, close X H (r i))
    (hf : ∀ p ∈ S.image r, (∑ i ∈ S with r i = p, f i) ≤
      C * (Nat.gcd p.1 p.2 * height p^k)) :
    (∑ i ∈ S, f i) ≤ C * pairCost X H k := by
  have hp : ∀ p ∈ S.image r, close X H p := by
    intro p h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact hr i hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_sum _ hH hp k) hc)
  rw [← sum_fiberwise_of_maps_to (s := S) (g := r) (t := S.image r)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  exact sum_le_sum hf

end
end Erdos1057.Dispersion
