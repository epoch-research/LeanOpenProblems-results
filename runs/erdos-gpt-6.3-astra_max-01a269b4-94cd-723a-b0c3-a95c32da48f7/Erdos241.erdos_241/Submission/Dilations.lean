import Submission.PairFourier

/-!
# Four-term sums with a bounded dilation

We count coincidences of `x₁+x₂+b*(x₃+x₄)` modulo a number slightly larger
than `N`. A sixth moment bound permits control of the nonzero frequencies
by choosing `b` in a range independent of `N`.
-/
open Finset
namespace Erdos241.Dilations
open Shifts

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def form (b : ℕ) : Quad → ℕ := fun (x,y,z,w) ↦ x+y+b*(z+w)

def count (A : Finset ℕ) (L b : ℕ) : ℕ :=
  let Q := A ×ˢ A ×ˢ A ×ˢ A
  ({t ∈ Q ×ˢ Q | form b t.1 % L = form b t.2 % L} : Finset (Quad × Quad)).card

noncomputable section
variable {A : Finset ℕ} {N L : ℕ}

private lemma pow_mod (hl : 0 < L) (a : ℕ) : root L ^ (a % L) = root L ^ a := by
  have h : IsPrimitiveRoot (root L) L := Complex.isPrimitiveRoot_exp L hl.ne'
  simpa only [← h.eq_orderOf] using pow_mod_orderOf (root L) a

private lemma quad_wave (hl : 0 < L) (k b x y z w : ℕ) :
    wave L k (form b (x,y,z,w) % L) = wave L k x * (wave L k y *
      (wave L (b*k%L) z * wave L (b*k%L) w)) := by
  simp only [wave, form]
  rw [pow_mul, pow_mod hl, ← pow_mul, show z * (b*k%L) = (b*k%L) * z by ring,
      pow_mul _ (b*k%L) z, pow_mod hl, ← pow_mul,
      show w * (b*k%L) = (b*k%L) * w by ring, pow_mul _ (b*k%L) w, pow_mod hl,
      ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

lemma count_eq (A : Finset ℕ) (hl : 0 < L) (b : ℕ) :
    (L:ℝ) * count A L b = ∑ k ∈ range L,
      ‖coeff A L k‖^4 * ‖coeff A L (b*k%L)‖^4 := by
  let Q := A ×ˢ A ×ˢ A ×ˢ A
  have h := parseval hl Q (fun p ↦ form b p % L) (fun _ _ ↦ Nat.mod_lt _ hl)
  unfold count
  refine h.symm.trans (sum_congr rfl fun k _ ↦ ?_)
  have he : ∑ p ∈ Q, wave L k (form b p % L) = coeff A L k * (coeff A L k *
      (coeff A L (b*k%L) * coeff A L (b*k%L))) := by
    simp only [Q, coeff, sum_product, quad_wave hl, ← mul_sum, ← sum_mul]
  rw [he, norm_mul, norm_mul, norm_mul]
  ring

lemma zero_le_count (A : Finset ℕ) (hl : 0 < L) (b : ℕ) :
    (#A:ℝ)^8 ≤ L * (count A L b : ℝ) := by
  rw [count_eq A hl]
  have h := single_le_sum (f := fun k ↦ ‖coeff A L k‖^4 * ‖coeff A L (b*k%L)‖^4)
    (fun _ _ ↦ by positivity) (mem_range.mpr hl)
  simpa [coeff,wave, ← pow_add] using h

private def val3 : Triple → ℕ := fun (a,b,c) ↦ a+b+c

private lemma tri_bound (hu : UniqueSums A 3) :
    let T := A ×ˢ A ×ˢ A
    ({p ∈ T ×ˢ T | val3 p.1 = val3 p.2} : Finset (Triple × Triple)).card ≤ 27 * #A^3 := by
  intro T
  have hT : #T = #A^3 := by simp [T]; ring
  nth_rw 1 [← hT]
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst)
    (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
  rintro ⟨a,b,c⟩ h
  let S : Finset ℕ := {a,b,c}
  have hS : #S ≤ 3 := by
    have := card_insert_le a ({b,c} : Finset ℕ)
    have := card_insert_le b ({c} : Finset ℕ)
    have : #({c} : Finset ℕ) = 1 := card_singleton _
    unfold S; omega
  apply le_trans _ (show #(S ×ˢ S ×ˢ S) ≤ 27 by
    simp only [card_product]; exact Nat.mul_le_mul hS (Nat.mul_le_mul hS hS))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨u,x,y,z⟩ hp
    obtain ⟨⟨hmem,he⟩,rfl⟩ := show _ ∧ _ from by
      simpa only [Finset.mem_coe, mem_filter] using hp
    simp only [T,mem_product] at hmem
    have hu' : ({a,b,c} : Multiset ℕ) = {x,y,z} := by
      simp only [val3] at he
      rcases hmem with ⟨⟨ha,hb,hc⟩,hx,hy,hz⟩
      apply hu <;> simp [ha,hb,hc,hx,hy,hz]; omega
    have hx : x ∈ ({a,b,c} : Multiset ℕ) := hu'.symm ▸ (by simp : x ∈ ({x,y,z} : Multiset ℕ))
    have hy : y ∈ ({a,b,c} : Multiset ℕ) := hu'.symm ▸ (by simp : y ∈ ({x,y,z} : Multiset ℕ))
    have hz : z ∈ ({a,b,c} : Multiset ℕ) := hu'.symm ▸ (by simp : z ∈ ({x,y,z} : Multiset ℕ))
    simpa [S] using And.intro hx (And.intro hy hz)
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

theorem sixth (hs : A ⊆ Icc 1 N) (hu : UniqueSums A 3) (hN : N < L) :
    (∑ k ∈ range L, ‖coeff A L k‖^6) ≤ 108 * L * (#A:ℝ)^3 := by
  let T := A ×ˢ A ×ˢ A
  have hl : 0 < 4*L := by omega
  have ht : ∀ p ∈ T, val3 p < 4*L := by
    rintro ⟨a,b,c⟩ hp
    rcases mem_product.mp hp with ⟨ha,hbc⟩
    have := (mem_Icc.mp (hs ha)).2
    have := (mem_Icc.mp (hs (mem_product.mp hbc).1)).2
    have := (mem_Icc.mp (hs (mem_product.mp hbc).2)).2
    simp only [val3] at *; omega
  have h : (∑ k ∈ range (4*L), ‖coeff A (4*L) k‖^6) ≤ 108 * L * (#A:ℝ)^3 := by
    have h' : (#{p ∈ T ×ˢ T | val3 p.1 = val3 p.2}:ℝ) ≤ 27 * (#A:ℝ)^3 := by
      exact_mod_cast tri_bound hu
    have e := parseval hl T val3 ht
    refine le_trans (le_of_eq ((sum_congr rfl ?_).trans e)) ?_
    · intro k _
      have he : ∑ p ∈ T, wave (4*L) k (val3 p) = coeff A (4*L) k *
          (coeff A (4*L) k * coeff A (4*L) k) := by
        simp only [T,val3,coeff,wave,sum_product,add_mul,pow_add,← mul_sum,← sum_mul,mul_assoc]
      rw [he,norm_mul,norm_mul]; ring
    · push_cast
      linarith only [mul_le_mul_of_nonneg_left h' (show (0:ℝ) ≤ L by positivity)]
  let s := (range L).image (fun k ↦ 4*k)
  have hu' : s ⊆ range (4*L) := by
    intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hu' (fun _ _ _ ↦ by positivity)).trans h)
  unfold s
  rw [sum_image (by intro i _ j _ he; dsimp at he; omega)]
  refine le_of_eq (sum_congr rfl fun k _ ↦ ?_)
  suffices h : coeff A (4*L) (4*k) = coeff A L k by rw [h]
  refine sum_congr rfl (fun a _ ↦ ?_)
  rw [wave_exp,wave_exp]
  congr 2
  push_cast
  ring

end

/-- Modulus just above `N` and coprime to the dilations and their differences. -/
def period (K N : ℕ) := K.factorial * (N / K.factorial + 1) + 1

lemma period_bounds (K N : ℕ) :
    N < period K N ∧ period K N ≤ N + K.factorial + 1 := by
  have hm := Nat.mod_lt N (Nat.factorial_pos K)
  have := Nat.mod_add_div N K.factorial
  unfold period
  rw [Nat.mul_add, mul_one]
  omega

variable {A : Finset ℕ} {N L K : ℕ}

private lemma period_coprime {b : ℕ} (N : ℕ) (hb : b ∈ range K) :
    (period K N).Coprime (b+1) := by
  have hd := Nat.dvd_factorial (Nat.succ_pos b) (show b+1 ≤ K from mem_range.mp hb)
  unfold period
  exact (Nat.Coprime.of_dvd_left (dvd_mul_of_dvd_left hd _)
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).symm

private lemma inj_b {k : ℕ} (hk : k ∈ (range (period K N)).erase 0) :
    Set.InjOn (fun i ↦ (i+1)*k % period K N) (range K : Finset ℕ) := by
  have hl := mem_range.mp (mem_erase.mp hk).2
  have hn := (mem_erase.mp hk).1
  have sep (i j : ℕ) (hj : j ∈ range K) (hij : i < j)
      (h : (i+1)*k % period K N = (j+1)*k % period K N) : False := by
    have H := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right k
      (show i+1 ≤ j+1 by omega))).mp (show (i+1)*k ≡ (j+1)*k [MOD period K N] from h)
    rw [← Nat.sub_mul, show j+1-(i+1) = j-i by omega] at H
    have hj' := mem_range.mp hj
    have hc := period_coprime N (show j-i-1 ∈ range K by rw [mem_range]; omega)
    rw [show j-i-1+1 = j-i by omega] at hc
    exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hl) (hc.dvd_of_dvd_mul_left H)
  intro i hi j hj h
  rcases lt_trichotomy i j with hs | he | hs
  · exact (sep i j hj hs h).elim
  · exact he
  · exact (sep j i hi hs h.symm).elim

private lemma sum_remap {s : Finset ℕ} (hl : 0 < L) (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (g : ℕ → ℕ) (hi : Set.InjOn (fun i ↦ g i % L) s) :
    (∑ i ∈ s, f (g i % L)) ≤ ∑ k ∈ range L, f k := by
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ ↦ hf x)
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hl)

private lemma overlap_bound (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (N : ℕ) (hK : 0 < K) :
    let L := period K N
    ∃ b ∈ range K, (K:ℝ) * (∑ k ∈ (range L).erase 0, f k * f ((b+1)*k % L)) ≤
      (∑ k ∈ range L, f k)^2 := by
  intro L
  let S := ∑ k ∈ range L, f k
  let G := fun b ↦ ∑ k ∈ (range L).erase 0, f k * f ((b+1)*k % L)
  have hl : 0 < L := Nat.zero_lt_of_lt (period_bounds K N).1
  have h : ∑ b ∈ range K, G b ≤ S^2 := by
    unfold G
    rw [sum_comm, sq]
    have hS : 0 ≤ S := sum_nonneg (fun k _ ↦ hf k)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (range L))
        (f := f) (fun k _ _ ↦ hf k)) hS)
    rw [sum_mul]
    refine sum_le_sum fun k hk ↦ ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (sum_remap hl f hf (fun i ↦ (i+1)*k) (inj_b hk)) (hf k)
  change ∃ b ∈ range K, (K:ℝ) * G b ≤ S^2
  by_contra! hnot
  have hh := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hK.ne') hnot
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left h (by positivity))

private lemma split_bound (r m x y : ℝ) (hr : 0 ≤ r) :
    3 * r * m^4 * (x^4*y^4) ≤ m^6*(x^6+y^6)+r^3*(x^6*y^6) := by
  let a := m^2*x^2
  let b := m^2*y^2
  let c := r*x^2*y^2
  have h : 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(a-c)^2) := by
    unfold a b c; positivity
  unfold a b c at h
  linarith only [h]

/-- One of the first `r³` dilations has near-minimal collision count.
The estimate is uniform over all `B₃` sets of size at least `N^(1/3)`. -/
theorem exists_dilation (hs : A ⊆ Icc 1 N) (hu : UniqueSums A 3)
    (hm : N ≤ #A^3) (hn : 0 < N) {r : ℕ} (hr : 0 < r)
    (hL : L = period (r^3) N) (hsL : L ≤ 2*N) :
    ∃ b ∈ Icc 1 (r^3), (L:ℝ) * count A L b ≤ (#A:ℝ)^8 +
        7848/r * L * (#A:ℝ)^5 := by
  subst L
  let L := period (r^3) N
  let m : ℝ := #A
  have hN : N < L := (period_bounds _ _).1
  have hl : 0 < L := hn.trans hN
  have hm' : (L:ℝ) ≤ 2*m^3 := by
    unfold m
    exact_mod_cast hsL.trans (Nat.mul_le_mul_left 2 hm)
  have hp : 0 < m := by
    have : 0 < #A := Nat.pos_of_ne_zero (fun e ↦ by rw [e] at hm; simp at hm; omega)
    unfold m; positivity
  let u : ℕ → ℝ := fun k ↦ ‖coeff A L k‖
  let f : ℕ → ℝ := fun k ↦ u k ^ 6
  have hf : ∀ k, 0 ≤ f k := fun k ↦ by unfold f; positivity
  let s := (range L).erase 0
  let S := ∑ k ∈ range L, f k
  have hS : S ≤ 108*L*m^3 := sixth hs hu hN
  obtain ⟨i,hi,hc⟩ := overlap_bound f hf N (pow_pos hr 3)
  let g : ℕ → ℕ := fun k ↦ (i+1)*k%L
  change ((↑(r^3 : ℕ)):ℝ) * (∑ k ∈ s, f k * f (g k)) ≤ S^2 at hc
  rw [Nat.cast_pow] at hc
  have h₁ : ∑ k ∈ s, f k ≤ S :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ ↦ hf k)
  have h₂ : ∑ k ∈ s, f (g k) ≤ S := by
    refine sum_remap hl f hf (fun k ↦ (i+1)*k) ?_
    intro k hk j hj he
    have eq : (i+1)*k ≡ (i+1)*j [MOD L] := he
    exact (eq.cancel_left_of_coprime (period_coprime N hi)).eq_of_lt_of_lt
      (mem_range.mp (mem_erase.mp hk).2) (mem_range.mp (mem_erase.mp hj).2)
  let w := fun k ↦ u k^4 * u (g k)^4
  have hw := sum_le_sum (s := s) fun k _ ↦ split_bound (r:ℝ) m (u k) (u (g k)) (by positivity)
  change ∑ k ∈ s, 3 * (r:ℝ) * m^4 * w k ≤
      ∑ k ∈ s, (m^6 * (f k + f (g k)) + (r:ℝ)^3 * (f k * f (g k))) at hw
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at hw
  refine ⟨i+1, mem_Icc.mpr ⟨by omega, mem_range.mp hi⟩, ?_⟩
  rw [count_eq _ hl]
  change ∑ k ∈ range L, w k ≤ m^8 + 7848/r * L * m^5
  have hz : w 0 = m^8 := by simp [w, u, g, coeff, wave, m, ← pow_add]
  rw [← sum_erase_add _ w (mem_range.mpr hl), hz, add_comm (∑ _ ∈ _, _)]
  apply add_le_add_right
  apply (mul_le_mul_iff_right₀ (show 0 < 3*(r:ℝ)*m^4 by positivity)).mp
  have h₃ := pow_le_pow_left₀ (show 0 ≤ S from sum_nonneg fun k _ ↦ hf k) hS 2
  have h₄ := mul_le_mul_of_nonneg_left hm' (show 0 ≤ (L:ℝ)*m^6 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add (h₁.trans hS) (h₂.trans hS))
    (show 0 ≤ m^6 by positivity)
  have he : 3*(r:ℝ)*m^4 * (7848/r * L * m^5) = 23544 * L * m^9 := by
    field_simp; ring
  rw [he]
  change 3*(r:ℝ)*m^4 * (∑ k ∈ s, w k) ≤ _
  linarith only [hw, hc, h₃, h₄, h₅]

end Erdos241.Dilations
