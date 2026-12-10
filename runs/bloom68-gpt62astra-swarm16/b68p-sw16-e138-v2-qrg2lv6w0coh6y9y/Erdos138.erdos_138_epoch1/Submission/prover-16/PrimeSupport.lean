import FormalConjecturesUtil
/-! Prime palettes and degeneracy bounds. -/

open Finset Filter Real
open scoped BigOperators Topology
namespace Erdos138.PrimeSupport

private lemma poly_le_exp (a A : ℝ) (ha : 0 < a) (B : ℕ) :
    ∀ᶠ k : ℕ in atTop, A * (k : ℝ)^B ≤ Real.exp (a*k) := by
  have ht := (isLittleO_pow_exp_pos_mul_atTop B ha).bound (c := 1 / (|A| + 1)) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with k hk
  have hk0 : 0 ≤ (k : ℝ)^B := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hk0, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < |A| + 1)] at hk
  calc
    _ ≤ (|A|+1) * (k:ℝ)^B := mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) hk0
    _ = _ := mul_comm _ _
    _ ≤ _ := hk

private lemma pi_sq_ge (m : ℕ) (hm : 1024 ≤ m) : 2 * m + 2 ≤ Nat.primeCounting (m^2) := by
  have hM : 1024 ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog2 : (1:ℝ)/2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  have hlogm : Real.log (m:ℝ) ≤ (m:ℝ)/16 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/64)
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h64 : Real.log (64:ℝ) ≤ 6 := by
      rw [show (64:ℝ) = 2^(6:ℕ) by norm_num, Real.log_pow]
      norm_num1
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith
  have hslog : Real.log ((m:ℝ)^2+1) ≤ (m:ℝ)/4 := by
    have h := Real.log_le_log (show (0:ℝ) < (m:ℝ)^2+1 by positivity)
      (show (m:ℝ)^2+1 ≤ (m:ℝ)^3 by nlinarith [sq_nonneg ((m:ℝ) - 1),mul_nonneg (by linarith : (0:ℝ) ≤ (m:ℝ)-1) (sq_nonneg (m:ℝ))])
    rw [Real.log_pow] at h
    norm_num1 at h
    linarith
  have h := Chebyshev.pi_ge (m^2)
  push_cast at h
  have hpos : 0 < Real.log ((m:ℝ)^2) := Real.log_pos (by nlinarith)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans ?_ h
  apply (le_div_iff₀ hpos).2
  rw [Real.log_pow]
  norm_num1
  nlinarith [mul_nonneg (sq_nonneg (m:ℝ)) (show 0 ≤ Real.log 2 - 1/2 by linarith),
    mul_nonneg (show 0≤(m:ℝ)/16 - Real.log (m:ℝ) by linarith) (show 0 ≤ 4*(m:ℝ)+4 by linarith)]

/-- An explicit supply of primes between m and m². -/
theorem square_palette (m : ℕ) (hm : 1024 ≤ m) :
    ∃ s : Finset ℕ, m < s.card ∧ ∀ q ∈ s, Nat.Prime q ∧ m < q ∧ q ≤ m^2 := by
  classical
  refine ⟨(m^2).primesLE \ m.primesLE, ?_, ?_⟩
  · have hu : m.primesLE.card ≤ m+1 := by
      rw [Nat.primesLE_eq_filter_range]
      simpa using (Finset.card_filter_le (range (m+1)) Nat.Prime)
    have hl := pi_sq_ge m hm
    have hcard := Finset.le_card_sdiff m.primesLE (m^2).primesLE
    rw [Nat.primesLE_card_eq_primeCounting (m^2)] at hcard
    omega
  · intro q hq
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hq
    simp only [Nat.mem_primesLE] at h1 h2
    grind

/-- Polynomially many exponential-sized primes. -/
theorem eventual_prime_palette {a : ℝ} (ha : 0 < a) (A B : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ s : Finset ℕ, A*k^B < s.card ∧
      ∀ q ∈ s, Nat.Prime q ∧ Real.exp (a/2*k) ≤ (q:ℝ) ∧ (q:ℝ) ≤ Real.exp (a*k) := by
  filter_upwards [poly_le_exp (a/2) 1024 (by linarith) 0,
    poly_le_exp (a/2) (A:ℝ) (by linarith) B] with k hk1 hk2
  simp only [pow_zero, mul_one] at hk1
  let m := ⌊Real.exp (a/2*k)⌋₊
  have hm : 1024 ≤ m := Nat.le_floor (by simpa using hk1)
  obtain ⟨s,hs,hh⟩ := square_palette m hm
  have hpoly : A*k^B ≤ m := Nat.le_floor (by exact_mod_cast hk2)
  refine ⟨s,hpoly.trans_lt hs,fun q hq => ?_⟩
  obtain ⟨hp,hb,ht⟩ := hh q hq
  refine ⟨hp, (Nat.floor_lt' hp.ne_zero).mp hb |>.le, ?_⟩
  calc
    (q:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast ht
    _ ≤ (Real.exp (a/2*k))^2 := by gcongr; exact Nat.floor_le (by positivity)
    _ = _ := by rw [sq, ← Real.exp_add]; congr 1; ring

/-- Bound the size of the degenerate label subset. -/
theorem degenerate_card_mul_le {α : Type*} {u : Finset α} {ell : α → ℕ} {E : ℕ}
    (hE : E ≠ 0) (h_inj : Set.InjOn ell (u : Set α)) (hprime : ∀ i ∈ u, (ell i).Prime)
    {L : ℝ} (hL : ∀ i ∈ u, Real.exp L ≤ ell i) :
    ((u.filter (fun i => ell i ∣ E)).card : ℝ) * L ≤ Real.log E := by
  classical
  let s := (u.filter fun i => ell i ∣ E).image ell
  have hsub : s ⊆ E.primeFactors := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime i (Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2, hE⟩
  have hp := (Finset.prod_dvd_prod_of_subset s E.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd E)
  have he : (∏ i ∈ s, i) ≤ E := Nat.le_of_dvd (Nat.pos_of_ne_zero hE) hp
  have hcard : s.card = (u.filter (fun i => ell i ∣ E)).card :=
    Finset.card_image_of_injOn (h_inj.mono (by exact_mod_cast Finset.filter_subset _ _))
  apply (Real.le_log_iff_exp_le (by exact_mod_cast Nat.pos_of_ne_zero hE)).2
  rw [←hcard, Real.exp_nat_mul]
  calc
    Real.exp L ^ s.card = ∏ _i ∈ s, Real.exp L := (Finset.prod_const _).symm
    _ ≤ ∏ i ∈ s, (i:ℝ) := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) (by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact hL i (Finset.mem_filter.mp hi).1)
    _ ≤ (E:ℝ) := by rw [← Nat.cast_prod]; exact_mod_cast he

/-- Greedy palette assignment. -/
theorem assign_of_neighbors {α : Type*} (U : Finset α) (adj : α → α → Prop)
    (hsym : ∀ i j, adj i j → adj j i) (s : Finset ℕ)
    (nb : α → Finset α) (hnb : ∀ i ∈ U, ∀ j ∈ U, adj i j → j ∈ nb i)
    (hcard : ∀ i ∈ U, (nb i).card < s.card) :
    ∃ ell : α → ℕ, (∀ i ∈ U, ell i ∈ s) ∧ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → adj i j → ell i ≠ ell j := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert a U ha IH =>
    obtain ⟨e,he,hei⟩ := IH (fun i hi j hj => hnb i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      (fun i hi => hcard i (mem_insert_of_mem hi))
    obtain ⟨p,hps,hpn⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_image_le (s := nb a) (f := e) |>.trans_lt (hcard a (mem_insert_self _ _)))
    refine ⟨Function.update e a p, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using hps
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)] using he i hi
    · intro i hi j hj hij haij
      rcases mem_insert.mp hi with rfl | hi
      · rw [Function.update_self, Function.update_of_ne hij.symm]
        exact fun heq => hpn (mem_image.mpr ⟨j, hnb _ (mem_insert_self _ _) j hj haij, heq.symm⟩)
      rcases mem_insert.mp hj with rfl | hj
      · rw [Function.update_self, Function.update_of_ne hij]
        exact fun heq => hpn (mem_image.mpr ⟨i, hnb _ (mem_insert_self _ _) i hi
          (hsym _ _ haij), heq⟩)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha), Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]
        exact hei _ hi _ hj hij haij

/-- One difference list for all exclusion neighborhoods. -/
theorem assign_of_differences {α : Type*} [AddCommGroup α]
    (U Δ : Finset α) (edges : Set (Finset α)) (palette : Finset ℕ)
    (hs : ∀ e ∈ edges, e ⊆ U) (hsmall : Δ.card < palette.card)
    (hΔ : ∀ e ∈ edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → y - x ∈ Δ) :
    ∃ ell : α → ℕ, (∀ x ∈ U, ell x ∈ palette) ∧ ∀ e ∈ edges, Set.InjOn ell (e : Set α) := by
  classical
  let adj (x y : α) := x ≠ y ∧ ∃ e ∈ edges, x ∈ e ∧ y ∈ e
  have hsym : ∀ x y, adj x y → adj y x := by
    rintro x y ⟨hxy,e,he,hx,hy⟩
    exact ⟨hxy.symm,e,he,hy,hx⟩
  let nb (x : α) := Δ.image (x+·)
  have hn x (_hx : x ∈ U) y (_hy : y ∈ U) (h : adj x y) : y ∈ nb x := by
    obtain ⟨hxy,e,he,hxe,hye⟩ := h
    exact Finset.mem_image.mpr ⟨y-x,hΔ e he x hxe y hye hxy,by abel⟩
  obtain ⟨ell,hel,hneq⟩ := assign_of_neighbors U adj hsym palette nb hn (fun x _ => Finset.card_image_le.trans_lt hsmall)
  refine ⟨ell,hel,fun e he x hx y hy h => ?_⟩
  by_contra hxy
  exact hneq x (hs e he hx) y (hs e he hy) hxy ⟨hxy,e,he,hx,hy⟩ h

end Erdos138.PrimeSupport

namespace Erdos138.PrimeSupport
/-- A universal finite list for any decoded difference word: one denominator ≤k and D small signed numerators. -/
theorem delta_box {α : Type*} {k D B : ℕ} (decode : ℕ → (Fin D → ℤ) → α) :
    ∃ Δ : Finset α, Δ.card ≤ (k+1)*(2*B+1)^D ∧ ∀ q ≤ k, ∀ v : Fin D → ℤ,
      (∀ i, |v i| ≤ B) → decode q v ∈ Δ := by
  classical
  let T := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(B:ℤ)) (B:ℤ))
  let U := (range (k+1)) ×ˢ T
  refine ⟨U.image (fun p => decode p.1 p.2), ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simp only [U, Finset.card_product, Finset.card_range, T, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    have : ((B:ℤ) + 1 - -(B:ℤ)).toNat = 2*B+1 := by omega
    rw [this]
  · intro q hq v hv
    apply Finset.mem_image.mpr
    refine ⟨(q,v), Finset.mem_product.mpr ⟨mem_range.mpr (by omega),?_⟩, rfl⟩
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (abs_le.mp (hv i)))

/-- Supply and assign label primes to a polynomial difference box. -/
theorem eventual_assign_box (D : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, ∀ {α : Type*} [AddCommGroup α] (U : Finset α) (edges : Set (Finset α))
      (decode : ℕ → (Fin D → ℤ) → α),
      (∀ e ∈ edges, e ⊆ U) →
      (∀ e ∈ edges, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
        ∃ q ≤ k, ∃ v : Fin D → ℤ, (∀ i, |v i| ≤ 2*(k:ℤ)^2) ∧ y-x = decode q v) →
      ∃ ell : α → ℕ, (∀ x ∈ U, Nat.Prime (ell x) ∧ Real.exp (a/2*k) ≤ (ell x:ℝ) ∧
          (ell x:ℝ) ≤ Real.exp (a*k)) ∧ ∀ e ∈ edges, Set.InjOn ell (e : Set α) := by
  classical
  filter_upwards [eventual_prime_palette ha (2*5^D) (2*D+1), eventually_ge_atTop 1] with k hk hk1
  obtain ⟨p,hpc,hp⟩ := hk
  intro α _ U edges decode hsub hbox
  obtain ⟨Δ,hΔ,hm⟩ := delta_box (k := k) (B := 2*k^2) decode
  have hk2 : 1 ≤ k^2 := one_le_pow₀ hk1
  have hc : (k+1)*(2*(2*k^2)+1)^D ≤ 2*5^D*k^(2*D+1) := calc
    _ ≤ (2*k)*(5*k^2)^D := by gcongr <;> omega
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  obtain ⟨ell,hein,hinj⟩ := assign_of_differences U Δ edges p hsub ((hΔ.trans hc).trans_lt hpc)
    (by intro e he x hx y hy hxy
        obtain ⟨q,hq,v,hv,hh⟩ := hbox e he x hx y hy hxy
        rw [hh]; exact hm q hq v (by simpa using hv))
  exact ⟨ell,fun x hx => hp (ell x) (hein x hx), hinj⟩
end Erdos138.PrimeSupport
