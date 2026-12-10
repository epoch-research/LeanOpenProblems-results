import Mathlib

/-! # Small-error quadratic returns

All bounds are finite and explicit. Three nearby hits give an integral second difference;
two distant hit values then sharpen its error without wrapping modulo one.
-/
namespace E773.SqReturns
open Finset

/-- Three hits in a block of width `4*K`, in increasing order. -/
private lemma close_three {K Y : ℕ} {S : Finset ℤ} (hK : 1 ≤ K)
    (hY : 8*K ≤ Y) (hd : Y ≤ K*S.card)
    (hbox : ∀ m ∈ S, 0 ≤ m ∧ m ≤ (Y : ℤ)) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ k-i ≤ 4*(K : ℤ) := by
  let w := 4*K
  have hw : 0 < w := by dsimp [w]; omega
  let f : ℤ → ℕ := fun m => m.toNat / w
  have hmap : ∀ m ∈ S, f m ∈ range (Y/w + 1) := by
    intro m hm
    have hb := hbox m hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show m.toNat ≤ Y by omega)))
  have hn : (range (Y/w + 1)).card * 2 < S.card := by
    rw [card_range]
    by_contra! h
    have h' := Nat.mul_le_mul_left K h
    have hfl := Nat.div_mul_le_self Y (4*K)
    dsimp [w] at h'
    nlinarith only [hd, h', hfl, hY, hK]
  obtain ⟨v, _, hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hn
  let T := S.filter (fun m => f m = v)
  change 2 < T.card at hc
  let e := T.orderIsoOfFin rfl
  let a : Fin T.card := ⟨0, by omega⟩
  let b : Fin T.card := ⟨1, by omega⟩
  let c : Fin T.card := ⟨2, hc⟩
  have hT (m : ℤ) (hm : m ∈ T) :
      m ∈ S ∧ v*w ≤ m.toNat ∧ m.toNat < v*w+w := by
    obtain ⟨hS, hf⟩ := mem_filter.mp hm
    refine ⟨hS, ?_⟩
    rw [← hf]
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hw⟩
  obtain ⟨ha, ha₁, _⟩ := hT _ (e a).property
  obtain ⟨hb, _, _⟩ := hT _ (e b).property
  obtain ⟨hc', _, hc₁⟩ := hT _ (e c).property
  refine ⟨e a, ha, e b, hb, e c, hc', e.strictMono (show a < b by change (0:ℕ) < 1; decide),
    e.strictMono (show b < c by change (1:ℕ) < 2; decide), ?_⟩
  have ha₀ := (hbox _ ha).1
  have hc₀ := (hbox _ hc').1
  dsimp only [w] at ha₁ hc₁
  omega

/-- The weighted second difference kills the shift and the linear term. -/
private lemma coarse {K : ℕ} {i j k r A B C : ℤ} {α b z : ℝ}
    (hij : i < j) (hjk : j < k) (hki : k-i ≤ 4*(K : ℤ))
    (hz : 0 ≤ z)
    (hi : |α*(i : ℝ)*((i : ℝ)-r)+b-A| ≤ z)
    (hj : |α*(j : ℝ)*((j : ℝ)-r)+b-B| ≤ z)
    (hk : |α*(k : ℝ)*((k : ℝ)-r)+b-C| ≤ z) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 64*K^3 ∧ ∃ a : ℤ, |(q : ℝ)*α-a| ≤ 8*(K : ℝ)*z := by
  let Q : ℤ := (j-i)*(k-j)*(k-i)
  let a : ℤ := (k-j)*A - (k-i)*B + (j-i)*C
  have hp : 0 < Q := by
    dsimp [Q]
    exact mul_pos (mul_pos (sub_pos.mpr hij) (sub_pos.mpr hjk)) (sub_pos.mpr (hij.trans hjk))
  have hQ : Q ≤ 64*(K : ℤ)^3 := calc
    Q ≤ (4*(K : ℤ))*(4*K)*(4*K) := by dsimp [Q]; gcongr <;> omega
    _ = _ := by ring
  refine ⟨Q.toNat, by omega, ?_, a, ?_⟩
  · zify
    simpa [Int.toNat_of_nonneg hp.le] using hQ
  have hcast : (Q.toNat : ℝ) = (Q : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  let F (x : ℤ) (y : ℤ) : ℝ := α*(x : ℝ)*((x : ℝ)-r)+b-y
  have he : (Q : ℝ)*α-(a : ℝ) =
      ((k : ℝ)-j)*F i A - ((k : ℝ)-i)*F j B + ((j : ℝ)-i)*F k C := by
    dsimp [Q,a,F]; push_cast; ring
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij.le
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk.le
  have hki' : (k : ℝ)-i ≤ 4*(K : ℝ) := by exact_mod_cast hki
  rw [hcast, he]
  calc
    _ ≤ (|((k : ℝ)-j)*F i A| + |((k : ℝ)-i)*F j B|) + |((j : ℝ)-i)*F k C| :=
      (abs_add_le ..).trans (add_le_add_left (abs_sub ..) _)
    _ ≤ (((k : ℝ)-j)*z + ((k : ℝ)-i)*z) + ((j : ℝ)-i)*z := by
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr hjk'),
        abs_of_nonneg (sub_nonneg.mpr (hij'.trans hjk')), abs_of_nonneg (sub_nonneg.mpr hij')]
      gcongr; linarith
    _ = (2*((k : ℝ)-i))*z := by ring
    _ ≤ 8*(K : ℝ)*z := mul_le_mul_of_nonneg_right (by linarith only [hki']) hz

/-- Extreme hit values have difference at least `Y²/(4*K²)` on the rising branch. -/
private lemma endpoints {K Y : ℕ} {S : Finset ℤ} {r : ℤ} (hK : 1 ≤ K)
    (hY : 8*K ≤ Y) (hd : Y ≤ K*S.card)
    (hbox : ∀ m ∈ S, 0 ≤ m ∧ m ≤ (Y : ℤ))
    (hshift : ∀ m ∈ S, 0 ≤ m-r ∧ m-r ≤ (Y : ℤ)) :
    ∃ l ∈ S, ∃ h ∈ S, (Y : ℝ)^2 ≤ 4*(K : ℝ)^2*((h : ℝ)*(h-r)-(l : ℝ)*(l-r)) ∧
      (h : ℝ)*(h-r)-(l : ℝ)*(l-r) ≤ (Y : ℝ)^2 ∧ 0 ≤ (h : ℝ)*(h-r)-(l : ℝ)*(l-r) := by
  have hc : 2 ≤ S.card := by
    by_contra! hn
    have := Nat.mul_le_mul_left K (show S.card ≤ 1 by omega)
    simp only [mul_one] at this
    omega
  have hn : S.Nonempty := card_pos.mp (by omega)
  let l := S.min' hn
  let h := S.max' hn
  have hl : l ∈ S := S.min'_mem hn
  have hh : h ∈ S := S.max'_mem hn
  have hlh : l ≤ h := S.min'_le _ hh
  have hsub : S ⊆ Icc l h := fun x hx => mem_Icc.mpr ⟨S.min'_le _ hx, S.le_max' _ hx⟩
  have hc' := card_le_card hsub
  rw [Int.card_Icc] at hc'
  have hsep : (S.card : ℝ) ≤ 2*((h : ℝ)-l) := by
    exact_mod_cast (show (S.card : ℤ) ≤ 2*(h-l) by omega)
  have hd' : (Y : ℝ) ≤ (K : ℝ)*S.card := by exact_mod_cast hd
  have hgap : (Y : ℝ) ≤ 2*(K : ℝ)*((h : ℝ)-l) := calc
    _ ≤ (K : ℝ)*S.card := hd'
    _ ≤ (K : ℝ)*(2*((h : ℝ)-l)) := mul_le_mul_of_nonneg_left hsep (by positivity)
    _ = _ := by ring
  have hquad := pow_le_pow_left₀ (show (0 : ℝ) ≤ Y by positivity) hgap 2
  have h₁ : (0 : ℝ) ≤ l := by exact_mod_cast (hbox l hl).1
  have h₂ : (0 : ℝ) ≤ (l : ℝ)-r := by exact_mod_cast (hshift l hl).1
  have h₃ : (h : ℝ) ≤ Y := by exact_mod_cast (hbox h hh).2
  have h₄ : (h : ℝ)-r ≤ Y := by exact_mod_cast (hshift h hh).2
  have h₅ : (0 : ℝ) ≤ (h : ℝ)-r := by exact_mod_cast (hshift h hh).1
  have hlh' : (l : ℝ) ≤ h := by exact_mod_cast hlh
  have hmono : ((h : ℝ)-l)^2 ≤ (h : ℝ)*(h-r)-(l : ℝ)*(l-r) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlh') (add_nonneg h₁ h₂)]
  refine ⟨l, hl, h, hh, ?_, ?_, (sq_nonneg _).trans hmono⟩
  · calc
      (Y : ℝ)^2 ≤ (2*(K : ℝ)*((h : ℝ)-l))^2 := hquad
      _ = 4*(K : ℝ)^2*((h : ℝ)-l)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  · have hv := mul_le_mul h₃ h₄ h₅ (show 0 ≤ (Y : ℝ) by positivity)
    nlinarith only [hv, mul_nonneg h₁ h₂]

private lemma unwrap {t e : ℝ} {n : ℤ} (ht : |t| ≤ 1/4)
    (hn : |t-(n : ℝ)| ≤ e) (he : e ≤ 1/4) : |t| ≤ e := by
  have hi : |(n : ℝ)| ≤ |t|+|t-(n : ℝ)| := calc
    _ = |t-(t-(n : ℝ))| := by ring_nf
    _ ≤ _ := abs_sub ..
  have hlt : |(n : ℝ)| < 1 := by linarith
  have hlt' : |n| < (1 : ℤ) := by exact_mod_cast hlt
  have hn₀ : n = 0 := by rw [abs_lt] at hlt'; omega
  simpa [hn₀] using hn

/-- Sharpen a coarse approximation using a non-wrapping, large integral difference. -/
private lemma sharpen {K Y q : ℕ} {α z : ℝ} {a d B : ℤ}
    (hK : 1 ≤ K) (hY : 1 ≤ Y) (hz : 0 ≤ z)
    (hsmall : 1024*(K : ℝ)^3*z*(Y : ℝ)^2 ≤ 1)
    (hq : q ≤ 64*K^3) (ha : |(q : ℝ)*α-a| ≤ 8*(K : ℝ)*z)
    (hdlo : (Y : ℝ)^2 ≤ 4*(K : ℝ)^2*(d : ℝ))
    (hdhi : (d : ℝ) ≤ (Y : ℝ)^2) (hd₀ : (0 : ℝ) ≤ d)
    (herr : |α*(d : ℝ)-(B : ℝ)| ≤ 2*z) :
    |(q : ℝ)*α-(a : ℝ)| ≤ 512*(K : ℝ)^5*z/(Y : ℝ)^2 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hY' : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hq' : (q : ℝ) ≤ 64*(K : ℝ)^3 := by exact_mod_cast hq
  have hk3 : (K : ℝ) ≤ (K : ℝ)^3 := le_self_pow₀ hK' (by decide)
  have hy2 : (1 : ℝ) ≤ (Y : ℝ)^2 := one_le_pow₀ hY'
  have hs₁ : 1024*(K : ℝ)*z*(Y : ℝ)^2 ≤ 1 := calc
    _ ≤ 1024*(K : ℝ)^3*z*(Y : ℝ)^2 := by gcongr
    _ ≤ 1 := hsmall
  have hs₂ : 1024*(K : ℝ)^3*z ≤ 1 := calc
    _ = 1024*(K : ℝ)^3*z*1 := (mul_one _).symm
    _ ≤ 1024*(K : ℝ)^3*z*(Y : ℝ)^2 := by gcongr
    _ ≤ 1 := hsmall
  let δ := (q : ℝ)*α-(a : ℝ)
  let n : ℤ := (q : ℤ)*B-a*d
  have hres : |δ*(d : ℝ)-(n : ℝ)| ≤ 2*(q : ℝ)*z := calc
    _ = |(q : ℝ)*(α*(d : ℝ)-(B : ℝ))| := by dsimp [δ,n]; push_cast; congr 1; ring
    _ = (q : ℝ)*|α*(d : ℝ)-(B : ℝ)| := by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg q)]
    _ ≤ (q : ℝ)*(2*z) := mul_le_mul_of_nonneg_left herr (by positivity)
    _ = _ := by ring
  have hscaled : |δ*(d : ℝ)| ≤ 1/4 := calc
    _ = |δ| *(d : ℝ) := by rw [abs_mul, abs_of_nonneg hd₀]
    _ ≤ 8*(K : ℝ)*z*(Y : ℝ)^2 := mul_le_mul ha hdhi hd₀ (by positivity)
    _ ≤ _ := by linarith only [hs₁]
  have herror : 2*(q : ℝ)*z ≤ 1/4 := calc
    _ ≤ 2*(64*(K : ℝ)^3)*z := by gcongr
    _ ≤ _ := by linarith only [hs₂]
  have hout := unwrap hscaled hres herror
  rw [abs_mul,abs_of_nonneg hd₀] at hout
  change |δ| ≤ _
  apply (le_div_iff₀ (sq_pos_of_pos (by linarith : (0 : ℝ) < Y))).2
  calc
    _ ≤ |δ| *(4*(K : ℝ)^2*(d : ℝ)) := mul_le_mul_of_nonneg_left hdlo (abs_nonneg _)
    _ = 4*(K : ℝ)^2*(|δ| *(d : ℝ)) := by ring
    _ ≤ 4*(K : ℝ)^2*(2*(q : ℝ)*z) := mul_le_mul_of_nonneg_left hout (by positivity)
    _ ≤ 4*(K : ℝ)^2*(2*(64*(K : ℝ)^3)*z) := by gcongr
    _ = _ := by ring

/-- Quantitative return for `m(m-r)` on dense integer hits.  No separate bound on `r` is
needed: both factors are assumed to lie in `[0,Y]` on the hit set. -/
theorem quadratic_returns {K Y : ℕ} {S : Finset ℤ} {r : ℤ} {α b z : ℝ}
    (hK : 1 ≤ K) (hY : 8*K ≤ Y) (hd : Y ≤ K*S.card)
    (hbox : ∀ m ∈ S, 0 ≤ m ∧ m ≤ (Y : ℤ))
    (hshift : ∀ m ∈ S, 0 ≤ m-r ∧ m-r ≤ (Y : ℤ))
    (hz : 0 ≤ z) (hsmall : 1024*(K : ℝ)^3*z*(Y : ℝ)^2 ≤ 1)
    (hhit : ∀ m ∈ S, ∃ j : ℤ, |α*(m : ℝ)*((m : ℝ)-(r : ℝ))+b-(j : ℝ)| ≤ z) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 64*K^3 ∧ ∃ a : ℤ,
      |(q : ℝ)*α-(a : ℝ)| ≤ 512*(K : ℝ)^5*z/(Y : ℝ)^2 := by
  obtain ⟨i, hi, j, hj, k, hk, hij, hjk, hki⟩ := close_three hK hY hd hbox
  obtain ⟨I, hI⟩ := hhit i hi
  obtain ⟨J, hJ⟩ := hhit j hj
  obtain ⟨H, hH⟩ := hhit k hk
  obtain ⟨q, hq₁, hq₂, a, ha⟩ := coarse hij hjk hki hz hI hJ hH
  obtain ⟨l, hl, h, hh, hdlo, hdhi, hd₀⟩ := endpoints hK hY hd hbox hshift
  obtain ⟨B, hB⟩ := hhit h hh
  obtain ⟨C, hC⟩ := hhit l hl
  let d : ℤ := h*(h-r)-l*(l-r)
  have hD : (d : ℝ) = (h : ℝ)*(h-r)-(l : ℝ)*(l-r) := by dsimp [d]; push_cast; rfl
  have herr : |α*(d : ℝ)-((B-C : ℤ) : ℝ)| ≤ 2*z := calc
    _ = |(α*(h : ℝ)*((h : ℝ)-r)+b-B) - (α*(l : ℝ)*((l : ℝ)-r)+b-C)| := by
      rw [hD]; push_cast; congr 1; ring
    _ ≤ |α*(h : ℝ)*((h : ℝ)-r)+b-B| + |α*(l : ℝ)*((l : ℝ)-r)+b-C| := abs_sub ..
    _ ≤ _ := by linarith only [hB,hC]
  refine ⟨q, hq₁, hq₂, a, sharpen hK (by omega) hz hsmall hq₂ ha ?_ ?_ ?_ herr⟩ <;> rwa [hD]

/-- Shifted-square version: the common constant `c` (for example, `m*²`) is unrestricted. -/
theorem square_shift_returns {K Y : ℕ} {S : Finset ℤ} {α b c z : ℝ}
    (hK : 1 ≤ K) (hY : 8*K ≤ Y) (hd : Y ≤ K*S.card)
    (hbox : ∀ m ∈ S, 0 ≤ m ∧ m ≤ (Y : ℤ))
    (hz : 0 ≤ z) (hsmall : 1024*(K : ℝ)^3*z*(Y : ℝ)^2 ≤ 1)
    (hhit : ∀ m ∈ S, ∃ j : ℤ, |α*((m : ℝ)^2-c)+b-(j : ℝ)| ≤ z) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 64*K^3 ∧ ∃ a : ℤ,
      |(q : ℝ)*α-(a : ℝ)| ≤ 512*(K : ℝ)^5*z/(Y : ℝ)^2 := by
  apply quadratic_returns (r := 0) (b := b-α*c) hK hY hd hbox (by simpa using hbox) hz hsmall
  intro m hm
  obtain ⟨j, hj⟩ := hhit m hm
  refine ⟨j, ?_⟩
  convert hj using 1; push_cast; ring_nf

/-- Reciprocal-row callback with selectable denominator budget `D` and error budget `A`. -/
theorem reciprocal_callback {K Y L D : ℕ} {M : Finset ℤ} {A V : ℝ}
    (hK : 1 ≤ K) (hY : 8*K ≤ Y) (hL : Y ≤ K*L)
    (hM : ∀ m ∈ M, 0 ≤ m ∧ m ≤ (Y : ℤ))
    (hV : 0 ≤ V) (hsmall : 1024*(K : ℝ)^3*V*(Y : ℝ)^2 ≤ 1)
    (hD : 64*K^3 ≤ D) (hA : 512*(K : ℝ)^5*V/(Y : ℝ)^2 ≤ A) :
    ∀ (r : ℤ) (α c : ℝ) (S : Finset ℤ), S ⊆ M → (∀ m ∈ S, m-r ∈ M) → L ≤ S.card →
      (∀ m ∈ S, ∃ j : ℤ, |α*(m : ℝ)*((m-r : ℤ) : ℝ)-c-(j : ℝ)| ≤ V) →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ D ∧ ∃ a : ℤ, |(q : ℝ)*α-(a : ℝ)| ≤ A := by
  intro r α c S hS hshift hc hhit
  obtain ⟨q,hq₁,hq₂,a,ha⟩ := quadratic_returns (r := r) (α := α) (b := -c)
    hK hY (hL.trans (Nat.mul_le_mul_left K hc)) (fun m hm => hM m (hS hm))
    (fun m hm => hM (m-r) (hshift m hm)) hV hsmall (by simpa [sub_eq_add_neg] using hhit)
  exact ⟨q,hq₁,hq₂.trans hD,a,ha.trans hA⟩

end E773.SqReturns
