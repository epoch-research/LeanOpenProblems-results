import Mathlib

/-!
# A small-denominator inverse for a long near-constant square phase

Three close interpolation nodes cancel both the constant term and the linear term without
any modular inversion. Two widely separated points then improve the accuracy by `M²` after
lifting the tiny residual at the small multiplier. For use on a slice of the short frame.
-/

namespace Erdos773.SquarePin
open Finset

private theorem ordered_three {T : Finset ℕ} (hT : 2 < T.card) :
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x < y ∧ y < z := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  let x := T.min' hne
  let z := T.max' hne
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card (s := {x,z}) (t := T)
    (card_le_two.trans_lt hT)
  simp only [mem_insert, mem_singleton, not_or] at hy'
  exact ⟨x,T.min'_mem _, y,hy, z,T.max'_mem _,lt_of_le_of_ne (T.min'_le _ hy) (Ne.symm hy'.1),
    lt_of_le_of_ne (T.le_max' _ hy) hy'.2⟩

/-- Find three ordered nodes in one block of diameter `4*B`. -/
theorem close_three {F : Finset ℕ} {M B : ℕ} (hB : 0<B) (hM : 4*B ≤ M)
    (hF : F ⊆ Icc M (2*M)) (hcard : M ≤ B*F.card) :
    ∃ x ∈ F, ∃ y ∈ F, ∃ z ∈ F, x<y ∧ y<z ∧ z-x ≤ 4*B := by
  classical
  have hc : 3 ≤ F.card := by nlinarith only [hcard, hM, hB, Nat.zero_le (B*(F.card-2))]
  rcases eq_or_lt_of_le hM with heq | hgt
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := ordered_three hc
    have hx' := (mem_Icc.mp (hF hx)).1
    have hz' := (mem_Icc.mp (hF hz)).2
    exact ⟨x,hx,y,hy,z,hz,hxy,hyz,by omega⟩
  let b := 4*B
  let k := fun (n : ℕ) ↦ (n-M)/b
  have hb : 0 < b := by dsimp [b]; omega
  let R := range (M/b+1)
  have hm (n : ℕ) (hn : n ∈ F) : k n ∈ R := by
    have hn' := (mem_Icc.mp (hF hn)).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-M≤M)))
  obtain ⟨j, hj, hjc⟩ : ∃ j ∈ R, 2 < (F.filter (fun n ↦ k n = j)).card := by
    by_contra! h
    have hc' := card_le_mul_card_image_of_maps_to hm 2 h
    change F.card ≤ 2 * (range (M/b+1)).card at hc'
    rw [card_range] at hc'
    have h₁ := Nat.div_mul_le_self M b
    dsimp only [b] at hc' h₁
    nlinarith only [hcard, hgt, Nat.mul_le_mul_left B hc', h₁]
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz⟩ := ordered_three hjc
  obtain ⟨hx,hkx⟩ := mem_filter.mp hx
  obtain ⟨hy,_⟩ := mem_filter.mp hy
  obtain ⟨hz,hkz⟩ := mem_filter.mp hz
  refine ⟨x,hx,y,hy,z,hz,hxy,hyz,?_⟩
  have hx' := (mem_Icc.mp (hF hx)).1
  have hz' := (mem_Icc.mp (hF hz)).1
  have h₁ := Nat.mod_add_div (x-M) b
  have h₂ := Nat.mod_add_div (z-M) b
  have h₃ := Nat.mod_lt (z-M) hb
  change (x-M)/b=j at hkx
  change (z-M)/b=j at hkz
  rw [hkx] at h₁; rw [hkz] at h₂
  change z - x ≤ b
  omega

private theorem small_mult {α β e : ℝ} {x u v B : ℕ} (he : 0 ≤ e) (hu : 0 < u) (hv : 0 < v)
    (hb : u+v ≤ 4*B) {kx ky kz : ℤ} (hx : |α*(x:ℝ)^2-β-kx| ≤ e)
    (hy : |α*((x:ℝ)+u)^2-β-ky| ≤ e) (hz : |α*((x:ℝ)+u+v)^2-β-kz| ≤ e) :
    ∃ d : ℕ, 0<d ∧ d ≤ 64*B^3 ∧ ∃ k : ℤ, |(d:ℝ)*α-k| ≤ 8*B*e := by
  let d := u*v*(u+v)
  have hd : d ≤ 64*B^3 := calc
    _ ≤ (4*B)*(4*B)*(4*B) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hb
    _ = _ := by ring
  let k : ℤ := v*kx - ((u:ℤ)+v)*ky + u*kz
  refine ⟨d, Nat.mul_pos (Nat.mul_pos hu hv) (by omega), hd, k, ?_⟩
  have h1 : (d:ℝ)*α - k = v*(α*x^2-β-kx) - ((u:ℝ)+v)*(α*(x+u)^2-β-ky) + u*(α*(x+u+v)^2-β-kz) := by
    dsimp only [d,k]; push_cast; ring
  rw [h1]
  calc
    _ ≤ |v*(α*x^2-β-kx) - ((u:ℝ)+v)*(α*(x+u)^2-β-ky)| + |u*(α*(x+u+v)^2-β-kz)| := abs_add_le ..
    _ ≤ (|v*(α*x^2-β-kx)| + |((u:ℝ)+v)*(α*(x+u)^2-β-ky)|) + |u*(α*(x+u+v)^2-β-kz)| := add_le_add_left (abs_sub ..) _
    _ = v*|α*x^2-β-kx| + ((u:ℝ)+v)*|α*(x+u)^2-β-ky| + u*|α*(x+u+v)^2-β-kz| := by
      simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ u by positivity),
        abs_of_nonneg (show (0:ℝ) ≤ v by positivity), abs_of_nonneg (show (0:ℝ) ≤ (u:ℝ)+v by positivity)]
    _ ≤ v*e + ((u:ℝ)+v)*e + u*e := by gcongr
    _ ≤ _ := by
      have h' : (u:ℝ)+v ≤ 4*B := by exact_mod_cast hb
      nlinarith only [mul_le_mul_of_nonneg_right h' he]

private theorem half_lift (t : ℝ) (k : ℤ) (ht : 2*|t| ≤ 1) : |t| ≤ |t-k| := by
  by_cases hk : k=0
  · simp [hk]
  have hk₁ : 1 ≤ |(k:ℝ)| := by
    have hk₁' : 1 ≤ |k| := by rcases le_or_gt 0 k with h | h <;> simp [abs_of_nonneg,abs_of_neg,h] <;> omega
    exact_mod_cast hk₁'
  have h := abs_sub (t:ℝ) (t-k)
  rw [sub_sub_cancel] at h
  linarith

/-- Literal denominator and integer approximant. Sparse supports, including primes, are
allowed; `β` is an arbitrary common offset (not required to have small denominator). -/
theorem square_pin {F : Finset ℕ} {M B : ℕ} {α β e : ℝ} (hB : 0<B) (hM : 4*B ≤ M)
    (hF : F ⊆ Icc M (2*M)) (hcard : M ≤ B*F.card) (he : 0 ≤ e)
    (hsmall : 48*(B:ℝ)*e*M^2 ≤ 1)
    (hf : ∀ n ∈ F, ∃ k : ℤ, |α*(n:ℝ)^2-β-k| ≤ e) :
    ∃ d : ℕ, 0<d ∧ d ≤ 64*B^3 ∧ ∃ k : ℤ, |(d:ℝ)*α-k| *(M:ℝ)^2 ≤ 128*(B:ℝ)^4*e := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hspan⟩ := close_three hB hM hF hcard
  let u := y-x
  let v := z-y
  have hyu : y=x+u := by dsimp [u]; omega
  have hzu : z=x+u+v := by dsimp [u,v]; omega
  obtain ⟨kx,h1⟩ := hf x hx
  obtain ⟨ky,h2⟩ := hf y hy
  obtain ⟨kz,h3⟩ := hf z hz
  rw [hyu,Nat.cast_add] at h2; rw [hzu,Nat.cast_add,Nat.cast_add] at h3
  have huv : u+v≤4*B := by dsimp [u,v]; omega
  obtain ⟨d,hd,hdB,k,hk⟩ := small_mult he (show 0<u by dsimp [u];omega) (show 0<v by dsimp [v];omega) huv h1 h2 h3
  refine ⟨d,hd,hdB,k,?_⟩
  let hne : F.Nonempty := ⟨x,hx⟩
  let lo := F.min' hne
  let hi := F.max' hne
  have hlo : lo ∈ F := F.min'_mem hne
  have hhi : hi ∈ F := F.max'_mem hne
  have hlo' := mem_Icc.mp (hF hlo); have hhi' := mem_Icc.mp (hF hhi)
  have hboth : lo ≤ hi := F.min'_le _ hhi
  have hc := Finset.card_le_card (s:=F) (t:=Icc lo hi) (fun n hn ↦ mem_Icc.mpr ⟨F.min'_le _ hn,F.le_max' _ hn⟩)
  rw [Nat.card_Icc] at hc
  have hc' : (F.card:ℝ) ≤ (hi:ℝ) - lo + 1 := by
    have : F.card + lo ≤ hi + 1 := by omega
    have h : (F.card:ℝ)+lo ≤ hi+1 := by exact_mod_cast this
    linarith
  have hfar : (M:ℝ) ≤ 2*B*((hi:ℝ)-lo) := by
    have hb : (M:ℝ) ≤ (B:ℝ)*F.card := by exact_mod_cast hcard
    have hu' : 4*(B:ℝ) ≤ M := by exact_mod_cast hM
    nlinarith only [hb, hu', mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg B)]
  let delta : ℤ := (hi:ℤ)^2-(lo:ℤ)^2
  have hdelta : (delta:ℝ) = ((hi:ℝ)-lo)*(hi+lo) := by dsimp [delta]; push_cast; ring
  have hl0 : (M:ℝ) ≤ lo := by exact_mod_cast hlo'.1
  have hh0 : (M:ℝ) ≤ hi := by exact_mod_cast hhi'.1
  have hl1 : (lo:ℝ) ≤ 2*M := by exact_mod_cast hlo'.2
  have hh1 : (hi:ℝ) ≤ 2*M := by exact_mod_cast hhi'.2
  have hdiff : 0 ≤ (hi:ℝ)-lo := by exact_mod_cast (sub_nonneg.mpr (by exact_mod_cast hboth : (lo:ℝ)≤hi))
  have hdlo : (M:ℝ)^2 ≤ B*delta := by
    rw [hdelta]
    have h := mul_le_mul_of_nonneg_left (show 2*(M:ℝ) ≤ hi+lo by linarith) (mul_nonneg (Nat.cast_nonneg B) hdiff)
    nlinarith only [h, mul_le_mul_of_nonneg_right hfar (Nat.cast_nonneg M)]
  have hdhi : (delta:ℝ) ≤ 3*M^2 := by
    rw [hdelta]
    nlinarith only [mul_le_mul hh1 hh1 (Nat.cast_nonneg hi) (by positivity : 0 ≤ 2*(M:ℝ)),
      mul_le_mul hl0 hl0 (Nat.cast_nonneg M) (Nat.cast_nonneg lo)]
  have hd0 : (0:ℝ)≤delta := by rw [hdelta]; positivity
  obtain ⟨a,ha⟩ := hf hi hhi
  obtain ⟨b,hb⟩ := hf lo hlo
  let E := d*α-(k:ℝ)
  have hco : 2*|delta*E| ≤ (1:ℝ) := by
    rw [abs_mul,abs_of_nonneg hd0]
    have h := mul_le_mul hdhi hk (abs_nonneg _) (by positivity : 0 ≤ 3*(M:ℝ)^2)
    dsimp only [E]; nlinarith only [h,hsmall]
  have h2 : |(delta:ℝ)*α - ((a:ℝ)-b)| ≤ 2*e := by
    calc
      _ = |(α*(hi:ℝ)^2-β-a)-(α*(lo:ℝ)^2-β-b)| := by rw [hdelta]; congr 1; ring
      _ ≤ _ := (abs_sub ..).trans (by linarith only [ha,hb])
  have hsharp : |delta * E| ≤ (d:ℝ)*(2*e) := calc
    _ ≤ |delta * E - (((d:ℤ)*(a-b)-delta*k : ℤ):ℝ)| := half_lift _ _ hco
    _ = |(d:ℝ)*((delta:ℝ)*α - (a-b))| := by
      congr 1; dsimp [E]; push_cast; ring
    _ = (d:ℝ)*|(delta:ℝ)*α - (a-b)| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ (d:ℝ) by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d)
  change |E| * (M:ℝ)^2 ≤ _
  calc _ ≤ |E| *(B*delta) := mul_le_mul_of_nonneg_left hdlo (abs_nonneg _)
       _ = B*|delta*E| := by rw [abs_mul,abs_of_nonneg hd0]; ring
       _ ≤ B*((d:ℝ)*(2*e)) := mul_le_mul_of_nonneg_left hsharp (Nat.cast_nonneg B)
       _ ≤ _ := by
        have hdB' : (d:ℝ) ≤ 64*(B:ℝ)^3 := by exact_mod_cast hdB
        nlinarith only [mul_le_mul_of_nonneg_right hdB' (show 0 ≤ (B:ℝ)*e by positivity)]

end Erdos773.SquarePin
