import Submission.E773.ReciprocalRows

/-!
# Producing the lists of Wigner peaks used by reciprocal rows

On a good physical gap the squared energy of the unary increment is bounded.
Exact Parseval on an oversampling grid, followed by rounding, then supplies
an actual list. No count of all possible phases or assumption of a canonical
peak location is made.
-/
noncomputable section
namespace E773.ReciprocalRowsGrid
open Finset E773.Reciprocal E773.ReciprocalRows
open scoped ComplexConjugate

private lemma e_int (k : ℤ) : E773.e k = 1 := by
  unfold E773.e; convert Complex.exp_int_mul_two_pi_mul_I k using 2; push_cast; ring

private lemma e_norm (x : ℝ) : ‖E773.e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma e_sum (x y : ℝ) : E773.e (x+y) = E773.e x * E773.e y := by
  unfold E773.e; rw [←Complex.exp_add]; congr 1; push_cast; ring

private lemma e_neg (x : ℝ) : conj (E773.e x) = E773.e (-x) := by
  unfold E773.e; rw [←Complex.exp_conj]; congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]; push_cast; ring

private lemma e_nat_mul (t : ℝ) (k : ℕ) : E773.e ((k:ℝ)*t) = E773.e t ^ k := by
  unfold E773.e; rw [←Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma int_of_e_eq_one {t : ℝ} (h : E773.e t = 1) : ∃ k : ℤ, t = (k:ℝ) := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp h
  use k
  have he : ((t:ℂ)-(k:ℂ))*(2*(Real.pi:ℂ)*Complex.I) = 0 := by
    push_cast at hk; linear_combination hk
  have hn : 2*(Real.pi:ℂ)*Complex.I ≠ 0 := by simp [Real.pi_ne_zero]
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hn)

private lemma grid_delta {P : ℕ} (hP : 0<P) (a : ℤ) (ha : |a| < (P:ℤ)) :
    ∑ k ∈ range P, E773.e ((k:ℝ)/P*a) = if a=0 then (P:ℂ) else 0 := by
  by_cases h : a = 0
  · subst a; simp [E773.e]
  rw [if_neg h]
  let t : ℝ := (a:ℝ)/P
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hpow (k : ℕ) : E773.e ((k:ℝ)/P*a) = (E773.e t)^k := by
    rw [←e_nat_mul]; dsimp [t]; congr 1; ring
  simp_rw [hpow]
  have hPone : E773.e t ^ P = 1 := by
    rw [← e_nat_mul, show (P:ℝ)*t = a by dsimp [t]; field_simp]; exact e_int _
  have hone : E773.e t ≠ 1 := by
    intro he; obtain ⟨j,hj⟩ := int_of_e_eq_one he
    have haj : a = j*(P:ℤ) := by exact_mod_cast (div_eq_iff hp.ne').mp hj
    have hja : 1 ≤ |j| := by
      have hjn : j ≠ 0 := by rintro rfl; simp_all
      have := abs_pos.mpr hjn; omega
    rw [haj,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at ha
    nlinarith [Int.natCast_nonneg P]
  have hg := geom_sum_mul (E773.e t) P
  rw [hPone,sub_self] at hg
  exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hone)

/-- Alias-free real-frequency DFT Parseval on a sparse subset of an integer
interval of diameter `< P`. No complex normalization conventions hidden. -/
theorem grid_parseval {P : ℕ} (hP : 0<P) (B : Finset ℤ) (g : ℤ → ℂ)
    (hgap : ∀ z ∈ B, ∀ w ∈ B, |w-z| < (P:ℤ)) :
    ∑ k ∈ range P, ‖∑ z ∈ B, g z * E773.e ((k:ℝ)/P*z)‖^2 = (P:ℝ) * ∑ z ∈ B, ‖g z‖^2 := by
  let f (k : ℕ) (z : ℤ) := g z * E773.e ((k:ℝ)/P*z)
  have hterm (k : ℕ) (z w : ℤ) : conj (f k z) * f k w =
      (conj (g z) * g w) * E773.e ((k:ℝ)/P*((w-z:ℤ):ℝ)) := by
    dsimp [f]; rw [map_mul,e_neg,Int.cast_sub,mul_sub,sub_eq_add_neg,e_sum]; ring
  have hswap (z w : ℤ) (hz : z ∈ B) (hw : w ∈ B) :
      (∑ k ∈ range P, (conj (g z)*g w)*E773.e ((k:ℝ)/P*((w-z:ℤ):ℝ))) =
      if w=z then (P:ℂ)*conj (g z)*g z else 0 := by
    rw [←mul_sum,grid_delta hP _ (hgap _ hz _ hw)]
    by_cases hc : w=z
    · subst w; simp; ring
    · simp [hc,sub_ne_zero.mpr hc]
  apply Complex.ofReal_injective
  change (↑(∑ k ∈ range P, ‖∑ z ∈ B, f k z‖^2):ℂ) = _
  push_cast
  simp_rw [←Complex.conj_mul',map_sum,Finset.sum_mul,Finset.mul_sum,hterm]
  calc
    _ = ∑ z ∈ B, ∑ w ∈ B, ∑ k ∈ range P, (conj (g z)*g w)*E773.e ((k:ℝ)/P*((w-z:ℤ):ℝ)) := by
      rw [sum_comm]; apply sum_congr rfl; intro z _; rw [sum_comm]
    _ = ∑ z ∈ B, ∑ w ∈ B, if w=z then (P:ℂ)*conj (g z)*g z else 0 :=
      sum_congr rfl fun z hz => sum_congr rfl fun w hw => hswap z w hz hw
    _ = _ := by
      apply sum_congr rfl; intro z hz; simp [hz,mul_assoc]

/-- The unary increment and its normalized squared ℓ² mass at a physical gap. -/
def increment (a : E773.Wave) (h z : ℤ) : ℂ := a (z+h) * conj (a z)

def incEnergy (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (h : ℤ) : ℝ :=
  (∑ z ∈ B, ‖increment a h z‖^2) / N

/-- Discrete frequency Parseval in the same normalization as `wigner`. -/
theorem wigner_grid_energy {P : ℕ} (hP : 0<P) (B : Finset ℤ) (N : ℝ) (hN : 0 < N)
    (a : E773.Wave) (h : ℤ) (hgap : ∀ z ∈ B, ∀ w ∈ B, |w-z| < (P:ℤ)) :
    ∑ k ∈ range P, ‖wigner B N a h ((k:ℝ)/P)‖^2 = ((P:ℝ)/N) * incEnergy B N a h := by
  simp only [wigner,norm_div,Complex.norm_of_nonneg hN.le,div_pow,←sum_div]
  rw [grid_parseval hP B (fun z => a (z+h)*conj (a z)) hgap]
  unfold incEnergy increment; ring

private lemma e_diff_le (s t : ℝ) : ‖E773.e s - E773.e t‖ ≤ 2*Real.pi*|s-t| := by
  rw [show E773.e s - E773.e t = (E773.e (s-t)-1)*E773.e t by rw [sub_mul,←e_sum,sub_add_cancel,one_mul]]
  rw [norm_mul,e_norm,mul_one]
  have hh := Real.norm_exp_I_mul_ofReal_sub_one_le (x:=2*Real.pi*(s-t))
  rw [mul_comm Complex.I,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] at hh
  exact hh

private lemma grid_round {P : ℕ} (hP : 0 < P) (s : ℝ) :
    ∃ k ∈ range P, AlmostInt (1/(P:ℝ)) (s-(k:ℝ)/P) := by
  let n := ⌊s⌋
  let t := s-(n:ℝ)
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.floor_le _)
  have hlt : t < 1 := Int.fract_lt_one _
  let k := ⌊t*(P:ℝ)⌋₊
  have hk : k < P := (Nat.floor_lt (mul_nonneg ht hp.le)).mpr (by nlinarith [mul_pos (sub_pos.mpr hlt) hp])
  have hk' : (k:ℝ) ≤ t*P := Nat.floor_le (mul_nonneg ht hp.le)
  have h₁ : (k:ℝ)/P ≤ t := (div_le_iff₀ hp).mpr hk'
  have h₂ := Nat.lt_floor_add_one (t*(P:ℝ))
  refine ⟨k,mem_range.mpr hk,n,?_⟩
  rw [show s-(k:ℝ)/P-n = t-(k:ℝ)/P by dsimp [t]; ring,
    abs_of_nonneg (sub_nonneg.mpr h₁),le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  change t*(P:ℝ) < (k:ℝ)+1 at h₂
  linarith

/-- Frequency modulus using the increment's honest ℓ¹ mass, valid modulo 1. -/
theorem wigner_modulus (B : Finset ℤ) (N Z : ℝ) (a : E773.Wave) (h : ℤ)
    {s t ε : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hbox : ∀ z ∈ B, |(z:ℝ)| ≤ Z)
    (hst : AlmostInt ε (s-t)) :
    ‖wigner B N a h s - wigner B N a h t‖ ≤
      (2*Real.pi*Z)*ε*((∑ z ∈ B, ‖increment a h z‖)/N) := by
  obtain ⟨n,hn⟩ := hst
  let u := t+(n:ℝ)
  have hu : wigner B N a h u = wigner B N a h t := by
    simp only [wigner,u,add_mul,e_sum,←Int.cast_mul,e_int,mul_one]
  have hsu : |s-u| ≤ ε := by simpa [u,sub_sub] using hn
  rw [←hu]
  calc
    _ = ‖∑ z ∈ B, increment a h z * (E773.e (s*z)-E773.e (u*z))‖ / N := by
      simp only [wigner,←sub_div,norm_div,Complex.norm_of_nonneg hN.le,←sum_sub_distrib,increment,mul_sub]
    _ ≤ (∑ z ∈ B, ‖increment a h z‖ * ((2*Real.pi*Z)*ε)) / N := by
      apply div_le_div_of_nonneg_right _ hN.le
      apply (norm_sum_le ..).trans; apply sum_le_sum; intro z hz
      rw [norm_mul]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        _ ≤ 2*Real.pi*|s*z-u*z| := e_diff_le ..
        _ = (2*Real.pi)*|(z:ℝ)| * |s-u| := by rw [←sub_mul,abs_mul]; ring
        _ ≤ _ := by gcongr; exact hbox z hz
    _ = _ := by rw [←sum_mul]; ring

/-- A concrete finite list for one good gap. Use `Z=N`, `|B|≤3N` and
`P` an integer of order `N*(3+G)/τ` (and `P>2N`) to get list size
`O((3+G)*G/τ³)` at resolution *finer* than `1/N`. -/
theorem strong_frequency_cover {P : ℕ} (hP : 0<P) (B : Finset ℤ) (N Z : ℝ)
    (a : E773.Wave) (h : ℤ) {G τ : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hτ : 0 < τ)
    (hgap : ∀ z ∈ B, ∀ w ∈ B, |w-z| < (P:ℤ)) (hbox : ∀ z ∈ B, |(z:ℝ)| ≤ Z)
    (hen : incEnergy B N a h ≤ G)
    (hresolution : (2*Real.pi*Z)*(1/(P:ℝ))*((B.card:ℝ)/N+G) ≤ τ/2) :
    ∃ L : Finset ℝ, (L.card:ℝ)*τ^2 ≤ 4*((P:ℝ)/N)*G ∧
      ∀ s : ℝ, τ ≤ ‖wigner B N a h s‖ → ∃ c ∈ L, AlmostInt (1/(P:ℝ)) (s-c) := by
  classical
  let I : Finset ℕ := (range P).filter fun (k : ℕ) => τ/2 ≤ ‖wigner B N a h ((k:ℝ)/P)‖
  let L := I.image fun (k : ℕ) => (k:ℝ)/P
  have hsum : (I.card:ℝ)*(τ/2)^2 ≤ ((P:ℝ)/N)*G := by
    calc
      _ = ∑ _k ∈ I, (τ/2)^2 := by simp
      _ ≤ ∑ k ∈ I, ‖wigner B N a h ((k:ℝ)/P)‖^2 := by
        apply sum_le_sum; intro k hk
        exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 _
      _ ≤ ∑ k ∈ range P, ‖wigner B N a h ((k:ℝ)/P)‖^2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
      _ = ((P:ℝ)/N)*incEnergy B N a h := wigner_grid_energy hP B N hN a h hgap
      _ ≤ _ := by gcongr
  have hcard : L.card ≤ I.card := card_image_le
  refine ⟨L,?_,?_⟩
  · calc
      _ ≤ (I.card:ℝ)*τ^2 := by gcongr
      _ ≤ _ := by linarith
  intro s hs
  obtain ⟨k,hk,hd⟩ := grid_round hP s
  refine ⟨(k:ℝ)/P,mem_image_of_mem _ (mem_filter.mpr ⟨hk,?_⟩),hd⟩
  have h1 : (∑ z ∈ B, ‖increment a h z‖)/N ≤ (B.card:ℝ)/N + G := by
    calc
      _ ≤ (∑ z ∈ B, (1+‖increment a h z‖^2))/N := by
        apply div_le_div_of_nonneg_right _ hN.le; apply sum_le_sum; intro z _
        nlinarith [sq_nonneg (‖increment a h z‖-1/2)]
      _ = (B.card:ℝ)/N + incEnergy B N a h := by simp [incEnergy,sum_add_distrib,add_div]
      _ ≤ _ := by gcongr
  have hdiff : ‖wigner B N a h s - wigner B N a h ((k:ℝ)/P)‖ ≤ τ/2 :=
    (wigner_modulus B N Z a h hN hZ hbox hd).trans
      ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans hresolution)
  linarith [norm_sub_norm_le (wigner B N a h s) (wigner B N a h ((k:ℝ)/P))]

/-- Pay for removing high increment-energy gaps without any pointwise bound
on the wave. True on *any* set of distinct signed gaps. -/
theorem sum_incEnergy_le (B H : Finset ℤ) (N : ℝ) (a : E773.Wave) (hN : 0 < N)
    (ha : ∀ z ∉ B, a z = 0) :
    ∑ h ∈ H, incEnergy B N a h ≤ (∑ z ∈ B, ‖a z‖^2)^2/N := by
  have hshift (z : ℤ) : ∑ h ∈ H, ‖a (z+h)‖^2 ≤ ∑ w ∈ B, ‖a w‖^2 := by
    let T := H.image (z+·)
    calc
      _ = ∑ w ∈ T, ‖a w‖^2 := (sum_image (fun _ _ _ _ he => add_left_cancel he)).symm
      _ = ∑ w ∈ T with w ∈ B, ‖a w‖^2 := by
        rw [sum_filter]; apply sum_congr rfl; intro w _; split_ifs with hw
        · rfl
        · simp [ha w hw]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun _ hw => (mem_filter.mp hw).2) (by intros; positivity)
  simp only [incEnergy,increment,norm_mul,Complex.norm_conj,mul_pow,←sum_div]
  apply div_le_div_of_nonneg_right _ hN.le
  rw [sum_comm,sq,sum_mul]; apply sum_le_sum; intro z _
  rw [←sum_mul]; calc
    _ ≤ (∑ w ∈ B, ‖a w‖^2)*‖a z‖^2 := by gcongr; exact hshift _
    _ = _ := mul_comm ..

/-- Multiplicity version of the high-energy sieve. To apply to `(n,d,m,l)`,
remove zero gaps first and bound the remaining gap multiplicity by a divisor
estimate times the number of choices of `m`. -/
theorem high_energy_card {ι : Type*} (B : Finset ℤ) (N : ℝ) (a : E773.Wave) (hN : 0 < N)
    (ha : ∀ z ∉ B, a z = 0) (I : Finset ι) (gap : ι → ℤ) (D : ℕ) (G : ℝ)
    (hfib : ∀ h ∈ I.image gap, (I.filter (fun i => gap i = h)).card ≤ D) :
    ((I.filter (fun i => G < incEnergy B N a (gap i))).card:ℝ)*G ≤
        (D:ℝ)*(∑ z ∈ B, ‖a z‖^2)^2/N := by
  classical
  let H := I.image gap
  let F (h : ℤ) := incEnergy B N a h
  have hF (h) : 0 ≤ F h := by dsimp [F,incEnergy]; positivity
  calc
    _ = ∑ i ∈ I with G < F (gap i), G := by simp [F]
    _ ≤ ∑ i ∈ I with G < F (gap i), F (gap i) :=
      sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    _ ≤ ∑ i ∈ I, F (gap i) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => hF _)
    _ = ∑ h ∈ H, ∑ i ∈ I with gap i = h, F (gap i) :=
      (sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem gap hi) _).symm
    _ ≤ ∑ h ∈ H, (D:ℝ)*F h := by
      apply sum_le_sum; intro h hh
      calc
        _ = ∑ i ∈ I with gap i = h, F h := sum_congr rfl fun i hi => congrArg F (mem_filter.mp hi).2
        _ = ((I.filter (fun i => gap i = h)).card:ℝ)*F h := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hfib h hh) (hF _)
    _ = (D:ℝ)*∑ h ∈ H, incEnergy B N a h := (mul_sum ..).symm
    _ ≤ (D:ℝ)*((∑ z ∈ B, ‖a z‖^2)^2/N) :=
      mul_le_mul_of_nonneg_left (sum_incEnergy_le B H N a hN ha) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Supply all the actual per-gap lists, with an integer budget. On a bad gap
the list may be empty; goodness is not required of gaps absent from the row. -/
theorem gap_lists {P : ℕ} (hP : 0<P) (B : Finset ℤ) (N Z : ℝ)
    (a : E773.Wave) (x : ℤ) (J : ℕ) {G τ : ℝ} (hN : 0 < N) (hZ : 0 ≤ Z) (hτ : 0 < τ)
    (hgap : ∀ z ∈ B, ∀ w ∈ B, |w-z| < (P:ℤ)) (hbox : ∀ z ∈ B, |(z:ℝ)| ≤ Z)
    (hsize : 4*((P:ℝ)/N)*G ≤ (J:ℝ)*τ^2)
    (hresolution : (2*Real.pi*Z)*(1/(P:ℝ))*((B.card:ℝ)/N+G) ≤ τ/2) :
    ∃ bins : ℤ → Finset ℝ, (∀ r, (bins r).card ≤ J) ∧
      ∀ r, incEnergy B N a (r*x) ≤ G → ∀ s : ℝ, τ ≤ ‖wigner B N a (r*x) s‖ →
        ∃ c ∈ bins r, AlmostInt (1/(P:ℝ)) (s-c) := by
  classical
  have h (r : ℤ) : ∃ L : Finset ℝ, L.card ≤ J ∧ (incEnergy B N a (r*x) ≤ G →
      ∀ s : ℝ, τ ≤ ‖wigner B N a (r*x) s‖ → ∃ c ∈ L, AlmostInt (1/(P:ℝ)) (s-c)) := by
    by_cases hr : incEnergy B N a (r*x) ≤ G
    · obtain ⟨L,hl,hfit⟩ := strong_frequency_cover hP B N Z a (r*x) hN hZ hτ hgap hbox hr hresolution
      refine ⟨L,?_,fun _ => hfit⟩
      exact_mod_cast (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp (hl.trans hsize)
    · exact ⟨∅,by simp,fun hbad => (hr hbad).elim⟩
  choose bins hb using h
  exact ⟨bins,fun r => (hb r).1, fun r => (hb r).2⟩

end E773.ReciprocalRowsGrid
