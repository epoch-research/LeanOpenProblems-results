import Submission.CloneSound
import Submission.SplitFano
import Submission.Obstruction

/-! # The even-field peak sequence for the single spaced-port graph -/

open SimpleGraph Finset Fintype Filter Topology
open scoped Classical
namespace E713
namespace Peaks

theorem sqFree_biaffine (K : Type*) [Field K] : SqFree (biaffine K) := by
  intro a b c d hab hbc hcd hda
  rcases a with ⟨ax,ay⟩; rcases b with ⟨bx,by'⟩; rcases c with ⟨cx,cy⟩; rcases d with ⟨dx,dy⟩
  obtain ⟨_, hab'⟩ := hab; obtain ⟨_, hbc'⟩ := hbc; obtain ⟨_, hcd'⟩ := hcd; obtain ⟨_, hda'⟩ := hda
  change ay + by' = ax * bx at hab'
  change by' + cy = bx * cx at hbc'
  change cy + dy = cx * dx at hcd'
  change dy + ay = dx * ax at hda'
  have hcross : (ax-cx)*(bx-dx) = 0 := by linear_combination -hab' + hbc' - hcd' + hda'
  rcases mul_eq_zero.mp hcross with hx | hx
  · have he := sub_eq_zero.mp hx
    subst cx
    exact Or.inl (Prod.ext rfl (by linear_combination hab' - hbc'))
  · have he := sub_eq_zero.mp hx
    subst dx
    exact Or.inr (Prod.ext rfl (by linear_combination hab' - hda'))

private theorem degree_lower (K : Type*) [Field K] [Fintype K] (v : (K × K) × Fin 8) :
    (Fintype.card K - 1) * 8 ≤ (eightClone (biaffine K)).degree v := by
  classical
  let s : Finset (K × Fin 8) := (univ.erase v.1.1) ×ˢ univ
  let e (p : K × Fin 8) : (K × K) × Fin 8 := ((p.1, v.1.1 * p.1 - v.1.2), p.2)
  have hinj : Function.Injective e := fun p q he => Prod.ext (congrArg (fun z => z.1.1) he) (congrArg (fun z : (K×K)×Fin 8 ↦ z.2) he)
  have hmap : Set.MapsTo e s (eightClone (biaffine K) |>.neighborFinset v) := by
    intro p hp
    have hne : p.1 ≠ v.1.1 := (mem_erase.mp (mem_product.mp hp).1).1
    apply ((eightClone (biaffine K)).mem_neighborFinset v _).mpr
    refine ⟨(fun h ↦ hne (congrArg Prod.fst h).symm), ?_⟩
    change v.1.2 + (v.1.1 * p.1 - v.1.2) = _
    abel
  simpa [s, Finset.card_erase_of_mem] using card_le_card_of_injOn e hmap hinj.injOn

/-- At `8 q²` vertices we have at least `32 q² (q-1)` edges with `q = 2^(j+1)`. -/
theorem peak_nat (j : ℕ) : let q := 2 ^ (j+1); 8*q^2 * ((q-1)*8) ≤ 2*extremalNumber (8*q^2) J := by
  let K := GaloisField 2 (j+1)
  let _ : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = 2^(j+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  let C := eightClone (biaffine K)
  have hfree := clone_sound _ (sqFree_biaffine K) (biaffine_free_B K)
  have h := card_edgeFinset_le_extremalNumber hfree
  have hv : Fintype.card ((K × K) × Fin 8) = 8*(2^(j+1))^2 := by simp [hc, pow_two]; ring
  have hsum := sum_le_sum (s := (univ : Finset ((K × K) × Fin 8))) (fun v _ ↦ degree_lower K v)
  simp only [sum_const, card_univ, nsmul_eq_mul, hv, hc, sum_degrees_eq_twice_card_edges] at hsum
  rw [hv] at h
  exact hsum.trans (Nat.mul_le_mul_left _ h)

/-- Normalized lower comparison tending to `sqrt 8`. -/
def q (i : ℕ) : ℕ := 2^(i+1)
def n (i : ℕ) : ℕ := 8 * q i ^ 2

theorem tendsto_q : Tendsto q atTop atTop := by
  refine tendsto_atTop_mono (f := id) (fun i ↦ ?_) tendsto_id
  change i ≤ 2^(i+1)
  have := (i+1).lt_two_pow_self
  omega

theorem tendsto_n : Tendsto n atTop atTop := by
  exact tendsto_atTop_mono (fun i ↦ by dsimp [n]; have := Nat.le_self_pow (by decide : 2≠0) (q i); omega) tendsto_q

theorem peak_comparison (i : ℕ) : Real.sqrt 8 * (1 - 1 / (q i : ℝ)) ≤
    Obstruction.dens (fun m ↦ extremalNumber m J) (n i) := by
  have hq : 1 ≤ q i := Nat.one_le_pow _ _ (by decide)
  have pos : 0 < (q i : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have h' : (8:ℝ) * (q i : ℝ)^2 * (((q i : ℝ)-1) * 8) ≤
      2*(extremalNumber (n i) J : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hq, Nat.cast_one, Nat.cast_ofNat] using
      (show (((8 * q i^2 * ((q i-1)*8)):ℕ):ℝ) ≤ ((2*extremalNumber (n i) J:ℕ):ℝ) by exact_mod_cast peak_nat i)
  unfold Obstruction.dens Obstruction.rate
  rw [show ((n i):ℝ)=8*(q i:ℝ)^2 by simp [n]]
  rw [Real.sqrt_mul (by norm_num : 0≤(8:ℝ)), Real.sqrt_sq pos.le]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 8*(q i:ℝ)^2*(((q i:ℝ)-1)*8) := by field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
    _ ≤ _ := h'

/-- Any all-size sharp upper estimate translates the explicit peak lower to an actual limit. -/
theorem has_peaks
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      Obstruction.dens (fun j ↦ extremalNumber j J) m < Real.sqrt 8 + ε) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (Obstruction.dens (fun j ↦ extremalNumber j J) ∘ s) atTop (𝓝 (Real.sqrt 8)) := by
  refine ⟨n,tendsto_n, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro l hl
    have hs : Tendsto (fun i : ℕ ↦ (1 : ℝ)/(q i:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_q)
    have ht : Tendsto (fun i : ℕ ↦ Real.sqrt 8*(1-1/(q i:ℝ))) atTop (𝓝 (Real.sqrt 8)) := by
      simpa only [sub_zero,mul_one] using (tendsto_const_nhds (x := Real.sqrt 8)).mul
        ((tendsto_const_nhds (x := (1:ℝ))).sub hs)
    exact (ht.eventually_const_lt hl).mono fun i hi ↦ hi.trans_le (peak_comparison i)
  · intro l hl
    have he := tendsto_n.eventually (hu (l-Real.sqrt 8) (sub_pos.mpr hl))
    simpa only [Function.comp_apply, add_sub_cancel] using he

end Peaks
end E713
