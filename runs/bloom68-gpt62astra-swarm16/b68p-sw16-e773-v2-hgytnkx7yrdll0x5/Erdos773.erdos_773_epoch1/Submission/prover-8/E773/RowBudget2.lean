import Submission.E773.RowWigner2
import Submission.E773.MeanDerivEnergy

/-!
# A single polynomial budget from reciprocal rows to true affine Wigner rays

`affine_rays` uses the aggregate derivative estimate on the *same* punctured root box,
wave, row-dependent column sets and signed physical steps as `RowWigner2.physical_lines`.
The divisor-function cap is an input; no subpower estimate is invoked here.
-/
noncomputable section
namespace E773.RowBudget2
open Finset E773.Reciprocal E773.ReciprocalRows E773.ReciprocalRowsGrid
  E773.ReciprocalRowsFinish E773.PhysicalRows E773.RowWigner2

/-- Cleared reciprocal pair-density budget. -/
def pairBudget (K : ℕ) : ℕ := 4*K^6

/-- Inverse pair-height test (not the divisor bound). -/
def testDen (K : ℕ) : ℕ := 2*K^3

/-- Aggregate energy ceiling at mass cap `A=1` and divisor cap `T_tau=K`. -/
def energyCut (K : ℕ) : ℕ := 3216 * pairBudget K * K * K

theorem energyCut_eq (K : ℕ) : energyCut K = 12864*K^8 := by
  unfold energyCut pairBudget; ring

/-- Both the dyad-size threshold and the common loss for all three outputs. -/
def cost (K : ℕ) : ℕ := (512*K)^512

theorem cost_pos {K : ℕ} (hk : 0 < K) : 0 < cost K := pow_pos (Nat.mul_pos (by decide) hk) 512

private lemma affine_le_pow_succ {B c n j : ℕ} (hB : 1 ≤ B) (hc : c+1 ≤ B)
    (hn : n ≤ B^j) : c*n+1 ≤ B^(j+1) := calc
  c*n+1 ≤ c*B^j+B^j := Nat.add_le_add (Nat.mul_le_mul_left _ hn) (one_le_pow₀ hB)
  _ = B^j*(c+1) := by ring
  _ ≤ B^j*B := Nat.mul_le_mul_left _ hc
  _ = _ := (pow_succ ..).symm

private lemma grid_le_power {B d e i j : ℕ} (hB : 3 ≤ B) (hd : d ≤ B^i) (he : e ≤ B^j) :
    gridCost d e ≤ B^(i+1+i+(j+1)) := by
  have hd' : d+1 ≤ B^(i+1) := by
    simpa only [one_mul] using affine_le_pow_succ (by omega) (by omega : 1+1 ≤ B) hd
  have he' := affine_le_pow_succ (by omega) hB he (c := 2)
  calc gridCost d e ≤ B^(i+1)*B^i*B^(j+1) := Nat.mul_le_mul (Nat.mul_le_mul hd' hd) he'
       _ = _ := by simp only [pow_add]

set_option exponentiation.threshold 512 in
/-- The original row, diagonal, rich-list, noise and line costs, each bounded in ℕ.
For `B=512K` the list costs at most `B^26` and `richInv` at most `B^33`. -/
theorem cost_bounds {K : ℕ} (hK : 2 ≤ K) :
    let P := pairBudget K
    let G := energyCut K
    let T := testDen K
    let U := richInv P (listCost G T)
    6400*K ≤ cost K ∧ 8*P ≤ cost K ∧ 8*U ≤ cost K ∧
      1024*U^3*(2*K+K) ≤ cost K ∧ lineCost P G T K K (bins K) ≤ cost K := by
  let B := 512*K
  let P := pairBudget K
  let G := energyCut K
  let T := testDen K
  let J := listCost G T
  let U := richInv P J
  change 6400*K ≤ B^512 ∧ 8*P ≤ B^512 ∧ 8*U ≤ B^512 ∧
    1024*U^3*(2*K+K) ≤ B^512 ∧ lineCost P G T K K (bins K) ≤ B^512
  have hB : 1024 ≤ B := by dsimp [B]; omega
  have hKB : K ≤ B := by dsimp [B]; omega
  have h3K : 2*K+K ≤ B := by dsimp [B]; omega
  have up {i : ℕ} (hi : i ≤ 512) : B^i ≤ B^512 := Nat.pow_le_pow_right (by omega) hi
  have hP : P ≤ B^6 := by
    unfold P pairBudget B; rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  have hT : T ≤ B^3 := by
    unfold T testDen B; rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  have hG : G+3 ≤ B^8 := calc
    G+3 = 12864*K^8+3 := by rw [show G = 12864*K^8 from energyCut_eq K]
    _ ≤ 12867*K^8 := by have := Nat.one_le_pow 8 K (by omega); omega
    _ ≤ 512^8*K^8 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := (mul_pow ..).symm
  have hJ : J ≤ B^26 := calc
    J ≤ B*B^8*B^8*(B^3)^3 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 400 ≤ B) hG) (by omega : G+1 ≤ B^8))
      (Nat.pow_le_pow_left hT 3)
    _ = _ := by ring
  have hU : U ≤ B^33 := calc
    U ≤ B*B^6*B^26 := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 16 ≤ B) hP) hJ
    _ = _ := by ring
  have hd : K*denCost U ≤ B^101 := calc
    K*denCost U ≤ B*(B*(B^33)^3) := Nat.mul_le_mul hKB
      (Nat.mul_le_mul (by omega : 64 ≤ B) (Nat.pow_le_pow_left hU 3))
    _ = _ := by ring
  have he : 512*U^5*(2*K+K) ≤ B^167 := calc
    _ ≤ B*(B^33)^5*B := Nat.mul_le_mul
      (Nat.mul_le_mul (by omega : 512 ≤ B) (Nat.pow_le_pow_left hU 5)) h3K
    _ = _ := by ring
  have he' : errorCost U K K ≤ B^168 := by
    simpa only [errorCost, one_mul, Nat.add_comm 1] using
      affine_le_pow_succ (by omega) (by omega : 1+1 ≤ B) he
  have hi : interceptCost P J K K ≤ B^372 := grid_le_power (by omega) hd he'
  have hb : bins K ≤ B^2 := by
    unfold bins B; rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
  have hm : gridCost 1 (bins K) ≤ B^4 := grid_le_power (by omega) (le_of_eq (pow_zero B).symm) hb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 6400*K ≤ B*13 := by dsimp [B]; omega
         _ ≤ B*B := Nat.mul_le_mul_left _ (by omega)
         _ = B^2 := (sq B).symm
         _ ≤ _ := up (by decide)
  · calc 8*P ≤ B*B^6 := Nat.mul_le_mul (by omega) hP
         _ = B^7 := by ring
         _ ≤ _ := up (by decide)
  · calc 8*U ≤ B*B^33 := Nat.mul_le_mul (by omega) hU
         _ = B^34 := by ring
         _ ≤ _ := up (by decide)
  · calc 1024*U^3*(2*K+K) ≤ B*(B^33)^3*B := Nat.mul_le_mul
           (Nat.mul_le_mul hB (Nat.pow_le_pow_left hU 3)) h3K
         _ = B^101 := by ring
         _ ≤ _ := up (by decide)
  · calc lineCost P G T K K (bins K) ≤ B*B^6*B^372*B^4 := Nat.mul_le_mul
           (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 8 ≤ B) hP) hi) hm
         _ = B^383 := by ring
         _ ≤ _ := up (by decide)

/-- The two strict exclusions agree as sets of ordered column pairs, hence also on
all diagonal pairs. No comparison between estimates in opposite directions is needed. -/
theorem excluded_eq (Y : ℕ) (v : Wave) (M : Finset ℤ) (x : ℤ) (G : ℕ) :
    ReciprocalRowsFinish.excluded (rootBox Y) (rootN Y) v M x G =
      MeanDerivEnergy.excluded Y v M x G := by
  simp only [ReciprocalRowsFinish.excluded, MeanDerivEnergy.excluded,
    MeanDerivEnergy.E_eq_massSq, massSq, incEnergy, increment]
  rfl

private lemma palette_step {Y : ℕ} {r : ℤ×ℤ} (hr : ∃ n ∈ palette Y, r.1 = (n : ℤ))
    (hd : r.2 ≠ 0 ∧ r.2.natAbs ≤ 8*Y^98) :
    (0 ≤ r.1 ∧ r.1.natAbs.Prime ∧ (Y:ℤ) ≤ 2*r.1) ∧
      physical r ≠ 0 ∧ (physical r).natAbs ≤ 16*Y^99 := by
  obtain ⟨n,hn,he⟩ := hr
  obtain ⟨hnY,hp,hh⟩ := mem_filter.mp hn
  simp only [physical, he, Int.natAbs_mul, Int.natAbs_natCast]
  refine ⟨⟨Int.natCast_nonneg _, hp, by exact_mod_cast hh⟩,
    mul_ne_zero (mul_ne_zero (by decide) (Int.natCast_ne_zero.mpr hp.ne_zero)) hd.1, ?_⟩
  calc 2*n*r.2.natAbs ≤ 2*Y*(8*Y^98) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left _ (mem_Icc.mp hnY).2) hd.2
       _ = _ := by ring

/-- Reciprocal readings with one inverse budget give true affine rays of the original
wave. The witnesses and bounds are ordered for `WigRay.aligned`. At the root
normalization, the displayed `wigner` is definitionally `Wig.W Y v`. -/
theorem affine_rays {Y K : ℕ} {v : Wave} (S : Finset (ℤ×ℤ))
    (M : ℤ×ℤ → Finset ℤ) (s : ℤ×ℤ → ℤ → ℝ) (θ β : ℤ×ℤ → ℝ) (Q W : ℤ×ℤ → ℕ)
    (hK : 2 ≤ K) (hY : cost K ≤ Y) (hv : Supported Y v) (hmass : massSq Y v ≤ 1)
    (hpal : MeanDerivEnergy.PaletteRows Y S) (hd : ∀ r ∈ S, r.2 ≠ 0 ∧ r.2.natAbs ≤ 8*Y^98)
    (hS : longU Y ≤ K*S.card) (hτ : ∀ a ≤ 2*rootN Y, a.divisors.card ≤ K)
    (hQ : ∀ r ∈ S, 0 < Q r ∧ Q r ≤ K) (hW : ∀ r ∈ S, W r ≤ K)
    (hM : ∀ r ∈ S, M r ⊆ Icc (0:ℤ) (Y:ℤ)) (hMd : ∀ r ∈ S, Y ≤ K*(M r).card)
    (hh : ∀ r ∈ S, ∀ m ∈ M r,
      1/(K:ℝ) ≤ ‖wigner (rootBox Y) (rootN Y) v (m*physical r) (s r m)‖)
    (hrow : ∀ r ∈ S, ∀ m ∈ M r, AlmostInt ((W r:ℝ)*Y/rootN Y)
      ((Q r:ℝ)*m*(s r m-(m:ℝ)*θ r)-β r)) :
    ∃ (X : Finset ℤ) (M' : ℤ → Finset ℤ) (θ' b : ℤ → ℝ),
      X ⊆ intBox (16*longU Y) ∧ 16*longU Y ≤ cost K*X.card ∧
        (∀ x ∈ X, M' x ⊆ Icc (0:ℤ) (Y:ℤ)) ∧ (∀ x ∈ X, Y ≤ cost K*(M' x).card) ∧
        ∀ x ∈ X, ∀ m ∈ M' x, 1/(cost K:ℝ) ≤
          ‖wigner (rootBox Y) (rootN Y) v (m*x) ((m:ℝ)*θ' x+b x)‖ := by
  obtain ⟨hrate,hsize,hlarge,hnoise,hline⟩ := cost_bounds hK
  have hY17 : 17 ≤ Y := (show 17 ≤ 6400*K by omega).trans (hrate.trans hY)
  have hYp : 0 < Y := by omega
  have hN : 0 < rootN Y := pow_pos hYp 100
  have hk : 0 < K := by omega
  have hkR : (0:ℝ) < K := by exact_mod_cast hk
  have hc : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hη : 1 ≤ (1/(K:ℝ))*K := by simp [hkR.ne']
  have hrowData (r) (hr : r ∈ S) := palette_step (hpal r hr) (hd r hr)
  have hs₀ := MeanDerivEnergy.reciprocal_budget (P := pairBudget K) (A := 1) (T := K)
    (G := energyCut K) hv (by simpa only [Nat.cast_one] using hmass)
    S M hpal (fun r hr => (hd r hr).1) hM hS hτ hYp (hsize.trans hY)
    (by unfold energyCut pairBudget; positivity) (by simp [energyCut])
  have hs : 2*pairBudget K*(∑ r ∈ S,
      (ReciprocalRowsFinish.excluded (rootBox Y) (rootN Y) v (M r) (physical r) (energyCut K)).card)
      ≤ Y^2*S.card := by
    simpa only [excluded_eq, MeanDerivEnergy.zstep, physical] using hs₀
  have hno : 1024*(richInv (pairBudget K) (listCost (energyCut K) (testDen K)))^3*
      (2*K+K)*Y^4 ≤ rootN Y := calc
    _ ≤ Y*Y^4 := Nat.mul_le_mul_right _ (hnoise.trans hY)
    _ = Y^5 := by ring
    _ ≤ rootN Y := Nat.pow_le_pow_right hYp (by decide : 5 ≤ 100)
  obtain ⟨X,hcX,hbox,lines⟩ := physical_lines (rootBox Y) v S M s θ β Q W (rootN Y) Y K
    (pairBudget K) K K (energyCut K) (testDen K) 1 (1/(K:ℝ)) hN hY17 hk le_rfl
    (by unfold testDen; positivity) zero_lt_one hc hη (test_ok hk zero_lt_one hc hη le_rfl)
    (erase_subset 0 _) hv hmass (fun r hr => (hrowData r hr).1) (fun r hr => (hrowData r hr).2)
    hQ hW hM hMd hh hrow (hlarge.trans hY) hno hs
  obtain ⟨t,b,L,hl⟩ := lines.rays hM
  have hamp : 1/(cost K:ℝ) ≤ (1/(K:ℝ))/2 := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show K*2 ≤ cost K from (show K*2 ≤ 6400*K by omega).trans hrate)
  refine ⟨X,L,t,b,hbox.trans (erase_subset _ _), ?_, fun x hx => (hl x hx).1, ?_, ?_⟩
  · calc 16*longU Y ≤ 16*(K*S.card) := Nat.mul_le_mul_left _ hS
         _ ≤ 16*(K*(400*X.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcX)
         _ = (6400*K)*X.card := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ hrate
  · exact fun x hx => (hl x hx).2.1.le.trans (Nat.mul_le_mul_right _ hline)
  · exact fun x hx m hm => hamp.trans ((hl x hx).2.2 m hm)

private lemma nested_budget {a b c K d e Y : ℕ} (hk : 0 < K) (hc : 0 < c) (ha : a ≤ c)
    (hb : b ≤ c) (hd : d ≤ c) (he : (d+1)*e ≤ c) (hy : (c*K)^c ≤ Y) :
    (a*K)^d ≤ Y ∧ (b*(a*K)^d)^e ≤ Y := by
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_right K ha) d
  have hb' := hb.trans (Nat.le_mul_of_pos_right c hk)
  have up {i : ℕ} (hi : i ≤ c) : (c*K)^i ≤ Y := (Nat.pow_le_pow_right (Nat.mul_pos hc hk) hi).trans hy
  refine ⟨h.trans (up hd), ?_⟩
  calc (b*(a*K)^d)^e ≤ ((c*K)*(c*K)^d)^e := Nat.pow_le_pow_left (Nat.mul_le_mul hb' h) _
       _ = ((c*K)^(d+1))^e := by rw [pow_succ']
       _ = (c*K)^((d+1)*e) := (pow_mul ..).symm
       _ ≤ _ := up he

/-- A stronger dyad bound also pays `WigRay.threshold (cost K)`. Row extraction itself
only needs `cost K ≤ Y`. No ray or pinning theorem is used here. -/
lemma aligned_size {Y K : ℕ} (hK : 2 ≤ K) (hY : (527364000*K)^527364000 ≤ Y) :
    cost K ≤ Y ∧ (1024 * cost K)^1028000 ≤ Y := by
  unfold cost
  exact nested_budget (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) hY

end E773.RowBudget2
