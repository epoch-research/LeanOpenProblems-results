import Submission.E773.PinIteration

/-! An explicit power-budget rich-column slope pin, with original root cutoff `Y^100`.
The only arithmetic assumptions on the long-ray width are `Y ≤ X` and
`Y^100 ≤ K*X*Y`; no divisibility or symmetry of the labels is needed. -/
set_option exponentiation.threshold 5000
noncomputable section
namespace E773.Pin
open Finset

private lemma mul_pow_budget {P a b i j : ℕ} (ha : a ≤ P^i) (hb : b ≤ P^j) : a*b ≤ P^(i+j) :=
  (Nat.mul_le_mul ha hb).trans_eq (pow_add ..).symm

private lemma pow_budget {P a i : ℕ} (ha : a ≤ P^i) (j : ℕ) : a^j ≤ P^(i*j) :=
  (Nat.pow_le_pow_left ha j).trans_eq (pow_mul ..).symm

private lemma directed_ladder {Y B : ℕ} (hR : 2 ≤ Y.sqrt) (hBN : B ≤ Y^100) (hB : 1 ≤ B) :
    let L := fun i : ℕ ↦ min (Y^100) (B*Y.sqrt^i)
    L 0 = B ∧ L 400 = Y^100 ∧ (∀ i : ℕ, B ≤ L i ∧ L i ≤ Y^100) ∧
      ∀ i : ℕ, L (i+1) ≤ Y.sqrt * L i := by
  intro L
  have hY : Y ≤ Y.sqrt^4 := by
    apply (Nat.lt_succ_sqrt' Y).le.trans
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    apply Nat.pow_le_pow_left _ 2
    nlinarith [Nat.mul_le_mul_left Y.sqrt hR]
  refine ⟨by simp [L, min_eq_right hBN], min_eq_left ?_, ?_, ?_⟩
  · calc
      _ ≤ (Y.sqrt^4)^100 := Nat.pow_le_pow_left hY _
      _ = Y.sqrt^400 := (pow_mul ..).symm
      _ ≤ _ := Nat.le_mul_of_pos_left _ hB
  · intro i
    exact ⟨le_min hBN (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)), min_le_left ..⟩
  · intro i
    change min _ _ ≤ Y.sqrt * min _ _
    rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
    exact le_min ((min_le_left ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
      ((min_le_right ..).trans_eq (by rw [pow_succ]; ring))

/-- **Rich-column pinning with explicit fixed polynomial losses.** Once `Y` is at least
`(1024*K)^4000`, original frequency columns agreeing up to `K/Y` on sufficiently many
incidences have a subset of relative size `≥(1024*K)^(-3000)` agreeing with ONE ordinary
affine phase to precision `1/(K*N)`, where `N=Y^100`. -/
theorem rich_columns_pin {Y K N X : ℕ} {E : Finset ℤ} {C : ℤ → Finset ℤ} {ξ θ : ℤ → ℝ}
    (hN : N = Y^100) (hK : 2 ≤ K) (hY : (1024*K)^4000 ≤ Y)
    (hXY : Y ≤ X) (hNX : N ≤ K*X*Y)
    (hrbox : E ⊆ Icc (-(X:ℤ)) X) (hrows : X ≤ K * E.card)
    (hcbox : ∀ x ∈ E, C x ⊆ Icc (-(2*N:ℤ)) (2*N))
    (hcols : ∀ x ∈ E, N ≤ (C x).card * K)
    (hedge : ∀ x ∈ E, ∀ h ∈ C x, Near ((x:ℝ) * ξ h - h * θ x) ((K:ℝ)/Y)) :
    ∃ (a b : ℝ) (H' : Finset ℤ), H' ⊆ E.biUnion C ∧
      N ≤ (1024*K)^3000 * H'.card ∧
      ∀ h ∈ H', Near (ξ h - (a*(h:ℝ)+b)) (1/((K:ℝ)*N)) := by
  let P := 1024*K
  let B := (12*K)^2
  let R := Y.sqrt
  let A := P^810
  let D := P^820
  let J := P^840
  let u := (K:ℝ)/Y
  let ρ := 1/((K:ℝ)*N)
  have hK0 : 0 < K := by omega
  have hP : 1024 ≤ P := by dsimp [P]; omega
  have hP0 : 0 < P := by omega
  have hKP : K ≤ P := by dsimp [P]; omega
  have P1 {m : ℕ} (h : m ≤ P) : m ≤ P^1 := by simpa using h
  have hB : 1 ≤ B := by exact pow_pos (show 0 < 12*K by positivity) _
  have hBB : B ≤ P^2 := Nat.pow_le_pow_left (by dsimp [P]; omega) _
  have hRR : P^2000 ≤ R := Nat.le_sqrt.mpr (by rwa [← pow_add])
  have hR : 2 ≤ R := (show 2 ≤ P by omega).trans ((Nat.le_self_pow (by decide : 2000 ≠ 0) P).trans hRR)
  have hDsmall : D ≤ Y := (Nat.pow_le_pow_right hP0 (by decide : 820 ≤ 4000)).trans hY
  have hPsmall : P ≤ Y := (Nat.le_self_pow (by decide : 4000 ≠ 0) P).trans hY
  have hY0 : 0 < Y := hP0.trans_le hPsmall
  have hX0 : 0 < X := hY0.trans_le hXY
  have hYN : Y ≤ N := hN ▸ Nat.le_self_pow (by decide : 100 ≠ 0) Y
  have hN0 : 0 < N := hY0.trans_le hYN
  have hD : 32 * (K * B^(400+1)) ≤ D := calc
    _ ≤ P^(1+(1+(2*401))) := mul_pow_budget (P1 (by omega)) (mul_pow_budget (P1 hKP) (pow_budget hBB 401))
    _ ≤ _ := Nat.pow_le_pow_right hP0 (by decide : 1+(1+2*401) ≤ 820)
  have hspan : 8 * (K * B^(400+1)) ≤ X := (Nat.mul_le_mul_right _ (by decide : 8 ≤ 32)).trans
    (hD.trans (hDsmall.trans hXY))
  have hBN : B ≤ N := hBB.trans ((Nat.pow_le_pow_right hP0 (by decide : 2 ≤ 4000)).trans (hY.trans hYN))
  let L := fun i : ℕ ↦ min N (B*R^i)
  obtain ⟨hstart,hend,hbounds,hgrow⟩ := directed_ladder (Y:=Y) (B:=B) hR (hN ▸ hBN) hB
  have hbudgetNat : 256 * B^2 * K * D^2 ≤ R := calc
    _ ≤ P^(1+(2*2)+1+820*2) := mul_pow_budget
      (mul_pow_budget (mul_pow_budget (P1 (by omega)) (pow_budget hBB 2)) (P1 hKP)) (pow_budget (le_rfl : D ≤ P^820) 2)
    _ ≤ P^2000 := Nat.pow_le_pow_right hP0 (by decide)
    _ ≤ R := hRR
  have hbudgetR : 256 * (B:ℝ)^2 * K * (D:ℝ)^2 ≤ R := by exact_mod_cast hbudgetNat
  have hYpos : 0 < (Y:ℝ) := by exact_mod_cast hY0
  have hR2 : (R:ℝ)*(R:ℝ) ≤ Y := by exact_mod_cast Nat.sqrt_le Y
  have hbudget : 256*(R:ℝ)*(B:ℝ)^2*u*(D:ℝ)^2 ≤ 1 := by
    change 256*(R:ℝ)*(B:ℝ)^2*((K:ℝ)/Y)*(D:ℝ)^2 ≤ 1
    rw [show 256*(R:ℝ)*(B:ℝ)^2*((K:ℝ)/Y)*(D:ℝ)^2 = (R*(256*(B:ℝ)^2*K*(D:ℝ)^2))/Y by ring]
    exact (div_le_one hYpos).mpr ((mul_le_mul_of_nonneg_left hbudgetR (Nat.cast_nonneg R)).trans hR2)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨q, γ, S, hq, hqB, hSE, hScard, hrow⟩ := pin_on_ladder
    (L:=L) (R:=R) (gapSupply_of_dense_columns hK hcbox hcols hedge) hrbox hrows hX0
    hK0 hB (by omega) hspan hD hu hbudget
    (by simpa only [L,R,hN] using hstart) (by simpa only [L,R,hN] using hend)
    (fun i _ ↦ by simpa only [L,R,hN] using hbounds i) (fun i _ ↦ by simpa only [L,R,hN] using hgrow i)
  have hA : K*B^401 ≤ A := (mul_pow_budget (P1 hKP) (pow_budget hBB 401)).trans
    (Nat.pow_le_pow_right hP0 (by decide : 1+2*401 ≤ 810))
  have hSA : X ≤ A * S.card := (hrows.trans (Nat.mul_le_mul_left _ hScard)).trans
    ((Nat.mul_assoc ..) ▸ Nat.mul_le_mul_right S.card hA)
  have hSne : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (hX0.trans_le hSA))
  have hretD : 32*(10*K*A) ≤ D := (mul_pow_budget (P1 (show 32 ≤ P by omega))
    (mul_pow_budget (mul_pow_budget (P1 (show 10 ≤ P by omega)) (P1 hKP)) (le_rfl : A ≤ P^810))).trans
      (Nat.pow_le_pow_right hP0 (by decide : 1+(1+1+810) ≤ 820))
  have hret := colNeighbors_returnAt_of_density (C:=C) (K:=K) (hSE.trans hrbox) hSA
    (fun T hT hd ↦ returnAt_of_dense (show 0 < 10*K*A by dsimp [A]; positivity)
      ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 32)).trans (hretD.trans (hDsmall.trans hXY))) hretD hT hd)
  let er := 2*(B:ℝ)^2*u/N
  let z := (q:ℝ)*u + 2*N*er
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast hN0
  have hBsq : (q:ℝ) ≤ (B:ℝ)^2 := by exact_mod_cast hqB.trans (Nat.le_self_pow (by decide : 2 ≠ 0) B)
  have hz : z ≤ 5*(B:ℝ)^2*u := by
    dsimp only [z, er]
    rw [show 2*(N:ℝ)*(2*(B:ℝ)^2*u/N) = 4*(B:ℝ)^2*u by field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_right hBsq hu]
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast Nat.one_le_pow 820 P hP0
  have hR1 : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hzSmall : z * D ≤ 1/16 := by
    have hle : (D:ℝ) ≤ R*(D:ℝ)^2 := (le_self_pow₀ hD1 (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hR1)
    have hq1 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 5*(B:ℝ)^2*u by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg D), hq1,hbudget]
  have hJ : 5*B^2*D*K^3 ≤ J := (mul_pow_budget
    (mul_pow_budget (mul_pow_budget (P1 (show 5 ≤ P by omega)) (pow_budget hBB 2)) (le_rfl : D ≤ P^820))
    (pow_budget (P1 hKP) 3)).trans (Nat.pow_le_pow_right hP0 (by decide : 1+2*2+820+1*3 ≤ 840))
  have hJ' : 5*(B:ℝ)^2*D*(K:ℝ)^3 ≤ J := by exact_mod_cast hJ
  have hNX' : (N:ℝ) ≤ K*X*Y := by exact_mod_cast hNX
  have hKpos : 0 < (K:ℝ) := by exact_mod_cast hK0
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hzBudget : D*z ≤ X*ρ*J := calc
    _ ≤ D*(5*(B:ℝ)^2*u) := mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg D)
    _ ≤ _ := by
      dsimp only [u,ρ]
      field_simp
      -- after clearing the two positive denominators, use `N ≤ K*X*Y`.
      nlinarith only [mul_le_mul_of_nonneg_left hNX' (show 0 ≤ 5*(B:ℝ)^2*D*(K:ℝ)^2 by positivity),
        mul_le_mul_of_nonneg_right hJ' (show 0 ≤ (X:ℝ)*Y by positivity)]
  obtain ⟨b,H',hH,hHcard,hHnear⟩ := affine_ray_of_rowNear hSne hN0 hX0 hq hρ
    (fun x hx ↦ hcbox x (hSE hx)) (fun x hx ↦ hcols x (hSE hx))
    (fun x hx ↦ hedge x (hSE hx)) hrow hret hu (show 0 ≤ er by dsimp [er]; positivity) hzSmall hzBudget
  have hJpos : 1 ≤ J := Nat.one_le_pow _ P hP0
  have h3J : 2*J+1 ≤ P^(1+840) := (show 2*J+1 ≤ 3*J by omega).trans
    (mul_pow_budget (P1 (show 3 ≤ P by omega)) (le_rfl : J ≤ P^840))
  have hcost : (2*K)*(q*D^2)*(2*J+1) ≤ P^3000 := (mul_pow_budget
    (mul_pow_budget (mul_pow_budget (P1 (show 2 ≤ P by omega)) (P1 hKP))
      (mul_pow_budget (hqB.trans hBB) (pow_budget (le_rfl : D ≤ P^820) 2))) h3J).trans
      (Nat.pow_le_pow_right hP0 (by decide : 1+1+(2+820*2)+(1+840) ≤ 3000))
  exact ⟨γ/q,b,H',hH.trans (biUnion_subset_biUnion_of_subset_left C hSE),
    hHcard.trans (Nat.mul_le_mul_right _ hcost), hHnear⟩

end E773.Pin
