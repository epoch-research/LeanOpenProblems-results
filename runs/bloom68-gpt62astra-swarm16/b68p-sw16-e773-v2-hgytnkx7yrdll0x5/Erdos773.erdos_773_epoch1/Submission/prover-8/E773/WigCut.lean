import Submission.E773.Base
import Submission.E773.Dirichlet

/-!
# From two Wigner peaks to a weighted cut

The basepoint in each Wigner sum is translated by its column shift `K`,
so the row and column use the separated arguments `z + H` and `z - K`.
The two basepoints are independent; they range over the whole square of a
single padded integer interval. Phases use the positive `2πi` convention.
-/

noncomputable section
namespace E773.WigCut
open Finset Erdos773
open scoped BigOperators ComplexConjugate

/-- Local spelling of the positive-frequency Wigner transform. -/
def W (Y : ℕ) (f : Wave) (h : ℤ) (t : ℝ) : ℂ :=
  mean Y (fun z => f (z + h) * star (f z) * E773.e (t * (z : ℝ)))

/-- The root-box and Dirichlet phases use the same sign and period. -/
theorem dirichlet_e_eq (t : ℝ) : Dirichlet.e t = E773.e t := by
  rw [Dirichlet.e_eq_exp_I_mul, E773.e, mul_comm Complex.I]

/-- Lower endpoint of the translated basepoint interval. -/
def lo (Y B : ℕ) : ℤ := -((rootN Y : ℤ) + B)

/-- Length of the translated basepoint interval. -/
def len (Y B : ℕ) : ℤ := 2 * ((rootN Y : ℤ) + B) + 1

/-- Full interval, including points introduced by zero padding. -/
def interval (Y B : ℕ) : Finset ℤ := Ico (lo Y B) (lo Y B + len Y B)

lemma len_pos (Y B : ℕ) : 0 < len Y B := by unfold len; positivity

lemma interval_nonempty (Y B : ℕ) : (interval Y B).Nonempty := by
  exact ⟨lo Y B, mem_Ico.mpr ⟨le_rfl, lt_add_of_pos_right _ (len_pos Y B)⟩⟩

lemma card_interval (Y B : ℕ) : (interval Y B).card = (len Y B).toNat := by
  simp [interval, Int.card_Ico]

/-- In particular the common interval has length `O(N)` if `B ≤ C*N`. -/
lemma len_le {Y B C : ℕ} (hN : 0 < rootN Y) (hB : B ≤ C * rootN Y) :
    len Y B ≤ (2 * (C : ℤ) + 3) * rootN Y := by
  have hn : 1 ≤ (rootN Y : ℤ) := by exact_mod_cast hN
  have hb : (B : ℤ) ≤ (C : ℤ) * rootN Y := by exact_mod_cast hB
  unfold len
  linarith

/-- Every basepoint in `rootBox Y`, translated by the column offset, is
inside the same padded interval. No bound on the row offset is needed. -/
lemma add_mem_interval {Y B : ℕ} {x K : ℤ} (hx : x ∈ rootBox Y) (hK : |K| ≤ (B : ℤ)) :
    x + K ∈ interval Y B := by
  have hx' := mem_Icc.mp (mem_erase.mp hx).2
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hK
  change -(rootN Y : ℤ) ≤ x ∧ x ≤ (rootN Y : ℤ) at hx'
  apply mem_Ico.mpr
  unfold lo len
  omega

/-- Single-coordinate cutoff after separating row and column shifts. -/
def shifted (Y B : ℕ) (f : Wave) (H K : ℤ) (t : ℝ) : ℂ :=
  𝔼 z ∈ interval Y B, f (z + H) * star (f (z - K)) * Dirichlet.e (t * (z : ℝ))

/-- Translation gives the phase `+t*K` in the padded average, not `−t*K`.
The factor `N/len` changes the Wigner normalization to the interval mean. -/
theorem shifted_eq {Y B : ℕ} (hN : 0 < rootN Y) {f : Wave} (hf : Supported Y f)
    (H K : ℤ) (hK : |K| ≤ (B : ℤ)) (t : ℝ) :
    shifted Y B f H K t = (rootN Y : ℂ) / (len Y B : ℂ) * Dirichlet.e (t * (K : ℝ)) *
      W Y f (H + K) t := by
  classical
  let F := fun z : ℤ => f (z + H) * star (f (z - K)) * Dirichlet.e (t * (z : ℝ))
  let g := fun x : ℤ => f (x + (H + K)) * star (f x) * E773.e (t * (x : ℝ))
  have hsub : (rootBox Y).image (· + K) ⊆ interval Y B := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact add_mem_interval hx hK
  have hsum : (∑ z ∈ interval Y B, F z) =
      (∑ x ∈ rootBox Y, g x) * Dirichlet.e (t * (K : ℝ)) := calc
    _ = ∑ z ∈ (rootBox Y).image (· + K), F z := by
      symm
      apply sum_subset hsub
      intro z _ hz
      have hx : z - K ∉ rootBox Y := fun hx =>
        hz (mem_image.mpr ⟨z-K, hx, sub_add_cancel _ _⟩)
      simp [F, hf (z-K) hx]
    _ = ∑ x ∈ rootBox Y, F (x + K) := sum_image (fun _ _ _ _ h => add_right_cancel h)
    _ = ∑ x ∈ rootBox Y, g x * Dirichlet.e (t * (K : ℝ)) := by
      apply sum_congr rfl; intro x _
      dsimp only [F, g]
      rw [add_sub_cancel_right, show x + K + H = x + (H + K) by omega,
        Int.cast_add, mul_add, Dirichlet.e_add, dirichlet_e_eq (t * (x : ℝ))]
      simp only [mul_assoc]
    _ = _ := (sum_mul ..).symm
  change (𝔼 z ∈ interval Y B, F z) = _
  have hlen : ((len Y B).toNat : ℂ) = (len Y B : ℂ) := by
    exact_mod_cast Int.toNat_of_nonneg (len_pos Y B).le
  rw [expect_eq_sum_div_card, hsum, card_interval, hlen]
  change _ = _ * ((∑ x ∈ rootBox Y, g x) / (rootN Y : ℂ))
  have hn : (rootN Y : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hl : (len Y B : ℂ) ≠ 0 := by exact_mod_cast (len_pos Y B).ne'
  field_simp

/-- The shift factor is a unit complex number, hence disappears in norm. -/
theorem norm_shifted {Y B : ℕ} (hN : 0 < rootN Y) {f : Wave} (hf : Supported Y f)
    (H K : ℤ) (hK : |K| ≤ (B : ℤ)) (t : ℝ) :
    ‖shifted Y B f H K t‖ = (rootN Y : ℝ) / (len Y B : ℝ) * ‖W Y f (H + K) t‖ := by
  have hl : (0 : ℝ) ≤ len Y B := by exact_mod_cast (len_pos Y B).le
  simp [shifted_eq hN hf H K hK t, Complex.norm_intCast, abs_of_nonneg hl]

variable {ι : Type*}

/-- Align all edge phases once, independently of the spatial coordinate. -/
private theorem align (P G : Finset ι) (hP : P.Nonempty) (hG : G ⊆ P)
    (c : ι → ℂ) (a : ℝ) (ha : ∀ p ∈ G, a ≤ ‖c p‖) :
    ∃ w : ι → ℂ, (∀ p ∉ G, w p = 0) ∧ (∀ p, ‖w p‖ ≤ 1) ∧
      (G.card : ℝ) / P.card * a ≤ ‖𝔼 p ∈ P, w p * c p‖ := by
  classical
  choose d hd hd' using fun p => Complex.exists_norm_eq_mul_self (c p)
  let w := fun p => if p ∈ G then d p else 0
  let g := fun p => if p ∈ G then ‖c p‖ else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p hp; simp [w, hp]
  · intro p; by_cases hp : p ∈ G <;> simp [w, hp, hd]
  · have hw : (𝔼 p ∈ P, w p * c p) = ((𝔼 p ∈ P, g p : ℝ) : ℂ) := by
      have hc (p : ι) : w p * c p = (g p : ℂ) := by
        by_cases hp : p ∈ G
        · simpa only [w, g, if_pos hp] using (hd' p).symm
        · simp [w, g, hp]
      simp only [hc, Finset.expect, Complex.ofReal_sum, Complex.ofReal_nnqsmul]
    rw [hw, Complex.norm_real, Real.norm_eq_abs]
    have hcP : (0 : ℝ) < P.card := by exact_mod_cast hP.card_pos
    apply le_trans _ (le_abs_self _)
    rw [expect_eq_sum_div_card, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hcP.le
    calc
      (G.card : ℝ) * a = ∑ _p ∈ G, a := by simp
      _ ≤ ∑ p ∈ G, g p := sum_le_sum fun p hp => by simpa [g, hp] using ha p hp
      _ = ∑ p ∈ P, g p := sum_subset hG fun p _ hp => by simp [g, hp]

variable {α β : Type*}

/-- Put the full spatial average innermost, keeping both vertex weights until
this exchange is made. -/
private lemma cut_reorder (Z : Finset ι) (M : Finset α) (S : Finset β)
    (u : ι → α → ℂ) (A : ι → α → β → ℂ) :
    (𝔼 z ∈ Z, 𝔼 m ∈ M, u z m * (𝔼 n ∈ S, A z m n)) =
      𝔼 p ∈ M ×ˢ S, 𝔼 z ∈ Z, u z p.1 * A z p.1 p.2 := by
  simp_rw [mul_expect]
  rw [expect_product M S, expect_comm Z M]
  apply expect_congr rfl; intro m _; exact expect_comm ..

/-- Two simultaneous peaks per edge give a single weighted cut. The complex
edge scalar is common to the two frequencies and independent of `z`; the
frequencies themselves need not separate. `u` depends only on `(z,m)` and `v`
only on `(z,n)`. The two factors `N/len` come from independent coordinates.

`η` may be the displayed lower bound itself. Downstream rectangle extraction
can take `0 < η` to discard the empty-graph or zero-peak case. -/
theorem exists_cut (M : Finset α) (S : Finset β) (G : Finset (α × β))
    (hM : M.Nonempty) (hS : S.Nonempty) (hG : G ⊆ M ×ˢ S)
    {Y B : ℕ} (hN : 0 < rootN Y) (fp fm : Wave)
    (hfp : Supported Y fp) (hfm : Supported Y fm) (hup : UnitBound fp) (hum : UnitBound fm)
    (Hp Hm : α → ℤ) (Kp Km : β → ℤ)
    (hKp : ∀ n ∈ S, |Kp n| ≤ (B : ℤ)) (hKm : ∀ n ∈ S, |Km n| ≤ (B : ℤ))
    (tp tm : α → β → ℝ) {s η : ℝ} (hs : 0 ≤ s)
    (hp : ∀ m n, (m,n) ∈ G → s ≤ ‖W Y fp (Hp m + Kp n) (tp m n)‖)
    (hm : ∀ m n, (m,n) ∈ G → s ≤ ‖W Y fm (Hm m + Km n) (tm m n)‖)
    (hη : η ≤ (G.card : ℝ) / ((M.card : ℝ) * S.card) * s^2 *
      ((rootN Y : ℝ) / (len Y B : ℝ))^2) :
    ∃ (w : α → β → ℂ) (u : ℤ × ℤ → α → ℂ) (v : ℤ × ℤ → β → ℂ),
      (∀ m n, (m,n) ∉ G → w m n = 0) ∧ (∀ m n, ‖w m n‖ ≤ 1) ∧
      (∀ z m, ‖u z m‖ ≤ 1) ∧ (∀ z n, ‖v z n‖ ≤ 1) ∧
      η ≤ ‖𝔼 z ∈ interval Y B ×ˢ interval Y B, 𝔼 m ∈ M,
        u z m * (𝔼 n ∈ S, v z n * (w m n * Dirichlet.e (tp m n * (z.1 : ℝ)) *
          Dirichlet.e (tm m n * (z.2 : ℝ))))‖ := by
  classical
  let q := (rootN Y : ℝ) / (len Y B : ℝ)
  have hl : (0 : ℝ) ≤ len Y B := by exact_mod_cast (len_pos Y B).le
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hl
  let c := fun p : α × β => shifted Y B fp (Hp p.1) (Kp p.2) (tp p.1 p.2) *
    shifted Y B fm (Hm p.1) (Km p.2) (tm p.1 p.2)
  have hbound : ∀ p ∈ G, s^2 * q^2 ≤ ‖c p‖ := by
    rintro ⟨m,n⟩ he
    have hn : n ∈ S := (mem_product.mp (hG he)).2
    dsimp only [c]
    rw [norm_mul, norm_shifted hN hfp _ _ (hKp _ hn) _, norm_shifted hN hfm _ _ (hKm _ hn) _]
    rw [show s^2 * q^2 = (q * s) * (q * s) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hp _ _ he) hq)
      (mul_le_mul_of_nonneg_left (hm _ _ he) hq) (mul_nonneg hq hs) (mul_nonneg hq (norm_nonneg _))
  obtain ⟨w, hw₀, hw₁, hw⟩ := align (M ×ˢ S) G (hM.product hS) hG c (s^2 * q^2) hbound
  let u := fun (z : ℤ × ℤ) (m : α) => fp (z.1 + Hp m) * fm (z.2 + Hm m)
  let v := fun (z : ℤ × ℤ) (n : β) => star (fp (z.1 - Kp n)) * star (fm (z.2 - Km n))
  refine ⟨fun m n => w (m,n), u, v, fun m n => hw₀ (m,n), fun m n => hw₁ (m,n), ?_, ?_, ?_⟩
  · intro z m; dsimp only [u]; rw [norm_mul]
    exact mul_le_one₀ (hup _) (norm_nonneg _) (hum _)
  · intro z n; dsimp only [v]; rw [norm_mul, norm_star, norm_star]
    exact mul_le_one₀ (hup _) (norm_nonneg _) (hum _)
  · have htensor (p : α × β) :
        w p * c p = 𝔼 z ∈ interval Y B ×ˢ interval Y B,
          u z p.1 * (v z p.2 * (w p * Dirichlet.e (tp p.1 p.2 * (z.1 : ℝ)) *
            Dirichlet.e (tm p.1 p.2 * (z.2 : ℝ)))) := by
      dsimp only [c, shifted]
      rw [expect_mul_expect, expect_product, mul_expect]
      apply expect_congr rfl; intro x _
      rw [mul_expect]
      apply expect_congr rfl; intro y _
      dsimp only [u, v]; ring
    have heval : (𝔼 z ∈ interval Y B ×ˢ interval Y B, 𝔼 m ∈ M,
        u z m * (𝔼 n ∈ S, v z n * (w (m,n) * Dirichlet.e (tp m n * (z.1 : ℝ)) *
          Dirichlet.e (tm m n * (z.2 : ℝ))))) = 𝔼 p ∈ M ×ˢ S, w p * c p := by
      rw [cut_reorder]
      exact expect_congr rfl fun p _ => (htensor p).symm
    rw [heval]
    apply hη.trans
    simpa only [q, card_product, Nat.cast_mul, mul_assoc] using hw

end E773.WigCut

#print axioms E773.WigCut.shifted_eq
#print axioms E773.WigCut.norm_shifted
#print axioms E773.WigCut.exists_cut
