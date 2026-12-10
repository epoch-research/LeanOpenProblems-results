import Submission.MatchingRows
import Submission.RoundCard

/-! # Rounding a separated, almost closed finite set to a two-power scale -/

namespace E713.Scale

open Finset
open scoped Classical

variable {U : Type*} [Group U]

private theorem d_div_mul (m : BiDist U) (g x y : U) :
    m.d g (y * x⁻¹) = m.d (g * x) y := by
  simpa only [inv_mul_cancel_right] using (m.mul_right x g (y * x⁻¹)).symm

private theorem quotient_data (m : BiDist U) (A B : Finset U) (H : ℕ) (eps : ℝ)
    (heps : 0 ≤ eps) (hH : 6 * H < A.card) (hBA : B ⊆ A) (hB : A.card ≤ B.card + H)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 45 * eps < m.d x y)
    (M : ∀ z : ↥B, PartialMatch m A z.val eps)
    (hM : ∀ z : ↥B, A.card ≤ (M z).edges.card + H) :
    ∃ (N : NearGroup m) (P : ∀ g : ↥N.E, PartialMatch m A g.val (eps + eps)),
      N.D = 4 * eps ∧ (∀ g : ↥N.E, A.card ≤ (P g).edges.card + 2 * H) ∧
      ∀ z ∈ B, ∃ g : ↥N.E, m.d z g.val ≤ eps := by
  let E := (B ×ˢ B).image (fun q : U × U ↦ q.1 * q.2⁻¹)
  have quotient_mem {z w : U} (hz : z ∈ B) (hw : w ∈ B) : z * w⁻¹ ∈ E :=
    mem_image.mpr ⟨(z,w), mem_product.mpr ⟨hz,hw⟩, rfl⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  have h₁ : (1:U) ∈ E := by simpa using quotient_mem hb hb
  have hinv {g : U} (hg : g ∈ E) : g⁻¹ ∈ E := by
    obtain ⟨⟨z,w⟩, hp, rfl⟩ := mem_image.mp hg
    obtain ⟨hz,hw⟩ := mem_product.mp hp
    simpa only [mul_inv_rev, inv_inv] using quotient_mem hw hz
  have hP' (g : ↥E) : ∃ P : PartialMatch m A g.val (eps+eps), A.card ≤ P.edges.card + 2 * H := by
    rcases g with ⟨g,hg⟩
    obtain ⟨⟨z,w⟩, hp, rfl⟩ := mem_image.mp hg
    obtain ⟨hz,hw⟩ := mem_product.mp hp
    let i : ↥B := ⟨z,hz⟩
    let j : ↥B := ⟨w,hw⟩
    refine ⟨(M i).comp (M j).symm, ?_⟩
    have h := (M i).comp_card (M j).symm
    rw [PartialMatch.symm_card] at h
    dsimp only at h ⊢
    have := hM i; have := hM j
    omega
  choose P hP using hP'
  have hgap (g k : ↥E) (h : m.d g.val k.val ≤ 10 * (4 * eps)) : m.d g.val k.val ≤ 4 * eps := by
    obtain ⟨p,hp,q,hq,hi⟩ := (P g).shared (P k) (by have := hP g; have := hP k; omega)
    have hpeq := (P g).bound p hp
    have hqeq := (P k).bound q hq
    rw [← hi] at hqeq
    have hout : p.2.val = q.2.val := by
      by_contra hne
      have worse := hsep p.2.val p.2.prop q.2.val q.2.prop hne
      have path := m.path_le p.2.val (g.val * p.1.val) (k.val * p.1.val) q.2.val
      rw [m.mul_right, m.symm p.2.val (g.val * p.1.val)] at path
      linarith
    have path := m.triangle (g.val * p.1.val) p.2.val (k.val * p.1.val)
    rw [m.mul_right, m.symm p.2.val (k.val * p.1.val), hout] at path
    rw [hout] at hpeq
    linarith
  have hmul (g k : ↥E) : ∃ z ∈ E, m.d (g.val*k.val) z ≤ 4*eps := by
    let Q := (P g).comp (P k)
    have hQ : 2 * H < Q.edges.card := by
      have := (P g).comp_card (P k); have := hP g; have := hP k
      dsimp only [Q]; omega
    obtain ⟨p,hp,hx,hy⟩ := Q.cross_good hBA (show A.card - B.card ≤ H by omega) hQ
    refine ⟨p.2.val * p.1.val⁻¹, quotient_mem hy hx, ?_⟩
    rw [d_div_mul]; linarith only [Q.bound p hp]
  let N : NearGroup m := {
    E := E, D := 4 * eps, D_nonneg := by positivity, one_mem := h₁, inv_mem := hinv
    gap := fun {x y} hx hy ↦ hgap ⟨x,hx⟩ ⟨y,hy⟩
    close_mul := fun {x y} hx hy ↦ hmul ⟨x,hx⟩ ⟨y,hy⟩ }
  refine ⟨N,P,rfl,hP,?_⟩
  intro z hz
  let i : ↥B := ⟨z,hz⟩
  obtain ⟨p,hp,hx,hy⟩ := (M i).cross_good hBA (show A.card - B.card ≤ H by omega)
    (show 2 * H < (M i).edges.card by have := hM i; omega)
  exact ⟨⟨_, quotient_mem hy hx⟩, (d_div_mul m z p.1.val p.2.val) ▸ (M i).bound p hp⟩

/-- Most products decoding to nearby elements of `A` forces its size close to a power of two,
if `A` is separated and all of its elements are approximate involutions. -/
theorem rounding_pow (m : BiDist U) (A : Finset U) {eps lam : ℝ}
    (heps : 0 ≤ eps) (hA : 0 < A.card) (hlam : 0 < lam) (hsmall : lam ≤ 1/100)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 45*eps < m.d x y)
    (hsq : ∀ x ∈ A, m.d (x*x) 1 ≤ 4*eps)
    (hbad : (((A ×ˢ A).filter (fun p ↦ ¬ ∃ w ∈ A, m.d (p.1 * p.2) w ≤ eps)).card : ℝ) ≤
      lam^2 * (A.card : ℝ)^2) :
    ∃ k : ℕ, (1-lam)*(A.card:ℝ) ≤ (2:ℝ)^k ∧ (1-2*lam)*(2:ℝ)^k ≤ (A.card:ℝ) := by
  obtain ⟨B,H,hBA,hHr,hB,hgood⟩ := exists_matching_rows m A heps hA hlam (by linarith)
    (fun x hx y hy hne ↦ by linarith only [hsep x hx y hy hne,heps]) hbad
  have hH : 100 * H ≤ A.card := by
    have : (100:ℝ) * (H:ℝ) ≤ (A.card:ℝ) := by
      linarith only [hHr, mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg A.card)]
    exact_mod_cast this
  have hMs (z : ↥B) : ∃ M : PartialMatch m A z.val eps, A.card ≤ M.edges.card + H := by
    obtain ⟨e,h₁,h₂,h₃,h₄⟩ := hgood z.val z.prop
    exact ⟨⟨e,h₁,h₂,h₃⟩,h₄⟩
  choose M hM using hMs
  obtain ⟨N,P,hD,hP,hnear⟩ := quotient_data m A B H eps heps (by omega) hBA hB hsep M hM
  obtain ⟨k,hk,hk'⟩ := rounded_card_pow m A B H eps N P heps hD hA hH hBA hB hsep hsq hP hnear
  have hkℝ : (B.card:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hk
  have hBℝ : (A.card:ℝ) ≤ (B.card:ℝ) + (H:ℝ) := by exact_mod_cast hB
  refine ⟨k, by linarith, ?_⟩
  have hk₂ : (2:ℝ)^k * ((A.card:ℝ) - 2*(H:ℝ)) ≤ (A.card:ℝ)^2 := by
    have h' : (((2^k * (A.card - 2*H)) : ℕ):ℝ) ≤ ((A.card^2:ℕ):ℝ) := by exact_mod_cast hk'
    simpa only [Nat.cast_mul, Nat.cast_sub (show 2*H≤A.card by omega), Nat.cast_pow, Nat.cast_ofNat] using h'
  have hc : 0 < (A.card:ℝ) := by exact_mod_cast hA
  apply le_of_mul_le_mul_right (a := (A.card:ℝ)) (by
    nlinarith only [hk₂, mul_le_mul_of_nonneg_left hHr (show 0≤(2:ℝ)^k by positivity)]) hc

end E713.Scale
