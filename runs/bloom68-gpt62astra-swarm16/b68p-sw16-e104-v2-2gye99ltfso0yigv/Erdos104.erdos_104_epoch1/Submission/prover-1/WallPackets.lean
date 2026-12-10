import Submission.WallPrep
import Submission.F96Sweep
noncomputable section
namespace WallPackets
open WallStrands WallCuts QuadStrands WallCircles WallScene WallTrace WallPrep WallDense Finset
open Erdos104.RankSweep Erdos104.F96WallPower
attribute [local instance low] Classical.propDecidable
def coeff (J D : ℕ) : ℕ := 20000000000 * (J+1) * (D+1)^10
def start (J D : ℕ) : ℕ := 32*(J+1)*(D+1)^4
private theorem start_bound (J D : ℕ) : 4*(J+1)*(Drawing.cap D+1) ≤ start J D := by
  simp only [start,Drawing.cap,chartBound_eq]; ring_nf; omega
private theorem coeff_bound (J D : ℕ) : 64*(1+G D)*(32*(J+1)*(Drawing.cap D+1)+1) ≤ coeff J D := by
  simp only [coeff,G,perSite,cutBound,Drawing.cap,chartBound_eq]; ring_nf; omega
private theorem of_slice {μ : Type*} {Y : Drawing μ} {c : Chart} {D n K H L : ℕ} (P : Y.Slice c D)
    (O : P.inp.Output) (hK : 2 ≤ K) (hKN : K ≤ n) (hn : 0 < n)
    (ht : P.inp.T.card ≤ n) (hv : 2*P.inp.V.card ≤ 4*n) (hH : 0<H)
    (hL : 64*(1+G D)*(H+1) ≤ L) (hden : (4*n)^2 ≤ H*P.inp.E.card) :
    Nonempty (Sweep Y.E Y.b Y.a Y.w n L K) := by
  let _ : DecidableEq Pt := fun a b => Classical.propDecidable (a = b)
  have hN : n ≤ 4*n := by omega
  have hHr : (0:ℝ)<H := Nat.cast_pos.mpr hH
  let δ : ℝ := (H:ℝ)⁻¹
  have hδ : 0<δ := inv_pos.mpr hHr
  have hd : δ*((4*n:ℕ):ℝ)^2 ≤ P.inp.E.card := by
    change (H:ℝ)⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ hHr]
    exact_mod_cast hden
  obtain ⟨l,ok⟩ := WallDense.exists_dense_sweep O hK (hKN.trans hN) (ht.trans hN) hv hδ hd
  let blocks := O.m.dense K l 1 (G D) δ
  let own := O.m.owned K l
  let windows := range (P.inp.T.card/K+1)
  let menu := windows.image (anchors P.inp K)
  have hposK : 0<K := by omega
  have hW : width 1 (G D) δ = 32 * G D * H := by
    unfold width δ
    simp only [Nat.cast_one]
    rw [show 32*(1:ℝ)*G D/(H:ℝ)⁻¹ = (32*G D*H:ℕ) by push_cast; simp [div_inv_eq_mul]]
    exact Nat.ceil_natCast _
  have small : 2≤L ∧ 48*H≤L ∧ 4*H≤L ∧ 32*G D*H≤L := by
    ring_nf at hL ⊢; omega
  have geo {e : μ} {b} (he : e ∈ own b) : e ∈ Y.E ∧ Y.a e ∈ anchors P.inp K b.1 ∧
       Y.b e ∈ freeSites O K l b ∧ Y.w e ∈ freeSites O K l b := by
    obtain ⟨heI,ha,hb,hw⟩ := WallDense.owned_geometry O he
    exact ⟨P.E_sub heI, P.anchor e heI ▸ ha, P.b_eq ▸ hb, P.w_eq ▸ hw⟩
  refine ⟨Sweep.of_indexed blocks own menu hposK (fun _ _ _ he => (geo he).1)
    (fun _ _ _ _ h => O.m.owned_disjoint K l h) ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · calc menu.card ≤ windows.card := card_image_le
         _ = P.inp.T.card/K+1 := card_range _
         _ ≤ n+1 := Nat.succ_le_succ ((Nat.div_le_self ..).trans ht)
         _ ≤ 2*n := by omega
         _ ≤ L*n := Nat.mul_le_mul_right n small.1
  · intro W h
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact card_anchors_le P.inp hposK w
  · intro b hb
    have hw : b.1 ∈ windows := (mem_product.mp (O.m.mem_dense.mp hb).1).1
    exact ⟨_,mem_image_of_mem (anchors P.inp K) hw, fun a ha => by
      obtain ⟨e,he,rfl⟩ := mem_image.mp ha; exact (geo he).2.1⟩
  · intro b hb
    have hsub : (own b).image Y.b ⊆ freeSites O K l b := by
      intro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz; exact (geo he).2.2.1
    exact (card_le_card hsub).trans ((dense_block_bounds O hposK hb).2.1.trans
       (Nat.mul_le_mul_right _ (hW ▸ small.2.2.2)))
  · intro b hb
    have hsub : (own b).image Y.w ⊆ freeSites O K l b := by
      intro z hz; obtain ⟨e,he,rfl⟩ := mem_image.mp hz; exact (geo he).2.2.2
    exact (card_le_card hsub).trans ((dense_block_bounds O hposK hb).2.1.trans
       (Nat.mul_le_mul_right _ (hW ▸ small.2.2.2)))
  · intro b hb
    have hm := (dense_block_bounds O hposK hb).2.2
    have he : (K:ℝ)^2 ≤ (48*(H:ℝ))*((own b).card:ℝ) := calc
      _ = (48*(H:ℝ))*(δ/48*(K:ℝ)^2) := by unfold δ; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
    exact (show K^2 ≤ 48*H*(own b).card by exact_mod_cast he).trans (Nat.mul_le_mul_right _ small.2.1)
  · have hh := (retained_mass O ok).2
    calc n^2 ≤ H*P.inp.E.card := (Nat.pow_le_pow_left hN 2).trans hden
         _ ≤ H*(4*K^2*blocks.card) := Nat.mul_le_mul_left H hh
         _ = 4*H*K^2*blocks.card := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small.2.2.1)
theorem sweep {μ : Type*} (Y : Drawing μ) (p : Poly) {D n J K : ℕ} (hp : p ≠ 0)
    (hD : p.totalDegree ≤ D) (hz : ∀ e ∈ Y.E, WallCuts.read p (Y.a e) = 0)
    (ha : Y.A.card ≤ n) (hv : Y.V.card ≤ 2*n) (hm : n^2 ≤ J*Y.E.card)
    (hlarge : start J D ≤ n) (hK : 2 ≤ K) (hKN : K ≤ n) :
    Nonempty (Sweep Y.E Y.b Y.a Y.w n (coeff J D) K) := by
  let B := Drawing.cap D+1
  have h4 : 4*(J+1)*B ≤ n := (start_bound J D).trans hlarge
  have hB : B ≤ n := (Nat.le_mul_of_pos_left B (by positivity : 0 < 4*(J+1))).trans h4
  have hJ : 4*J+4 ≤ n := by have := Nat.le_mul_of_pos_right (4*(J+1)) (by dsimp [B]; omega : 0 < B); omega
  have hn : 0<n := by omega
  have hrest : 2*J*(Y.A.card+Drawing.cap D) ≤ n^2 := calc
    _ ≤ 2*J*(2*n) := Nat.mul_le_mul_left _ (by dsimp [B] at hB; omega)
    _ = (4*J)*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (sq _).symm
  have hn2 : 0 < n^2 := Nat.pow_pos hn
  have hnot : ¬Y.E.card ≤ Y.A.card + Drawing.cap D := by
    intro h; have h₁ := Nat.mul_le_mul_left J h; nlinarith only [hm,hrest,h₁,hn2]
  obtain ⟨c,P,hP⟩ := (Y.small_or_sweep p hp hD hz).resolve_left hnot
  let H := 32*(J+1)*B
  have hmass : (4*n)^2 ≤ H*P.inp.E.card := by
    have hsplit := hm.trans (Nat.mul_le_mul_left J hP)
    have hcore : n^2 ≤ 2*J*(Drawing.cap D)*P.inp.E.card := by nlinarith only [hrest,hsplit]
    change (4*n)^2 ≤ 32*(J+1)*(Drawing.cap D+1)*P.inp.E.card
    nlinarith only [hcore]
  obtain ⟨O⟩ := P.inp.exists_output
  exact of_slice (H:=H) P O hK hKN hn (P.T_cap.trans ha) (by rw [P.V_eq]; omega) (by dsimp [H,B]; positivity)
    (coeff_bound J D) hmass
end WallPackets
