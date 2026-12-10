import Submission.E773.PhysicalEnergy14
import Submission.E773.RoundHits14
import Submission.E773.BSG

/-! # From three genuine Wigner branch hits per label to synchronized rich pieces

The common mesh is deterministic and the BSG, hereditary energy, nearest-grid and
physical Lipschitz bounds here are the verified E773 theorems. No hypotheses about
a piece oracle, an energy bound or a clipping of the physical input are needed.
-/
namespace E773.Selection14
noncomputable section
open Finset
set_option linter.style.openClassical false
open scoped Classical Pointwise
set_option exponentiation.threshold 4096
set_option maxRecDepth 5000

/-- Physical Wigner values on *the selected points themselves*. -/
def Rich (N J : ℕ) (f : RF) (S : Finset Plane) : Prop :=
  ∀ z ∈ S, 1/(J:ℝ) ≤ ‖W N f z.1 z.2‖

private lemma round_slot {l K : ℕ} (R : Finset Label) (t : Label → T) (c : Ang → ℤ) (f : RF)
    (hN : 0 < bigN l) (hK : 2 ≤ K) (hf : supp (box (bigN l)) f) (h₂ : l2sq (bigN l) f ≤ 1)
    (hm : ∀ y ∈ R, c y.1 * y.2 ∈ box (bigN l))
    (hr : ∀ y ∈ R, 1/(K:ℝ) ≤ ‖W (bigN l) f (c y.1 * y.2) (c y.1 • t y)‖) :
    ∃ s : Slot l (K^5) (16*K*bigN l) R c t, Rich (bigN l) (2*K) f (R.image (placed c s.freq)) := by
  let N := bigN l
  let P := 16*K*N
  let q := fun y : Label => RoundHits14.roundT P (c y.1 • t y)
  have hk₀ : 0<K := by omega
  have hp₀ : 0<P := by dsimp [P,N]; positivity
  have hp : 2*N<P := Nat.mul_lt_mul_of_pos_right (by omega : 2<16*K) hN
  have hj : 16*K ≤ K^5 := calc
    _ ≤ K^4*K := Nat.mul_le_mul_right _ ((show 16 ≤ 2^4 by decide).trans (Nat.pow_le_pow_left hK 4))
    _ = _ := (pow_succ ..).symm
  have hrounded : ∀ y ∈ R, 1/((2*K:ℕ):ℝ) ≤ ‖W N f (c y.1 * y.2) (q y)‖ := by
    intro y hy
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      RoundHits14.W_roundT_hit (N:=N) (P:=P) hN hk₀ le_rfl hf h₂ (hr y hy)
  have he := hereditary_of_W_grid (K:=K^5) (by omega) hp (Nat.mul_le_mul_right _ hj) hf h₂ R
    (placed c q) (fun y hy => ⟨hm y hy, RoundHits14.nsmul_roundT hp₀ _,
      le_trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2*K ≤ K^5))) (hrounded y hy)⟩)
  refine ⟨⟨q,hm,fun y _ => ?_,he⟩,?_⟩
  · simpa only [Int.cast_natCast] using RoundHits14.roundT_close hp₀ (c y.1 • t y)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hrounded y hy

private lemma smaller_lags {N : ℕ} {a : Ang} {k : ℤ} (he : 0 < a.2) (hde : a.2 < a.1)
    (hd : D a * k ∈ box N) : U a * k ∈ box N ∧ V a * k ∈ box N := by
  have ha : 0 < a.1 := he.trans hde
  have hp : 0 ≤ D a := by unfold D; positivity
  have hu : 0 ≤ U a := by unfold U; nlinarith [mul_nonneg (sub_nonneg.mpr hde.le) (by omega : 0≤a.1+a.2)]
  have hv : 0 ≤ V a := by unfold V; positivity
  have hdu : U a ≤ D a := by unfold U D; linarith [sq_nonneg a.2]
  have hdv : V a ≤ D a := by unfold V D; nlinarith [sq_nonneg (a.1-a.2)]
  have h0 := abs_le.mpr (mem_Icc.mp hd)
  rw [abs_mul,abs_of_nonneg hp] at h0
  apply And.intro <;> apply mem_Icc.mpr <;> apply abs_le.mp
  · rw [abs_mul,abs_of_nonneg hu]; exact (mul_le_mul_of_nonneg_right hdu (abs_nonneg _)).trans h0
  · rw [abs_mul,abs_of_nonneg hv]; exact (mul_le_mul_of_nonneg_right hdv (abs_nonneg _)).trans h0

/-- End of the hybrid label extraction. `hits` uses ONE common t for the three
physical (D,U,V) observations at each label and has the actual (+,−,−) signs. -/
theorem physical_pieces {l K : ℕ} (B : PrimeBand l) (R : Finset Label)
    (fD fU fV : RF) (hl : 2 ≤ l) (hK : 2 ≤ K) (hR : R ⊆ B.angles ×ˢ kBox l)
    (hnk : ∀ y ∈ R, y.2 ≠ 0) (hd : bigN l ≤ K * R.card)
    (hdiv : ∀ n : ℕ, n ≤ 100*(bigN l)^10 → n.divisors.card ≤ K)
    (hg : ∀ y ∈ R, 0<y.1.2 ∧ y.1.2<y.1.1 ∧ y.1.1≤(short l:ℤ) ∧
        (height l:ℤ)≤(K:ℤ)*U y.1 ∧ (height l:ℤ)≤(K:ℤ)*V y.1 ∧ IsCoprime (U y.1) (V y.1))
    (hsD : supp (box (bigN l)) fD) (hsU : supp (box (bigN l)) fU) (hsV : supp (box (bigN l)) fV)
    (hbD : l2sq (bigN l) fD ≤ 1) (hbU : l2sq (bigN l) fU ≤ 1) (hbV : l2sq (bigN l) fV ≤ 1)
    (hm : ∀ y ∈ R, D y.1 * y.2 ∈ box (bigN l))
    (hits : ∀ y ∈ R, ∃ t : T,
       1/(K:ℝ) ≤ ‖W (bigN l) fD (D y.1 * y.2) (D y.1 • t)‖ ∧
       1/(K:ℝ) ≤ ‖W (bigN l) fU (U y.1 * y.2) (-(U y.1 • t))‖ ∧
       1/(K:ℝ) ≤ ‖W (bigN l) fV (V y.1 * y.2) (-(V y.1 • t))‖) :
    ∃ X Y Z : Piece (bigN l) (K^2500), syncData l (K^2500) (16*K*bigN l) X.pts Y.pts Z.pts ∧
      Rich (bigN l) (2*K) fD X.pts ∧ Rich (bigN l) (2*K) fU Y.pts ∧ Rich (bigN l) (2*K) fV Z.pts := by
  classical
  let t (y : Label) : T := if hy : y ∈ R then (hits y hy).choose else 0
  have ht (y : Label) (hy : y ∈ R) := (hits y hy).choose_spec
  have ht' (y : Label) (hy : y ∈ R) : t y = (hits y hy).choose := dif_pos hy
  have hN : 0 < bigN l := pow_pos (by omega : 0<l) _
  have hmu (y : Label) (hy : y ∈ R) := smaller_lags (hg y hy).1 (hg y hy).2.1 (hm y hy)
  obtain ⟨d,dr⟩ := round_slot R t D fD hN hK hsD hbD hm (fun y hy => by rw [ht' y hy]; exact (ht y hy).1)
  obtain ⟨u,ur⟩ := round_slot R t U fU hN hK hsU hbU (fun y hy => (hmu y hy).1)
    (fun y hy => by rw [ht' y hy,← RoundHits14.norm_W_neg_frequency]; exact (ht y hy).2.1)
  obtain ⟨v,vr⟩ := round_slot R t V fV hN hK hsV hbV (fun y hy => (hmu y hy).2)
    (fun y hy => by rw [ht' y hy,← RoundHits14.norm_W_neg_frequency]; exact (ht y hy).2.2)
  have hk : K ≤ K^5 := Nat.le_self_pow (by decide) K
  have hkz : (K:ℤ) ≤ (K^5:ℕ) := by exact_mod_cast hk
  have hsg (y : Label) (hy : y ∈ R) : 0 < y.1.2 ∧ y.1.2 < y.1.1 ∧ y.1.1 ≤ (short l:ℤ) ∧
      (height l:ℤ) ≤ ((K^5:ℕ):ℤ)*U y.1 ∧ (height l:ℤ) ≤ ((K^5:ℕ):ℤ)*V y.1 ∧ IsCoprime (U y.1) (V y.1) := by
    obtain ⟨he,hde,hs,hu,hv,hc⟩ := hg y hy
    have ha := (mem_product.mp (hR hy)).1
    exact ⟨he,hde,hs,hu.trans (mul_le_mul_of_nonneg_right hkz (TimeMultiplicity14.slot_pos B ha (.inr (.inl rfl))).le),
      hv.trans (mul_le_mul_of_nonneg_right hkz (TimeMultiplicity14.slot_pos B ha (.inr (.inr rfl))).le),hc⟩
  obtain ⟨X,Y,Z,hS,hX,hY,hZ⟩ := pieces_and_sync B R t (E773.bsg_of_energy (G:=Plane)) hl
    (hK.trans hk) hR hnk (hd.trans (Nat.mul_le_mul_right _ hk)) (fun n hn => (hdiv n hn).trans hk) hsg d u v
  have hc : (K^5)^500=K^2500 := (pow_mul K 5 500).symm
  rw [← hc]
  exact ⟨X,Y,Z,hS,fun _ h => dr _ (hX h),fun _ h => ur _ (hY h),fun _ h => vr _ (hZ h)⟩

end
end E773.Selection14
