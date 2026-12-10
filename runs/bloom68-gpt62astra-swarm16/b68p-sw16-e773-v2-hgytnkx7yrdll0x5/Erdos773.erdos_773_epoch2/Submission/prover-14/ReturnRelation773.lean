import Submission.RayHost773
import Submission.ReturnBox773
import Submission.ReturnArc773

/-! # Uniform coefficient-sensitive relations from rich rays
The shift window is scaled separately at the *actual height* of each tested
relation. The return centers belong to one bounded vertical fiber of an
iterated sum-difference host. This supplies actual `ShortRelations` input for
the radix interpolation, with bounds polynomial in the envelope for fixed
arity, host depth and aspect exponent. -/
namespace Erdos773.ReturnRelation
open Finset RadixSlope773 RayHost
open scoped Pointwise

def packetCap (C K j n : ℕ) := ((2*C+3)*K)^n * K^(2*(2*j*n)+2)

def relCost (C K j n : ℕ) := 128 * n * packetCap C K j n ^ 2

/-- Produce a real-torus short relation from the original, independent dense
ray sets. There need not be a shared dense set of ray multipliers. -/
theorem amplified {n j C K D : ℕ} {w : ℝ}
    {Y : Finset (ℤ × UnitAddCircle)} {R : Fin n → Finset ℤ} {a c : Fin n → ℤ}
    {θ : Fin n → ℝ} (hK : 0 < K) (hD : 0 < D) (hw : 0 ≤ w)
    (hY : Y.Nonempty) (hdbl : (Y + Y).card ≤ K * Y.card)
    (hfib : ∀ h, (vertFiber Y h).card ≤ K)
    (hbox : ∀ i, R i ⊆ Icc (-((C : ℤ) * D)) ((C : ℤ) * D))
    (hrich : ∀ i, D ≤ K * (R i).card)
    (hhit : ∀ i r, r ∈ R i → ∃ y : ℝ, (r * a i, (y : UnitAddCircle)) ∈ W Y j ∧
       Near (y - (r : ℝ) * θ i) w)
    (hc : c ≠ 0) (hheight : coeffHeight c ≤ D.sqrt) (hsum : ∑ i, c i * a i = 0)
    (hlarge : 16 * packetCap C K j n ^ 2 ≤ D.sqrt)
    (hsmall : (D : ℝ) * (2 * (n : ℝ) * w) ≤ 1 / 32) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 4 * packetCap C K j n ∧
      Near ((s : ℝ) * ∑ i, (c i : ℝ) * θ i)
        (coeffHeight c * ((relCost C K j n : ℝ) * w / D)) := by
  classical
  let Q := coeffHeight c
  let T := D / Q
  let K' := ((2 * C + 3) * K) ^ n
  let Z := liftFiber (W Y (2*j*n)) 0
  have hqbound (i : Fin n) : (c i).natAbs ≤ Q := le_sup (f := fun i => (c i).natAbs) (mem_univ i)
  have hQ : 0 < Q := by
    by_contra! h
    apply hc
    funext i
    have := hqbound i
    simp only [Pi.zero_apply]
    exact Int.natAbs_eq_zero.mp (by omega)
  have hcq (i : Fin n) : |c i| ≤ (Q : ℤ) := by
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (hqbound i))
  have hTQ : T * Q ≤ D := Nat.div_mul_le_self ..
  have hsqrt : D.sqrt ≤ T := (Nat.le_div_iff_mul_le hQ).mpr
    ((Nat.mul_le_mul_left _ hheight).trans (Nat.sqrt_le _))
  have hT : 0 < T := hQ.trans_le (hheight.trans hsqrt)
  have hTK : T ≤ D := Nat.div_le_self ..
  obtain ⟨B,hB,hsize,hret⟩ := ReturnBox.simultaneous n T D Q C K c R hcq hbox hrich hTQ hD hK hT
  have hZ : K' * Z.card ≤ packetCap C K j n := by
    dsimp [packetCap,K',Z]; rw [card_liftFiber]
    exact Nat.mul_le_mul_left _ (card_vertFiber_W_le hY hdbl hfib _ _)
  have hbig : 16 * (K' * Z.card)^2 ≤ T :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hZ _)).trans (hlarge.trans hsqrt)
  have hsmall' : (T : ℝ) * (2 * (n : ℝ)*w) ≤ 1/32 :=
    (mul_le_mul_of_nonneg_right (show (T:ℝ) ≤ D by exact_mod_cast hTK) (by positivity)).trans hsmall
  obtain ⟨s,hs,hsmax,hphase⟩ := ReturnArc.amplify_list (x := ∑ i, (c i : ℝ) * θ i)
    (K := K') (Z := Z) hB hsize hT (by positivity : 0 ≤ 2*(n:ℝ)*w) hbig hsmall'
    (fun t ht => return_near_liftFiber hsum hhit (hret t ht))
  have hDle : D ≤ 2 * T * Q := calc
    D ≤ (T+1)*Q := ((Nat.div_lt_iff_lt_mul hQ).mp (Nat.lt_succ_self T)).le
    _ ≤ (2*T)*Q := Nat.mul_le_mul_right Q (by omega)
  refine ⟨s,hs,hsmax.trans (Nat.mul_le_mul_left _ hZ), hphase.mono ?_⟩
  have hd : (D:ℝ) ≤ 2 * T * Q := by exact_mod_cast hDle
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hD' : (0:ℝ)<D := by exact_mod_cast hD
  have hz : (↑(K' * Z.card) : ℝ) ≤ ↑(packetCap C K j n) := by exact_mod_cast hZ
  change _ ≤ (Q:ℝ)*((relCost C K j n : ℝ)*w/D)
  calc
    _ ≤ 32*(packetCap C K j n : ℝ)^2*(2*(n:ℝ)*w)/T := by gcongr
    _ ≤ _ := by
      rw [relCost]; push_cast
      rw [← mul_div_assoc, div_le_div_iff₀ hT' hD']
      nlinarith only [mul_le_mul_of_nonneg_right hd
        (by positivity : (0:ℝ) ≤ 64 * (packetCap C K j n : ℝ)^2 * n * w)]

/-- Relations uniform over tuples of bases in `A`, including repeated bases
and zero coefficient tuples. `P` may be any numeric envelope of the multiplier
cost and need not be used as the richness/doubling denominator `K`. -/
theorem shortRelations {n j C K D P : ℕ} {w : ℝ} {A : Finset ℤ}
    {Y : Finset (ℤ × UnitAddCircle)} {R : ℤ → Finset ℤ} {θ : ℤ → ℝ}
    (hK : 0 < K) (hP : 0 < P) (hD : 0 < D) (hw : 0 ≤ w)
    (hY : Y.Nonempty) (hdbl : (Y + Y).card ≤ K * Y.card)
    (hfib : ∀ h, (vertFiber Y h).card ≤ K)
    (hbox : ∀ a ∈ A, R a ⊆ Icc (-((C : ℤ) * D)) ((C : ℤ) * D))
    (hrich : ∀ a ∈ A, D ≤ K * (R a).card)
    (hhit : ∀ a ∈ A, ∀ r ∈ R a, ∃ y : ℝ, (r*a, (y : UnitAddCircle)) ∈ W Y j ∧
       Near (y - (r : ℝ) * θ a) w)
    (hbudget : 4 * packetCap C K j n ≤ P)
    (hlarge : 16 * packetCap C K j n ^ 2 ≤ D.sqrt)
    (hsmall : (D : ℝ) * (2 * (n : ℝ) * w) ≤ 1/32) :
    ShortRelations A θ n D.sqrt P ((relCost C K j n : ℝ) * w / D) := by
  apply shortRelations_of_max hP (by positivity)
  intro a c ha hc hheight hsum
  obtain ⟨s,hs,hle,hnear⟩ := amplified hK hD hw hY hdbl hfib
    (fun i => hbox _ (ha i)) (fun i => hrich _ (ha i)) (fun i => hhit _ (ha i)) hc
    hheight hsum hlarge hsmall
  exact ⟨s,hs,hle.trans hbudget,hnear⟩

/-- A finite version of the rich-ray slope theorem with all side conditions
explicit. Choose `P ≥ max K (4 * packetCap C K j (16*m+3))`; it and every
size/cost function in this theorem are polynomial in `C,K` for fixed `j,m`. -/
theorem richRay_slope {m j C K H D P : ℕ} {w : ℝ} {A : Finset ℤ}
    {Y : Finset (ℤ × UnitAddCircle)} {R : ℤ → Finset ℤ} {θ : ℤ → ℝ}
    (hA : 2 ≤ A.card) (hm : 0 < m) (hK : 0 < K) (hKle : K ≤ P)
    (hdens : H ≤ K*A.card) (hsize : ∀ a ∈ A, |a|≤(H:ℤ))
    (hcover : H ≤ D^m) (hD : 16 ≤ D) (hw : 0 ≤ w)
    (hY : Y.Nonempty) (hdbl : (Y + Y).card ≤ K * Y.card)
    (hfib : ∀ h, (vertFiber Y h).card ≤ K)
    (hbox : ∀ a ∈ A, R a ⊆ Icc (-((C : ℤ) * D)) ((C : ℤ) * D))
    (hrich : ∀ a ∈ A, D ≤ K * (R a).card)
    (hhit : ∀ a ∈ A, ∀ r ∈ R a, ∃ y : ℝ, (r*a, (y : UnitAddCircle)) ∈ W Y j ∧
       Near (y - (r : ℝ) * θ a) w)
    (hbudget : 4 * packetCap C K j (16*m+3) ≤ P)
    (hlarge : 16 * packetCap C K j (16*m+3) ^ 2 ≤ D.sqrt)
    (hsmall : (D : ℝ) * (2 * ((16*m+3 : ℕ) : ℝ) * w) ≤ 1/32)
    (hsize' : heightFactor (8*m) P ^ 4 ≤ D)
    (hwidth : (slopeCost (8*m) P * relCost C K j (16*m+3) : ℕ) * w < 1) :
    ∃ (S : ℕ) (v : ℝ) (T : Finset ℤ), 0<S ∧ S≤freqCap (8*m) P ∧ T⊆A ∧
      A.card≤P^2*T.card ∧ ∀ a∈T, Near (S*θ a-v*a)
        ((slopeCost (8*m) P * relCost C K j (16*m+3) : ℕ) * w / D) := by
  have hP := hK.trans_le hKle
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := shortRelations hK hP (by omega : 0<D) hw hY hdbl hfib hbox hrich hhit
    hbudget hlarge hsmall
  have hsmall' : (D:ℝ) * slopeCost (8*m) P * ((relCost C K j (16*m+3):ℝ) * w / D) < 1 := by
    rw [Nat.cast_mul] at hwidth
    field_simp [hD']; nlinarith only [hwidth]
  obtain ⟨s,v,b,hs,hsP,hb,hsizeb,hphase⟩ := dense_common_slope_sqrt hA hm hP
    (hdens.trans (Nat.mul_le_mul_right _ hKle)) hsize hcover hD hsize' (by positivity)
    hsmall' hr
  exact ⟨s,v,b,hs,hsP,hb,hsizeb,fun a ha => by convert hphase a ha using 1; push_cast; ring⟩

end Erdos773.ReturnRelation
