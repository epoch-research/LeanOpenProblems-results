import Submission.WireRectExcise
import Submission.WireNumerics

/-! # The local certificate of an actual high-band rectangle

The local ranks are taken in the new rectangle. We retain arms at *half*
the nominal cutoffs, so every retained arm has both ranks strictly below
those used by `WireNumerics.Cert`. All masses are actual finset counts.
-/

namespace Erdos713.WireRect

open Finset SimpleGraph Real WireNumerics
open scoped Classical

variable {X : Type*} (G : SimpleGraph X) [DecidableRel G.Adj] [DecidableEq X]

/-- The actual retained family, with the X-pair rank capped in the Y shore
and vice versa. Notice the opposite order of the two cutoffs in `Cert`. -/
noncomputable abbrev localLowArms (U V : Finset X) (n : ℝ) :=
  loArms G U V (n^(0.30:ℝ)/2) (n^(0.15:ℝ)/2)

theorem localLowArms_strict {U V : Finset X} {n : ℝ} (hn : 0 < n)
    {a : (X × X) × (X × X)} (ha : a ∈ localLowArms G U V n) :
    (rank G V a.1.1 a.2.1 : ℝ) < n^(0.30:ℝ) ∧ (rank G U a.1.2 a.2.2 : ℝ) < n^(0.15:ℝ) := by
  obtain ⟨hs,hr⟩ := (mem_filter.mp ha).2
  exact ⟨hs.trans_lt (half_lt_self (rpow_pos_of_pos hn _)),
    hr.trans_lt (half_lt_self (rpow_pos_of_pos hn _))⟩

/-- This is the graph layer's strict-cutoff version of the numerical error
polynomial. Use `T = 4*t` (twice the actual right-degree cap) and twice the
actual hereditary coefficient. No inflation of the left degrees is needed. -/
theorem strict_dyadic_excision {U V : Finset X} {c D t r s : ℝ}
    (hc : IsCapped G c U V) (hc0 : 0 ≤ c) (hD : 0 < D) (ht : 0 < t) (hs : 0 < s)
    (hU : (U.card : ℝ) ≤ D) (hx : ∀ x ∈ U, ((nb G V x).card : ℝ) ≤ D)
    (hy : ∀ y ∈ V, ((nb G U y).card : ℝ) ≤ 2*t)
    (hgap : (2*c)*(4*t)^(1/2:ℝ) < r) (hsize : (4*t)*D/s ≤ D) :
    ((arms G U V).card : ℝ) ≤ (loArms G U V (s/2) (r/2)).card +
      ((((e G U V).card : ℝ)/t)*(4*t)^3 + (2*c)*D^3*((4*t)*D/s)^(1/2:ℝ)) := by
  rw [← sqrt_eq_rpow] at hgap ⊢
  have hsr : 4*t ≤ s := le_of_mul_le_mul_right ((div_le_iff₀ hs).mp hsize |>.trans_eq (mul_comm _ _)) hD
  have hg : c * sqrt (2*t) ≤ r/2 := by
    have hsqrt := sqrt_le_sqrt (show 2*t ≤ 4*t by linarith)
    linarith only [mul_le_mul_of_nonneg_left hsqrt hc0,hgap]
  have hr : 0 ≤ r/2 := (mul_nonneg hc0 (sqrt_nonneg _)).trans hg
  have hsq := pow_le_pow_left₀ (mul_nonneg hc0 (sqrt_nonneg _)) hg 2
  rw [mul_pow,sq_sqrt (by positivity)] at hsq
  have h := arms_le_loArms_add_excisions G (z := s/2) hc hc0 (by positivity) hr (by linarith only [hsr]) hsq hU hx hy
  have herr₁ : ((e G U V).card : ℝ) * (2*t)^2 ≤ (((e G U V).card : ℝ)/t)*(4*t)^3 := by
    field_simp
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (e G U V).card) (pow_nonneg ht.le 3)]
  have ratio : D*(2*t)/(s/2) = (4*t)*D/s := by rw [div_div_eq_mul_div]; ring
  rw [ratio] at h
  have herr₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show c ≤ 2*c by linarith) (pow_nonneg hD.le 3)) (sqrt_nonneg ((4*t)*D/s))
  linarith only [h,herr₁,herr₂]

private theorem local_budgets {n A K : ℝ} (hK : 0 < K) (b : Budget n A K 0.00005) :
    Budget n (2*A^3) K 0.001 ∧ Budget n (4*A^3) K 0.001 := by
  have a1 : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans b.large
  have a0 := zero_lt_one.trans_le a1
  have a3 : A ≤ A^3 := le_self_pow₀ a1 (by decide)
  have a2 : A ≤ 2*A^3 := by linarith
  have a24 : 2*A^3 ≤ 4*A^3 := by linarith
  have n0 := (zero_lt_one.trans b.base).le
  have top : 4*A^3 ≤ n^(0.001:ℝ) := calc
    4*A^3 ≤ A*A^3 := mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 16).trans b.large) (by positivity)
    _ = A^4 := by ring
    _ ≤ (n^(0.00005:ℝ))^4 := pow_le_pow_left₀ a0.le b.loss 4
    _ = n^((0.00005:ℝ)*4) := (rpow_mul_natCast n0 _ 4).symm
    _ ≤ _ := rpow_le_rpow_of_exponent_le b.base.le (by norm_num)
  exact ⟨⟨b.base,b.large.trans a2,a24.trans top,b.density.trans (mul_le_mul_of_nonneg_right a2 hK.le)⟩,
    ⟨b.base,b.large.trans (a2.trans a24),top,b.density.trans (mul_le_mul_of_nonneg_right (a2.trans a24) hK.le)⟩⟩

/-- A numerical box with graph witnesses. `U,V` are the two *new* shores; the
parameter `A` is an arbitrary common loss allowance, not a shore. In particular
`B.P` is an equality, not an assumed lower bound on an unrelated arm count. -/
structure LocalBandCert (U V : Finset X) (n A K C d t : ℝ) (B : Box) : Prop where
  U_eq : B.U = (U.card : ℝ)
  V_eq : B.V = (V.card : ℝ)
  dx_eq : B.dx = C*d
  dy_eq : B.dy = 2*t
  P_eq : B.P = ((localLowArms G U V n).card : ℝ)
  left_degrees : ∀ x ∈ U, ((nb G V x).card : ℝ) ≤ B.dx
  right_degrees : ∀ y ∈ V, ((nb G U y).card : ℝ) ≤ B.dy
  strict_ranks : ∀ a ∈ localLowArms G U V n,
    (rank G V a.1.1 a.2.1 : ℝ) < n^(0.30:ℝ) ∧ (rank G U a.1.2 a.2.2 : ℝ) < n^(0.15:ℝ)
  loss_ge : A ≤ 4*A^3
  budget : Budget n (4*A^3) K 0.001
  localized : Localized B (4*A^3) d t
  cert : Cert B n (4*A^3) (n^(0.15:ℝ)) (n^(0.30:ℝ)) 0.69 1.458

/-- The paid high-band outcome, in either orientation. The only original
degree bound not already encoded by `H` is on the old *second* shore. The
common allowance may be made large enough to absorb any fixed/polylogarithmic
loss, subject only to the input budget. No upper `K` or `t` assumption,
backtrack test, excision test, or preliminary low-arm positivity is needed. -/
theorem IsBandRectangle.localCert {P Q U V : Finset X} {u : X} {m : ℕ} {n A K C d t : ℝ}
    (H : IsBandRectangle G P Q (globalRank n K / 2) (C*d) 2 u t U V m) (hw : 0 < m)
    (hcap : IsCapped G (C*K) P Q) (hdeg : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ C*d)
    (hK : 0 < K) (hd : d = K*sqrt n) (b : Budget n A K 0.00005)
    (hCA : C ≤ A) (hpaid : d^2 ≤ A*(m:ℝ)) :
    ∃ B : Box, LocalBandCert G U V n A K C d t B := by
  have n0 := zero_lt_one.trans b.base
  have d0 : 0 < d := hd ▸ by positivity
  have m0 := Nat.cast_pos (α := ℝ).mpr hw
  have t0 := H.threshold_pos
  have tu : t ≤ (U.card : ℝ) := H.left_eq ▸ H.threshold_le_root_degree G hw
  have u0 := t0.trans_le tu
  have v0 := (div_pos m0 (mul_pos t0 zero_lt_two)).trans_le H.right_size.1
  have D0 := u0.trans_le H.left_size
  have C0 := pos_of_mul_pos_left D0 d0.le
  have a1 : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans b.large
  have a0 := zero_lt_one.trans_le a1
  have a3 : A ≤ A^3 := le_self_pow₀ a1 (by decide)
  have a2 : A ≤ 2*A^3 := by linarith only [a3,a0]
  have a24 : 2*A^3 ≤ 4*A^3 := by linarith only [a3,a0]
  have aSq : A^2 ≤ 2*A^3 := (pow_le_pow_right₀ a1 (by decide : 2 ≤ 3)).trans (by linarith only [a3,a0])
  have a2pos : 0 < 2*A^3 := by positivity
  obtain ⟨b2,b4⟩ := local_budgets hK b
  have Tle : 2*t ≤ A*t := mul_le_mul_of_nonneg_right ((by norm_num : (2:ℝ) ≤ 16).trans b.large) t0.le
  have Dle := mul_le_mul_of_nonneg_right hCA d0.le
  have hu := H.left_size.trans Dle
  have hx := H.left_degrees G hdeg
  have hy : ∀ y ∈ V, ((nb G U y).card : ℝ) ≤ 2*t := fun y hy ↦
    (H.right_degrees y hy).2.le.trans_eq (mul_comm _ _)
  have hrect := H.capped G hcap
  -- The old cutoff divided by two still gives the correlated local lower window.
  have htwo : 2 ≤ A*n^(0.0005:ℝ) := ((by norm_num : (2:ℝ) ≤ 16).trans b.large).trans
    (le_mul_of_one_le_right a0.le (one_le_rpow b.base.le (by norm_num)))
  have ht := band_lower hK (b.weaken (by norm_num)) t0 (by
    linarith only [H.cap_lt,mul_le_mul_of_nonneg_right htwo t0.le])
  have hmhi : (m:ℝ) ≤ A^2*d^2 := (H.weight_le G D0.le hdeg).trans (calc
    C*d*(C*d) ≤ (A*d)*(A*d) := mul_le_mul Dle Dle D0.le (mul_nonneg a0.le d0.le)
    _ = A^2*d^2 := by ring)
  have hv : t*(V.card:ℝ) ≤ m := by simpa only [mul_comm] using (le_div_iff₀ t0).mp H.right_size.2
  have hcm := hrect.card_e_le G (mul_nonneg C0.le hK.le) (Subset.rfl : U ⊆ U) (Subset.rfl : V ⊆ V)
  rw [H.edges_eq] at hcm
  have win := band_window hK (b.weaken (by norm_num)) hd ht u0 v0 tu hu hpaid hv (hcm.trans (by
    gcongr))
  -- The conditional density test and both excision tests are now theorems.
  obtain ⟨dense,floor_raw⟩ := local_split_inputs hK (b.weaken (by norm_num)) hd ht u0 v0 m0 tu hu
    H.right_size.2 Dle Tle hpaid
  have cubic := arms_cubic_of_dense G hx hy (by simpa only [H.edges_eq,mul_assoc] using dense)
  rw [H.edges_eq] at cubic
  have hraw : d^3*t ≤ (2*A^3)*(arms G U V).card := by
    have h := (div_le_iff₀ a2pos).mp (floor_raw.trans ((div_le_iff₀
      (show 0 < 2*((U.card:ℝ)*V.card) by positivity)).mpr (by linarith only [cubic])))
    exact h.trans_eq (mul_comm _ _)
  have E := local_excision_numbers hK hd b2 ht win.2.2 win.2.1 D0
    (Dle.trans (mul_le_mul_of_nonneg_right a2 d0.le)) (show 0 < 4*t by positivity)
    (mul_le_mul_of_nonneg_right (((by norm_num : (4:ℝ) ≤ 16).trans b.large).trans a2) t0.le)
    (show 0 < 2*(C*K) by positivity)
    (show 2*(C*K) ≤ (2*A^3)*K by rw [← mul_assoc]; gcongr; exact hCA.trans a3)
    m0 (hmhi.trans (mul_le_mul_of_nonneg_right aSq (sq_nonneg d)))
  have exc := strict_dyadic_excision G hrect (mul_nonneg C0.le hK.le) D0 t0
    (rpow_pos_of_pos n0 _) H.left_size hx hy E.1 E.2.1
  rw [H.edges_eq] at exc
  have nlarge : 2 ≤ n^(0.01:ℝ) := ((by norm_num : (2:ℝ) ≤ 16).trans b.large).trans
    (b.loss.trans (rpow_le_rpow_of_exponent_le b.base.le (by norm_num)))
  have paid := survives_excision nlarge a2pos (by positivity) hraw exc E.2.2
  have saved : d^3*t ≤ (4*A^3)*((localLowArms G U V n).card : ℝ) := by
    rw [show 4*A^3 = 2*(2*A^3) by ring]; exact paid
  have low0 : 0 < ((localLowArms G U V n).card : ℝ) :=
    pos_of_mul_pos_right ((show 0 < d^3*t by positivity).trans_le saved) (by positivity)
  let B : Box := ⟨U.card,V.card,C*d,2*t,(localLowArms G U V n).card,u0,v0,D0,by positivity,low0⟩
  have af := a2.trans a24
  have loc : Localized B (4*A^3) d t :=
    ⟨hu.trans (mul_le_mul_of_nonneg_right af d0.le),
     H.right_size.2.trans (div_le_div_of_nonneg_right
       (hmhi.trans (mul_le_mul_of_nonneg_right (aSq.trans a24) (sq_nonneg d))) t0.le),
     Dle.trans (mul_le_mul_of_nonneg_right af d0.le),
     Tle.trans (mul_le_mul_of_nonneg_right af t0.le),saved⟩
  exact ⟨B,rfl,rfl,rfl,rfl,rfl,hx,hy,fun _ ha ↦ localLowArms_strict G n0 ha,af,b4,loc,
    local_cert B hK hd b4 ht loc⟩

/-- Positive mass of the *actual* retained family, as a nonempty finset. -/
theorem LocalBandCert.low_nonempty {U V : Finset X} {n A K C d t : ℝ} {B : Box}
    (h : LocalBandCert G U V n A K C d t B) : (localLowArms G U V n).Nonempty :=
  card_pos.mp (Nat.cast_pos.mp (h.P_eq ▸ B.pos.2.2.2.2 : 0 < ((localLowArms G U V n).card : ℝ)))

/-- Direct cardinality form of the mass floor, without numerical projections. -/
theorem LocalBandCert.arm_mass {U V : Finset X} {n A K C d t : ℝ} {B : Box}
    (h : LocalBandCert G U V n A K C d t B) :
    d^3*t ≤ (4*A^3)*((localLowArms G U V n).card : ℝ) := h.P_eq ▸ h.localized.P

/-- The maxima of the actual degrees, not only the numerical envelopes. -/
theorem LocalBandCert.max_degrees {U V : Finset X} {n A K C d t : ℝ} {B : Box}
    (h : LocalBandCert G U V n A K C d t B) :
    (↑(U.sup (fun x ↦ (nb G V x).card)) : ℝ) ≤ B.dx ∧
      (↑(V.sup (fun y ↦ (nb G U y).card)) : ℝ) ≤ B.dy :=
  ⟨(Nat.le_floor_iff B.pos.2.2.1.le).mp (Finset.sup_le fun x hx ↦ Nat.le_floor (h.left_degrees x hx)),
   (Nat.le_floor_iff B.pos.2.2.2.1.le).mp (Finset.sup_le fun y hy ↦ Nat.le_floor (h.right_degrees y hy))⟩

/-- Direct count comparison with *strict* filters at the full thresholds. -/
theorem LocalBandCert.le_strict_arms {U V : Finset X} {n A K C d t : ℝ} {B : Box}
    (h : LocalBandCert G U V n A K C d t B) :
    B.P ≤ (((arms G U V).filter (fun a ↦ (rank G V a.1.1 a.2.1 : ℝ) < n^(0.30:ℝ) ∧
      (rank G U a.1.2 a.2.2 : ℝ) < n^(0.15:ℝ))).card : ℝ) := by
  rw [h.P_eq]
  exact Nat.cast_le.mpr (card_le_card fun a ha ↦ mem_filter.mpr ⟨(mem_filter.mp ha).1,h.strict_ranks a ha⟩)

/-- One possible common allowance. `reserve` is available for downstream
fixed or polylogarithmic losses; increasing it does not change the rectangle. -/
noncomputable def localAllowance (n : ℕ) (C Q₀ reserve : ℝ) : ℝ :=
  max (max 16 reserve) (max C (8*Q₀^4*((n.log2+1 : ℕ) : ℝ)))

theorem localAllowance_bounds (n : ℕ) (C Q₀ reserve : ℝ) :
    let A := localAllowance n C Q₀ reserve
    16 ≤ A ∧ reserve ≤ A ∧ C ≤ A ∧ 8*Q₀^4*((n.log2+1 : ℕ) : ℝ) ≤ A :=
  ⟨(le_max_left ..).trans (le_max_left ..),(le_max_right ..).trans (le_max_left ..),
   (le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩

/-- The exact numerical `paid_band_mass` form with a natural dyadic count. -/
theorem IsBandRectangle.localCert_of_paid {P Q U V : Finset X} {u : X} {n m : ℕ}
    {A Q₀ K C d t : ℝ} (H : IsBandRectangle G P Q (globalRank n K / 2) (C*d) 2 u t U V m)
    (hw : 0 < m) (hcap : IsCapped G (C*K) P Q) (hdeg : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ C*d)
    (hK : 0 < K) (hd : d = K*sqrt n) (b : Budget n A K 0.00005) (hCA : C ≤ A)
    (hA : 8*Q₀^4*((n.log2+1 : ℕ) : ℝ) ≤ A)
    (hpaid : d^2 ≤ (8*Q₀^4*((n.log2+1 : ℕ) : ℝ))*(m:ℝ)) :
    ∃ B : Box, LocalBandCert G U V n A K C d t B :=
  H.localCert G hw hcap hdeg hK hd b hCA
    (hpaid.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg m)))

/-- Consume `HeavyBand` itself with its original split payment. Here `hfloor`
is the split mass floor (e.g. `global_split_inputs … |>.2`). This wrapper
selects exactly the witnessed band, not a further thinning of either shore. -/
theorem HeavyBand.localCert {P Q : Finset X} {n : ℕ} {Q₀ reserve K C d S : ℝ}
    (H : HeavyBand G P Q (globalRank n K / 2) (C*d) 2 S n.log2) (hP : P.card ≤ n)
    (hcap : IsCapped G (C*K) P Q) (hdeg : ∀ y ∈ Q, ((nb G P y).card : ℝ) ≤ C*d)
    (hK : 0 < K) (hd : d = K*sqrt n) (hQ₀ : 0 < Q₀) (hCQ : C ≤ Q₀)
    (b : Budget n (localAllowance n C Q₀ reserve) K 0.00005)
    (hfloor : (n:ℝ)*d^3/(4*Q₀^3) ≤ S) :
    ∃ (u : X) (i : ℕ) (U V : Finset X) (m : ℕ) (B : Box),
      i ≤ n.log2 ∧ IsBandRectangle G P Q (globalRank n K / 2) (C*d) 2 u
        (bandStart (globalRank n K / 2) 2 i) U V m ∧ 0 < m ∧
      LocalBandCert G U V n (localAllowance n C Q₀ reserve) K C d (bandStart (globalRank n K / 2) 2 i) B := by
  obtain ⟨u,i,U,V,m,hi,hrect,hw,_,_,hpaid⟩ := H
  have n0 := zero_lt_one.trans b.base
  have d0 : 0 < d := hd ▸ by positivity
  have hm := paid_band_mass n0 hQ₀ d0 (Nat.cast_le.mpr hP) (mul_le_mul_of_nonneg_right hCQ d0.le)
    ((Nat.cast_nonneg U.card).trans hrect.left_size) (Nat.cast_nonneg (n.log2+1)) (Nat.cast_nonneg m) hfloor hpaid
  obtain ⟨_,_,hCA,hA⟩ := localAllowance_bounds n C Q₀ reserve
  obtain ⟨B,hB⟩ := hrect.localCert_of_paid G hw hcap hdeg hK hd b hCA hA hm
  exact ⟨u,i,U,V,m,B,hi,hrect,hw,hB⟩

end Erdos713.WireRect
