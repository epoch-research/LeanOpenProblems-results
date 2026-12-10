import Submission.E773.RawCore6
import Submission.E773.FreeMoment6
import Submission.E773.FreeGrid6
import Submission.E773.Laws
import Submission.E773.PacketScale13
import Submission.E773.TimeMultiplicity14

/-! # Bounds for the canonical prime-band Wigner packets

The base count, each slot period, the lags, and the physical measure are those of
`Raw6`. The bounded spectators are controlled on each live label; the remaining
slot uses a time-fiber count *before* applying the global second-moment bound.
-/

namespace E773.RawMoments6
open Finset Raw6
noncomputable section

private theorem parts {l J : ℕ} {B : PrimeBand l} {r : Label} (hr : r ∈ live B J) :
    r.1 ∈ B.angles ∧ trim l J r.1 ∧ r.2 ∈ lags (bigN l) r.1 := mem_live.mp hr

theorem live_nonzero {l J : ℕ} (B : PrimeBand l) {r : Label} (hr : r ∈ live B J) : r.2 ≠ 0 :=
  ne_of_mem_erase (parts hr).2.2

theorem live_shift_lt {l J : ℕ} (B : PrimeBand l) {r : Label} (hr : r ∈ live B J) :
    |D r.1 * r.2| < (bigN l : ℤ) := (mem_filter.mp (mem_erase.mp (parts hr).2.2).2).2

theorem live_subset {l : ℕ} (B : PrimeBand l) (J : ℕ) : live B J ⊆ B.angles ×ˢ kBox l :=
  fun _ hr => mem_product.mpr ⟨(parts hr).1, PacketScale13.mem_kBox B (parts hr).1 (live_shift_lt B hr)⟩

/-- The two inequalities on the *actual* local grid size used by a slot. -/
structure GridBounds (N J P m : ℕ) : Prop where
  lower : 4*N < P*m
  upper : P*m ≤ 9*J*N

/-- Canonical geometry and local grid sizes for one physical label. The `natural`
field includes all three pairwise coprimalities (`du`, `dv`, `uv`). -/
structure LiveGeometry {l : ℕ} (B : PrimeBand l) (J : ℕ) (r : Label) : Prop where
  angle_mem : r.1 ∈ B.angles
  k_mem : r.2 ∈ kBox l
  nonzero : r.2 ≠ 0
  shift_lt : |D r.1*r.2| < (bigN l : ℤ)
  frame : PrimeBand.FrameSpec l r.1
  trimmed : trim l J r.1
  natural : PacketScale13.FrameData (bigN l) (d r.1) (u r.1) (v r.1)
  castD : D r.1 = (d r.1 : ℤ)
  castU : U r.1 = (u r.1 : ℤ)
  castV : V r.1 = (v r.1 : ℤ)
  d_pos : 0 < d r.1
  p_pos : 0 < p (bigN l) r.1
  scaleD : GridBounds (bigN l) J (p (bigN l) r.1) (mD r.1)
  scaleU : GridBounds (bigN l) J (p (bigN l) r.1) (mU r.1)
  scaleV : GridBounds (bigN l) J (p (bigN l) r.1) (mV r.1)

theorem live_geometry {l J : ℕ} (B : PrimeBand l) (hJ : 1 ≤ J) {r : Label}
    (hr : r ∈ live B J) : LiveGeometry B J r := by
  obtain ⟨ha,ht,_⟩ := parts hr
  have h := B.frame_spec ha
  have F : PacketScale13.FrameData (bigN l) (d r.1) (u r.1) (v r.1) := PacketScale13.frameData B ha
  have hd := h.pos_U.trans h.lt_UD
  have eD : (d r.1 : ℤ) = D r.1 := Int.toNat_of_nonneg hd.le
  have eU : (u r.1 : ℤ) = U r.1 := Int.toNat_of_nonneg h.pos_U.le
  have eV : (v r.1 : ℤ) = V r.1 := Int.toNat_of_nonneg h.pos_V.le
  have hdk := live_shift_lt B hr
  have hN : 0 < bigN l := by have := abs_nonneg (D r.1 * r.2); omega
  have capU : d r.1 ≤ J * u r.1 := by
    have hh := h.ub_norm.trans ht.1
    rw [← eD, ← eU] at hh
    exact_mod_cast hh
  have capV : d r.1 ≤ J * v r.1 := by
    have hh := h.ub_norm.trans ht.2
    rw [← eD, ← eV] at hh
    exact_mod_cast hh
  have hd' : 0 < d r.1 := F.pos_u.trans_le F.le_ud
  have bounds {c m : ℕ} (hs : PacketScale13.slot (d r.1) (u r.1) (v r.1) c m)
      (hc : d r.1 ≤ J*c) : GridBounds (bigN l) J (p (bigN l) r.1) m := by
    obtain ⟨hpos, hle, _⟩ := PacketScale13.slot_height F.pos_u F.pos_v F.le_ud F.le_vd hs
    have hh := PacketScale13.slot_bounds (Nat.mul_pos F.pos_u F.pos_v) F.uv_le hpos hle hc
      (PacketScale13.slot_eq hs)
    exact ⟨lt_of_lt_of_le (by omega : 4*bigN l < 8*bigN l) hh.1, hh.2⟩
  exact ⟨ha, (mem_product.mp (live_subset B J hr)).2, live_nonzero B hr, hdk, h, ht, F,
    eD.symm, eU.symm, eV.symm, hd', Nat.zero_lt_succ _,
    bounds (Or.inl ⟨rfl,rfl⟩) (by simpa using Nat.mul_le_mul_right (d r.1) hJ),
    bounds (Or.inr (Or.inl ⟨rfl,rfl⟩)) capU, bounds (Or.inr (Or.inr ⟨rfl,rfl⟩)) capV⟩

theorem weight_nonneg {l : ℕ} (B : PrimeBand l) (r : Label) : 0 ≤ weight (bigN l) B.angles r := by
  have hd : 0 ≤ D r.1 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  unfold weight
  exact div_nonneg (by exact_mod_cast hd) (by positivity)

theorem weight_bounds {l K J : ℕ} (B : PrimeBand l) (henough : B.enough K) (hshort : K < short l)
    {r : Label} (hr : r ∈ live B J) : 0 ≤ weight (bigN l) B.angles r ∧
      weight (bigN l) B.angles r ≤ 4*(K:ℝ)^2/(bigN l:ℝ) := by
  have ha := (parts hr).1
  have hc : (0 : ℝ) < B.angles.card := by exact_mod_cast card_pos.mpr ⟨r.1, ha⟩
  have hcap : (D r.1 : ℝ) ≤ 4*(K:ℝ)^2*B.angles.card := calc
    _ ≤ (height l : ℝ) := by exact_mod_cast (B.frame_spec ha).ub_norm
    _ ≤ _ := by exact_mod_cast B.height_le_card_angles henough hshort
  refine ⟨weight_nonneg B r, ?_⟩
  calc
    weight (bigN l) B.angles r = ((D r.1 : ℝ) / B.angles.card) / (bigN l : ℝ) := by unfold weight; ring
    _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hc).mpr hcap) (Nat.cast_nonneg _)

/-- Total live mass, including the angular normalization. No lower bound on the band size is needed. -/
theorem sum_weight_le {l : ℕ} (B : PrimeBand l) (J : ℕ) :
    ∑ r ∈ live B J, weight (bigN l) B.angles r ≤ 3 := by
  classical
  calc
    _ = avg B.angles (fun a => if trim l J a then ((D a:ℝ)/(bigN l:ℝ)) * (lags (bigN l) a).card else 0) := by
      simpa only [sum_const, nsmul_eq_mul, mul_one] using (sum_weighted (J:=J) B (fun _ => 1))
    _ ≤ (∑ _a ∈ B.angles, (3:ℝ)) / B.angles.card := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro a ha
      by_cases ht : trim l J a
      · rw [if_pos ht]
        have hs := B.frame_spec ha
        have hd := hs.pos_U.trans hs.lt_UD
        have hHN := (Nat.le_self_pow (by decide : 2 ≠ 0) (height l)).trans (PacketScale13.height_sq_le_bigN l)
        have hDN := hs.ub_norm.trans (show (height l : ℤ) ≤ bigN l by exact_mod_cast hHN)
        have hNr : (0 : ℝ) < bigN l := by exact_mod_cast hd.trans_le hDN
        have hh := PacketScale13.lag_weight_le (D a) hd hDN (lags (bigN l) a)
          (fun k hk => ((mem_filter.mp (mem_erase.mp hk).2).2).le)
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hNr).mpr hh
      · simp [ht]
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_div_right_comm]
      simpa using mul_le_mul_of_nonneg_right (div_self_le_one (B.angles.card:ℝ)) (by norm_num : (0:ℝ) ≤ 3)


theorem supp_box {N : ℕ} {f : RF} (hs : supp (pos N) f) : supp (box N) f := by
  intro n hn
  apply hs n
  intro hp
  obtain ⟨hl,hu⟩ := mem_Icc.mp hp
  exact hn (mem_Icc.mpr ⟨by omega,hu⟩)

/-- The positive support has `N`, not `2*N+1`, positions. -/
theorem l2sq_le_one {N : ℕ} {f : RF} (hs : supp (pos N) f) (hb : ∀ n, |f n| ≤ 1) :
    l2sq N f ≤ 1 := by
  have sub : pos N ⊆ box N := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,hu⟩
  have hc : (pos N).card = N := by simp [pos, Int.card_Icc]
  calc
    _ = (∑ n ∈ pos N, (f n)^2) / (N:ℝ) := by
      unfold l2sq mean
      rw [sum_subset sub (fun n _ hn => by simp [hs n hn])]
    _ ≤ (∑ _n ∈ pos N, (1:ℝ)) / N :=
      div_le_div_of_nonneg_right (sum_le_sum fun n _ => (sq_le_one_iff_abs_le_one _).mpr (hb n)) (Nat.cast_nonneg _)
    _ ≤ _ := by simpa only [sum_const, nsmul_eq_mul, mul_one, hc] using div_self_le_one (N:ℝ)

/-- Pointwise Fourier control by the input square mass, for *every* lag and frequency.
Only square mass and support are used, even when individual values are large. -/
theorem norm_W_le_l2sq {N : ℕ} {f : RF} (hs : supp (box N) f) (h : ℤ) (t : T) :
    ‖W N f h t‖ ≤ l2sq N f := by
  have ht : (∑ n ∈ box N, (f (n+h))^2) ≤ ∑ n ∈ box N, (f n)^2 := by
    simpa only [add_comm h] using FreeMoment6.translate_sq_sum_le N f hs (box N) h
  have habs : (∑ n ∈ box N, |f (n+h)*f n|) ≤ ∑ n ∈ box N, (f n)^2 := calc
    _ ≤ ∑ n ∈ box N, ((f (n+h))^2+(f n)^2)/2 := by
      apply sum_le_sum
      intro n _
      rw [abs_mul]
      nlinarith [sq_nonneg (|f (n+h)|-|f n|), sq_abs (f (n+h)), sq_abs (f n)]
    _ ≤ _ := by rw [← sum_div, sum_add_distrib]; linarith
  have en (s : T) : ‖e s‖ = 1 := Circle.norm_coe _
  rw [W, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply le_trans _ habs
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, en, mul_one, abs_mul] using
    norm_sum_le (box N) (fun n => ((f (n+h)*f n : ℝ) : ℂ) * e ((-n) • t))

theorem W_unit {N : ℕ} {f : RF} (hs : supp (pos N) f) (h₂ : l2sq N f ≤ 1) (h : ℤ) (t : T) :
    0 ≤ ‖W N f h t‖ ∧ ‖W N f h t‖ ≤ 1 :=
  ⟨norm_nonneg _, (norm_W_le_l2sq (supp_box hs) h t).trans h₂⟩

/-- Expanded forms of the smaller grid and its partition by base index. These are
abbreviations, so callers can use the finite sums without any rewriting. -/
abbrev gridRow (N : ℕ) (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label) : ℝ :=
  ∑ j ∈ range (p N r.1*m r.1), amp N f c r (frac (p N r.1*m r.1) j)^2

abbrev packetRow (N : ℕ) (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label) : ℝ :=
  ∑ b ∈ range (p N r.1), packetSq (p N r.1) (m r.1) (amp N f c r) b

abbrev fourthRow (N : ℕ) (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label) : ℝ :=
  ∑ b ∈ range (p N r.1), (packetSq (p N r.1) (m r.1) (amp N f c r) b)^2

theorem packetSq_nonneg (P m : ℕ) (A : T → ℝ) (b : ℕ) : 0 ≤ packetSq P m A b :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem packetRow_eq_gridRow (N : ℕ) (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label) :
    packetRow N f c m r = gridRow N f c m r :=
  FreeGrid6.sum_base_branch (p N r.1) (m r.1) (fun j => amp N f c r (frac (p N r.1*m r.1) j)^2)

/-- Parseval with the physical lag `c(a) k` and the local counting measure. -/
theorem gridRow_parseval {N : ℕ} (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label)
    (hQ : 2*N < p N r.1*m r.1) : gridRow N f c m r =
      ((p N r.1 * m r.1 : ℕ):ℝ)/N * FreeMoment6.lagMass N f (c r.1*r.2) :=
  FreeGrid6.W_parseval hQ f (c r.1*r.2)

theorem GridBounds.ratio {N J P m : ℕ} (hq : GridBounds N J P m) :
    ((P*m : ℕ):ℝ)/N ≤ 9*(J:ℝ) := by
  by_cases hN : N = 0
  · simp [hN]
  · apply (div_le_iff₀ (show (0:ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero hN)).mpr
    exact_mod_cast hq.upper

theorem packetRow_le_lagMass {N J : ℕ} (f : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label)
    (hq : GridBounds N J (p N r.1) (m r.1)) :
    packetRow N f c m r ≤ (9*(J:ℝ)) * FreeMoment6.lagMass N f (c r.1*r.2) := by
  rw [packetRow_eq_gridRow, gridRow_parseval f c m r (by have := hq.lower; omega)]
  exact mul_le_mul_of_nonneg_right hq.ratio (FreeMoment6.lagMass_nonneg ..)

theorem lagMass_le_one {N : ℕ} {f : RF} (hs : supp (pos N) f) (hb : ∀ n, |f n| ≤ 1) (h : ℤ) :
    FreeMoment6.lagMass N f h ≤ 1 := by
  apply l2sq_le_one (f:=fun n => f (n+h)*f n)
  · intro n hn
    simp [hs n hn]
  · intro n
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hb (n+h)) (hb n) (abs_nonneg (f n)) zero_le_one

/-- Four estimates for a bounded slot. `grid` and `packet` are per-label estimates
on all local samples; `branch` also bounds the mass of any individual base.
`fourth` is integrated with the original physical weights. -/
structure BoundedMoments {l : ℕ} (B : PrimeBand l) (J : ℕ) (z : RF) (c : Ang → ℤ) (m : Ang → ℕ) : Prop where
  grid : ∀ r ∈ live B J, gridRow (bigN l) z c m r ≤ 9*(J:ℝ)
  packet : ∀ r ∈ live B J, packetRow (bigN l) z c m r ≤ 9*(J:ℝ)
  branch : ∀ r ∈ live B J, ∀ b < p (bigN l) r.1,
    packetSq (p (bigN l) r.1) (m r.1) (amp (bigN l) z c r) b ≤ 9*(J:ℝ)
  fourth : (∑ r ∈ live B J, weight (bigN l) B.angles r * fourthRow (bigN l) z c m r) ≤ 243*(J:ℝ)^2

private theorem bounded_of_scale {l J : ℕ} (B : PrimeBand l) {z : RF}
    (hs : supp (pos (bigN l)) z) (hb : ∀ n, |z n| ≤ 1) (c : Ang → ℤ) (m : Ang → ℕ)
    (hq : ∀ r ∈ live B J, GridBounds (bigN l) J (p (bigN l) r.1) (m r.1)) :
    BoundedMoments B J z c m := by
  let N := bigN l
  have hrow (r : Label) (hr : r ∈ live B J) : packetRow N z c m r ≤ 9*(J:ℝ) := calc
    _ ≤ (9*(J:ℝ))*FreeMoment6.lagMass N z (c r.1*r.2) := packetRow_le_lagMass z c m r (hq r hr)
    _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left (lagMass_le_one hs hb (c r.1*r.2))
                    (by positivity : 0 ≤ 9*(J:ℝ))
  refine ⟨fun r hr => (packetRow_eq_gridRow N z c m r).symm.le.trans (hrow r hr), hrow, ?_, ?_⟩
  · intro r hr b hb'
    exact (single_le_sum (fun i _ => packetSq_nonneg (p N r.1) (m r.1) (amp N z c r) i)
      (mem_range.mpr hb')).trans (hrow r hr)
  · have hfour (r : Label) (hr : r ∈ live B J) : fourthRow N z c m r ≤ (9*(J:ℝ))^2 := calc
      _ ≤ (packetRow N z c m r)^2 := sum_sq_le_sq_sum_of_nonneg (fun i _ => packetSq_nonneg ..)
      _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun _ _ => packetSq_nonneg ..) (hrow r hr) 2
    calc
      _ ≤ ∑ r ∈ live B J, weight N B.angles r * (9*(J:ℝ))^2 :=
        sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hfour r hr) (weight_nonneg B r)
      _ = (∑ r ∈ live B J, weight N B.angles r) * (9*(J:ℝ))^2 := (sum_mul ..).symm
      _ ≤ 3 * (9*(J:ℝ))^2 := mul_le_mul_of_nonneg_right (sum_weight_le B J) (sq_nonneg _)
      _ = _ := by ring

theorem boundedD {l J : ℕ} (B : PrimeBand l) (hJ : 1 ≤ J) {z : RF}
    (hs : supp (pos (bigN l)) z) (hb : ∀ n, |z n| ≤ 1) : BoundedMoments B J z D mD :=
  bounded_of_scale B hs hb D mD (fun _ hr => (live_geometry B hJ hr).scaleD)

theorem boundedU {l J : ℕ} (B : PrimeBand l) (hJ : 1 ≤ J) {z : RF}
    (hs : supp (pos (bigN l)) z) (hb : ∀ n, |z n| ≤ 1) : BoundedMoments B J z U mU :=
  bounded_of_scale B hs hb U mU (fun _ hr => (live_geometry B hJ hr).scaleU)

/-- Every time fiber, including zero, satisfies the divisor-budget bound. -/
theorem time_mult {l J K : ℕ} (B : PrimeBand l) (hK : Budget l K) {c : Ang → ℤ}
    (hc : c = D ∨ c = U ∨ c = V) (h : ℤ) :
    ((live B J).filter fun r => c r.1*r.2 = h).card ≤ K^2 :=
  TimeMultiplicity14.card_le_budget_sq B (live B J) (live_subset B J) (fun _ hr => live_nonzero B hr) hK.2.2 hc h

/-- Free-slot packet estimate prior to unit-energy normalization. No supremum bound
on `f`, and no replacement of any packet sum by a pointwise envelope. -/
theorem freeV_energy {l K J : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hshort : K < short l) (hJ : 1 ≤ J) {f : RF} (hs : supp (box (bigN l)) f) :
    (∑ r ∈ live B J, weight (bigN l) B.angles r * packetRow (bigN l) f V mV r) ≤
      36*(J:ℝ)*(K:ℝ)^4*(l2sq (bigN l) f)^2 := by
  calc
    _ ≤ (4*(K:ℝ)^2) * (9*(J:ℝ)) * (K^2:ℕ) * (l2sq (bigN l) f)^2 :=
      FreeMoment6.weighted (bigN l) f hs (live B J) (fun r => V r.1*r.2) (K^2)
        (time_mult B hK (Or.inr (Or.inr rfl))) (weight (bigN l) B.angles) (packetRow (bigN l) f V mV)
        (4*(K:ℝ)^2) (9*(J:ℝ)) (by positivity) (by positivity) (fun _ hr => weight_bounds B henough hshort hr)
        (fun r hr => packetRow_le_lagMass f V mV r (live_geometry B hJ hr).scaleV)
    _ = _ := by push_cast; ring

theorem freeV {l K J : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hshort : K < short l) (hJ : 1 ≤ J) {f : RF} (hs : supp (pos (bigN l)) f) (h₂ : l2sq (bigN l) f ≤ 1) :
    (∑ r ∈ live B J, weight (bigN l) B.angles r * packetRow (bigN l) f V mV r) ≤
      36*(J:ℝ)*(K:ℝ)^4 := by
  have hnn : 0 ≤ l2sq (bigN l) f := by unfold l2sq mean; positivity
  have hpow : (l2sq (bigN l) f)^2 ≤ 1 := by simpa using pow_le_pow_left₀ hnn h₂ 2
  exact (freeV_energy B hK henough hshort hJ (supp_box hs)).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 36*(J:ℝ)*(K:ℝ)^4))

/-- Aggregate interface for the canonical ensemble. All analytic fields speak about
arbitrary inputs; in particular `freeV` does not require a pointwise bound. -/
structure Canonical {l : ℕ} (B : PrimeBand l) (K J : ℕ) : Prop where
  domain : live B J ⊆ B.angles ×ˢ kBox l
  geometry : ∀ r ∈ live B J, LiveGeometry B J r
  weights : ∀ r ∈ live B J, 0 ≤ weight (bigN l) B.angles r ∧
    weight (bigN l) B.angles r ≤ 4*(K:ℝ)^2/(bigN l:ℝ)
  total_weight : ∑ r ∈ live B J, weight (bigN l) B.angles r ≤ 3
  fibers : ∀ {c : Ang → ℤ}, c = D ∨ c = U ∨ c = V → ∀ h : ℤ,
    ((live B J).filter fun r => c r.1*r.2 = h).card ≤ K^2
  unit : ∀ {f : RF}, supp (pos (bigN l)) f → l2sq (bigN l) f ≤ 1 → ∀ h t,
    0 ≤ ‖W (bigN l) f h t‖ ∧ ‖W (bigN l) f h t‖ ≤ 1
  bounded_l2 : ∀ {z : RF}, supp (pos (bigN l)) z → (∀ n, |z n| ≤ 1) → l2sq (bigN l) z ≤ 1
  boundedD : ∀ {z : RF}, supp (pos (bigN l)) z → (∀ n, |z n| ≤ 1) → BoundedMoments B J z D mD
  boundedU : ∀ {z : RF}, supp (pos (bigN l)) z → (∀ n, |z n| ≤ 1) → BoundedMoments B J z U mU
  freeV : ∀ {f : RF}, supp (pos (bigN l)) f → l2sq (bigN l) f ≤ 1 →
    (∑ r ∈ live B J, weight (bigN l) B.angles r * packetRow (bigN l) f V mV r) ≤ 36*(J:ℝ)*(K:ℝ)^4

/-- All canonical geometry, weight and moment bounds at once. Nonempty live rows
already imply positive `bigN l`, so no separate level-positivity premise is needed. -/
theorem canonical {l K J : ℕ} (B : PrimeBand l) (hK : Budget l K) (henough : B.enough K)
    (hshort : K < short l) (hJ : 1 ≤ J) : Canonical B K J where
  domain := live_subset B J
  geometry := fun _ hr => live_geometry B hJ hr
  weights := fun _ hr => weight_bounds B henough hshort hr
  total_weight := sum_weight_le B J
  fibers := time_mult B hK
  unit := W_unit
  bounded_l2 := l2sq_le_one
  boundedD := boundedD B hJ
  boundedU := boundedU B hJ
  freeV := freeV B hK henough hshort hJ

end
end E773.RawMoments6
