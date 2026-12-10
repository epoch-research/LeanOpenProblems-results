import Submission.E773.RawCore6
import Submission.E773.PacketRow32

/-! # Pruning the detected mass on the canonical live rows

The two masked CRT triangles are summed with the actual row weights before applying
Hölder `(4,4,2)` on all `(row, base)` pairs. The two-heavy CRT count is used only
for the third truncation, on the original common grid. All analytic inputs, and
only those inputs, are recorded as inequalities on the arrays of `Raw6`.
-/

namespace E773.RawPrune6
noncomputable section
open Raw6 Finset

/-- Threshold for the three simultaneous hits. -/
def zeta (L τ : ℝ) : ℝ := τ ^ 4 / (8 * L ^ 4)

/-- The common threshold is positive for positive envelope and cutoff. -/
theorem zeta_pos {L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ) : 0 < zeta L τ := by unfold zeta; positivity

/-- In the requested range the common threshold never exceeds the bounded-channel cutoff. -/
theorem zeta_le_cutoff {L τ : ℝ} (hL : 4 ≤ L) (hτ : 0 < τ) (hτ1 : τ ≤ 1) : zeta L τ ≤ τ := by
  have hL4 : 1 ≤ L^4 := one_le_pow₀ (by linarith : (1:ℝ) ≤ L)
  refine (div_le_self (pow_nonneg hτ.le 4) (by linarith : 1 ≤ 8*L^4)).trans ?_
  have h3 : τ^3 ≤ 1 := by simpa using pow_le_pow_left₀ hτ.le hτ1 3
  simpa only [pow_succ τ 3, one_mul] using mul_le_mul_of_nonneg_right h3 hτ.le

private theorem count_arithmetic {L τ N C T : ℝ} (hL : 4 ≤ L) (hτ : 0 < τ) (hN : 0 < N) (hT : T ≤ L)
    (htot : 1/L ≤ 1/L^3 + 1/L^3 + (L^2/τ^4)*zeta L τ*T + (L/N*(L^2/τ^4))*C) :
    N * (τ^4/(2*L^4)) ≤ C := by
  have hLp : 0 < L := by linarith
  have hcapζ : L^2/τ^4*zeta L τ = 1/(8*L^2) := by unfold zeta; field_simp
  have hThird : L^2/τ^4*zeta L τ*T ≤ 1/(8*L) := calc
    _ ≤ (1/(8*L^2))*L := by rw [hcapζ]; exact mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by field_simp
  have hLow : 1/L^3 ≤ 1/(8*L) := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith [mul_nonneg hLp.le (show 0 ≤ L^2-16 by nlinarith [sq_nonneg (L-4)])]
  have h8 : 1/L = 8*(1/(8*L)) := by field_simp
  have h4 : 1/(2*L) = 4*(1/(8*L)) := by field_simp; norm_num
  have h0 : 0 ≤ 1/(8*L) := by positivity
  have hHalf : 1/(2*L) ≤ (L/N*(L^2/τ^4))*C := by linarith only [htot,hThird,hLow,h8,h4,h0]
  field_simp at hHalf ⊢
  linarith only [hHalf]

/-- Exact loss upon choosing powers for the envelope and the amplitude cutoff. -/
theorem zeta_pow (K : ℝ) (b s : ℕ) :
    zeta (K^b) (1/K^s) = 1 / (8 * K^(4*s + 4*b)) := by
  simp only [zeta, one_div_pow, ← pow_mul, div_div, pow_add, Nat.mul_comm 4]
  ring

/-- A uniform pure-power lower bound, absorbing the constant eight at `K ≥ 2`. -/
theorem inv_pow_le_zeta {K : ℝ} (hK : 2 ≤ K) (b s : ℕ) :
    1 / K^(4*s + 4*b + 3) ≤ zeta (K^b) (1/K^s) := by
  have hp : 0 < K := by linarith
  have h8 : 8 ≤ K^3 := (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hK 3)
  rw [zeta_pow, pow_add]
  exact one_div_le_one_div_of_le (by positivity) (by rw [mul_comm (K^(4*s+4*b))]; gcongr)

/-- The natural frame needed by the two CRT lemmas. The actual integer strides
are recovered from these natural parts by positivity. -/
structure Frame (a : Ang) : Prop where
  hd : 0 < d a
  hu : 0 < u a
  hv : 0 < v a
  du : (d a).Coprime (u a)
  dv : (d a).Coprime (v a)
  uv : (u a).Coprime (v a)

/-- Inputs for either bounded channel: a single-period energy on each row,
weighted full and strict-low packet fourth moments, and a cap on `W` itself. -/
structure Bounded {l : ℕ} (B : PrimeBand l) (J : ℕ) (L τ : ℝ) (z : RF)
    (c : Ang → ℤ) (m : Ang → ℕ) : Prop where
  grid : ∀ r ∈ live B J, (∑ j ∈ range (p (bigN l) r.1 * m r.1),
    amp (bigN l) z c r (frac (p (bigN l) r.1 * m r.1) j) ^ 2) ≤ L
  fourth : (∑ r ∈ live B J, weight (bigN l) B.angles r * ∑ b ∈ range (p (bigN l) r.1),
    packetSq (p (bigN l) r.1) (m r.1) (amp (bigN l) z c r) b ^ 2) ≤ L
  low : (∑ r ∈ live B J, weight (bigN l) B.angles r * ∑ b ∈ range (p (bigN l) r.1),
    lowSq (p (bigN l) r.1) (m r.1) (amp (bigN l) z c r) τ b ^ 2) ≤ 1 / L ^ 24
  unit : ∀ r ∈ live B J, ∀ t, amp (bigN l) z c r t ≤ 1

/-- The finite numeric envelope at the actual live labels. In particular `detected`
is a lower bound on *all* branches, not on branches that have already been pruned.
The V slot requires no per-row energy or fourth moment. -/
structure Envelope {l : ℕ} (B : PrimeBand l) (J : ℕ) (L τ : ℝ) (zD zU zV : RF) : Prop where
  frame : ∀ r ∈ live B J, Frame r.1
  weights : ∀ r ∈ live B J, 0 ≤ weight (bigN l) B.angles r ∧
    weight (bigN l) B.angles r ≤ L / (bigN l : ℝ)
  totalWeight : ∑ r ∈ live B J, weight (bigN l) B.angles r ≤ L
  detected : 1 / L ≤ ∑ r ∈ live B J, weight (bigN l) B.angles r * mass (bigN l) zD zU zV r
  boundedD : Bounded B J L τ zD D mD
  boundedU : Bounded B J L τ zU U mU
  freeV : (∑ r ∈ live B J, weight (bigN l) B.angles r * ∑ b ∈ range (p (bigN l) r.1),
    packetSq (p (bigN l) r.1) (mV r.1) (amp (bigN l) zV V r) b) ≤ L
  unitV : ∀ r ∈ live B J, ∀ t, amp (bigN l) zV V r t ≤ 1

/-- Entry read by a slot at index `j` of the common grid, with the actual signed stride. -/
abbrev entry (N : ℕ) (z : RF) (c : Ang → ℤ) (r : Label) (j : ℕ) : ℝ :=
  amp N z c r (c r.1 • frac (q N r.1) j)

private theorem entry_eq (N : ℕ) (z : RF) (c : Ang → ℤ) (r : Label) (hc : 0 < (c r.1).toNat) :
    entry N z c r = PacketRow32.branch (q N r.1) (c r.1).toNat (amp N z c r) := by
  have he : ((c r.1).toNat : ℤ) = c r.1 := by omega
  funext j
  change _ = amp N z c r (((c r.1).toNat : ℤ) • frac (q N r.1) j)
  rw [he]

private abbrev fullNorm (N : ℕ) (z : RF) (c : Ang → ℤ) (m : Ang → ℕ) (r : Label) (b : ℕ) :=
  √(PacketRow32.sqFull (p N r.1) (m r.1) (amp N z c r) b)

private abbrev lowNorm (N : ℕ) (z : RF) (c : Ang → ℤ) (m : Ang → ℕ) (τ : ℝ) (r : Label) (b : ℕ) :=
  √(Alias13.lowSq (p N r.1) (m r.1) (amp N z c r) τ b)

private theorem full_two (P m : ℕ) (A : T → ℝ) (b : ℕ) :
    √(PacketRow32.sqFull P m A b) ^ 2 = packetSq P m A b := PacketRow32.sq_sqrt_sqFull ..

private theorem low_four (P m : ℕ) (A : T → ℝ) (τ : ℝ) (b : ℕ) :
    √(Alias13.lowSq P m A τ b) ^ 4 = lowSq P m A τ b ^ 2 := PacketRow32.pow_four_sqrt_lowSq ..

private theorem full_four (P m : ℕ) (A : T → ℝ) (b : ℕ) :
    √(PacketRow32.sqFull P m A b) ^ 4 = packetSq P m A b ^ 2 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, PacketRow32.sq_sqrt_sqFull]
  rfl

variable {l J : ℕ} (B : PrimeBand l) {L τ : ℝ} {zD zU zV : RF}
local notation "N" => bigN l
local notation "R" => live B J
local notation "w" => weight N B.angles
local notation "branches" => (fun r : Label => range (q N (Prod.fst r)))
local notation "bases" => (fun r : Label => range (p N (Prod.fst r)))
local notation "f" => entry N zD D
local notation "g" => entry N zU U
local notation "h" => entry N zV V
local notation "vprod" => (fun r j => f r j * g r j * h r j)
local notation "aD" => fullNorm N zD D mD
local notation "aU" => fullNorm N zU U mU
local notation "aV" => fullNorm N zV V mV
local notation "sD" => lowNorm N zD D mD τ
local notation "sU" => lowNorm N zU U mU τ

private theorem heavy_cap (hτ : 0 < τ) (E : Envelope B J L τ zD zU zV) (r : Label) (hr : r ∈ R) :
    ((Rich32.firstTwo (branches r) (f r) (g r) τ).card : ℝ) ≤ L ^ 2 / τ ^ 4 := by
  have F := E.frame r hr
  rw [entry_eq N zD D r F.hd, entry_eq N zU U r F.hu]
  exact PacketRow32.firstTwo_card_le (Nat.zero_lt_succ _) F.hd F.hu F.hv F.du _ _ hτ
    (E.boundedD.grid r hr) (E.boundedU.grid r hr)

private theorem triangles (r : Label) (F : Frame r.1) :
    ((∑ j ∈ Rich32.low (branches r) (f r) τ, vprod r j) ≤ ∑ b ∈ bases r, sD r b * aU r b * aV r b) ∧
    ((∑ j ∈ Rich32.low (branches r) (g r) τ, vprod r j) ≤ ∑ b ∈ bases r, aD r b * sU r b * aV r b) := by
  dsimp only
  rw [entry_eq N zD D r F.hd, entry_eq N zU U r F.hu, entry_eq N zV V r F.hv]
  have hp : 0 < p N r.1 := Nat.zero_lt_succ _
  exact ⟨PacketRow32.low_first_le hp F.hd F.hu F.hv F.du F.dv F.uv
      (amp N zD D r) (amp N zU U r) (amp N zV V r) τ,
    PacketRow32.low_second_le hp F.hd F.hu F.hv F.du F.dv F.uv
      (amp N zD D r) (amp N zU U r) (amp N zV V r) τ⟩

private theorem low_masses (hL : 4 ≤ L) (E : Envelope B J L τ zD zU zV) :
    Rich32.mass R w (fun r => Rich32.low (branches r) (f r) τ) vprod ≤ 1 / L ^ 3 ∧
    Rich32.mass R w (fun r => Rich32.low (branches r) (g r) τ) vprod ≤ 1 / L ^ 3 := by
  have hLp : 0 < L := by linarith
  have hw : ∀ r ∈ R, 0 ≤ w r := fun r hr => (E.weights r hr).1
  have hfull {z c m} (H : Bounded B J L τ z c m) :
      (Rich32.mass R w bases fun r b => fullNorm N z c m r b ^ 4) ≤ L := by
    simpa only [Rich32.mass, fullNorm, full_four] using H.fourth
  have hlow {z c m} (H : Bounded B J L τ z c m) :
      (Rich32.mass R w bases fun r b => lowNorm N z c m τ r b ^ 4) ≤ 1 / L ^ 24 := by
    simpa only [Rich32.mass, lowNorm, low_four] using H.low
  have hfree : (Rich32.mass R w bases fun r b => aV r b ^ 2) ≤ L := by
    simpa only [Rich32.mass, fullNorm, full_two] using E.freeV
  have hsize : (1 / L ^ 24) * L * L ^ 2 ≤ (1 / L ^ 3) ^ 4 := by
    field_simp
    exact one_le_pow₀ (by linarith : (1:ℝ) ≤ L)
  have hE : 0 ≤ 1 / L ^ 3 := by positivity
  exact ⟨(Rich32.mass_mono hw (fun r hr => (triangles (zD:=zD) (zU:=zU) (zV:=zV) (τ:=τ) r
      (E.frame r hr)).1)).trans (Rich32.mass442_le hw hE (hlow E.boundedD) (hfull E.boundedU) hfree hsize),
    (Rich32.mass_mono hw (fun r hr => (triangles (zD:=zD) (zU:=zU) (zV:=zV) (τ:=τ) r
      (E.frame r hr)).2)).trans (Rich32.mass442_le hw hE (hfull E.boundedD) (hlow E.boundedU) hfree
        (by simpa only [mul_comm L (1/L^24)] using hsize))⟩

/-- A stronger index-level conclusion: four times the advertised density, with
one actual branch `j < q` shared by the three entries and unweakened D,U cutoffs. -/
theorem exists_grid_hits (hN : 1 ≤ N) (hL : 4 ≤ L) (hτ : 0 < τ) (E : Envelope B J L τ zD zU zV) :
    ∃ S ⊆ R, (N : ℝ) * (τ^4 / (2*L^4)) ≤ S.card ∧ ∀ r ∈ S, ∃ j < q N r.1,
      τ ≤ f r j ∧ τ ≤ g r j ∧ zeta L τ ≤ h r j := by
  classical
  have hLp : 0 < L := by linarith
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N from hN)
  have hζ := (zeta_pos hLp hτ).le
  have bound (z : RF) (c : Ang → ℤ) (hz : ∀ r ∈ R, ∀ t, amp N z c r t ≤ 1) :
      ∀ r ∈ R, ∀ j ∈ branches r, entry N z c r j ∈ Set.Icc 0 1 :=
    fun r hr _ _ => ⟨norm_nonneg _, hz r hr _⟩
  have hpr := Rich32.mass_prune hζ (fun r hr => (E.weights r hr).1) (fun r hr => (E.weights r hr).2)
    (by positivity : 0 ≤ L^2/τ^4) (bound zD D E.boundedD.unit) (bound zU U E.boundedU.unit)
    (bound zV V E.unitV) (heavy_cap B hτ E)
  let S := Rich32.goodRows R branches f g h τ (zeta L τ)
  have hdet : 1/L ≤ Rich32.mass R w branches vprod := E.detected
  obtain ⟨hloD,hloU⟩ := low_masses B hL E
  have hcount : (N:ℝ) * (τ^4/(2*L^4)) ≤ S.card := by
    apply count_arithmetic hL hτ hNr E.totalWeight
    exact (hdet.trans hpr).trans (add_le_add_left (add_le_add_left (add_le_add hloD hloU) _) _)
  refine ⟨S, filter_subset .., hcount, ?_⟩
  intro r hr
  obtain ⟨j,hj,hD,hU,hV⟩ := (mem_filter.mp hr).2
  exact ⟨j, mem_range.mp hj, hD, hU, hV⟩

/-- Many distinct live labels carry three large Wigner amplitudes at one common phase. -/
theorem exists_rich (hN : 1 ≤ N) (hL : 4 ≤ L) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (E : Envelope B J L τ zD zU zV) :
    ∃ S ⊆ R, (N : ℝ) * zeta L τ ≤ S.card ∧ ∀ r ∈ S, rich N zD zU zV (zeta L τ) r := by
  obtain ⟨S,hS,hm,hh⟩ := exists_grid_hits B hN hL hτ E
  have hscale : zeta L τ ≤ τ^4 / (2*L^4) := by
    unfold zeta
    gcongr; norm_num
  refine ⟨S,hS,(mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg _)).trans hm, ?_⟩
  intro r hr
  obtain ⟨j,_,hD,hU,hV⟩ := hh r hr
  have hcut := zeta_le_cutoff hL hτ hτ1
  exact ⟨frac (q N r.1) j, hcut.trans hD, hcut.trans hU, hV⟩

/-- Monotone form for a caller using a coarser common polynomial budget. -/
theorem exists_rich_le (hN : 1 ≤ N) (hL : 4 ≤ L) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (E : Envelope B J L τ zD zU zV) {η : ℝ} (hη : η ≤ zeta L τ) :
    ∃ S ⊆ R, (N : ℝ) * η ≤ S.card ∧ ∀ r ∈ S, rich N zD zU zV η r := by
  obtain ⟨S,hS,hm,hh⟩ := exists_rich B hN hL hτ hτ1 E
  refine ⟨S,hS,(mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)).trans hm, ?_⟩
  intro r hr
  obtain ⟨t,hD,hU,hV⟩ := hh r hr
  exact ⟨t,hη.trans hD,hη.trans hU,hη.trans hV⟩

end
end E773.RawPrune6
