import Submission.R970.AnnularPoly10
import Submission.R970.EndpointSaw8

/-! # Two-ended character tests on physical annular columns

All Fourier sums here use the actual row residues and equal weights.  Reducing a
representative modulo the row modulus does not alter a mode.  For `(0,H]`,
reflection in `H` interchanges the two endpoints and negates the frequency.
-/

namespace Erdos970.Annulus

open Finset Filter Real Endpoint8
noncomputable section
universe u v

/-- The mode of the true class `a mod m` at the physical endpoint `t`. -/
def physicalMode (m a t : ℕ) (k : ℤ) : ℂ := E ((k : ℝ) * (((a : ℝ) - t) / m))

/-- Normalized, unweighted means. Both the frequency cutoff and the reciprocal
bias threshold use the *same* exponent. Division by zero is harmless for an empty axis. -/
def EndpointTests {γ : Type*} (G : Finset γ) (H : ℕ) (m a : γ → ℕ) (L : ℝ) (K : ℕ) : Prop :=
  ∀ t ∈ ({0, H} : Finset ℕ), ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L^K →
    ‖(∑ g ∈ G, physicalMode (m g) (a g) t k) / (G.card : ℂ)‖ ≤ (L^K)⁻¹

private lemma E_intCast (z : ℤ) : E (z : ℝ) = 1 := by
  have he : E 1 = 1 := by simpa using (E_isPrimitiveRoot 1 (by decide)).pow_eq_one
  simpa only [mul_one, he, one_zpow] using E_int_mul z 1

private lemma mode_congr_int {m : ℕ} {x y : ℤ} (hm : 0 < m) (h : x ≡ y [ZMOD (m : ℤ)]) (k : ℤ) :
    E ((k : ℝ) * ((x : ℝ)/m)) = E ((k : ℝ) * ((y : ℝ)/m)) := by
  obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp h
  have hy : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  have he : (k : ℝ) * ((y : ℝ)/m) = (k : ℝ) * ((x : ℝ)/m) + ((k*z : ℤ) : ℝ) := by
    rw [show (y : ℝ) = x + m*(z : ℝ) by linarith only [hy]]
    push_cast; field_simp
  rw [he, E_add, E_intCast, mul_one]

private lemma physicalMode_mod (m a t : ℕ) (k : ℤ) (hm : 0 < m) :
    physicalMode m (a%m) t k = physicalMode m a t k := by
  simpa only [physicalMode, Int.cast_sub, Int.cast_natCast] using mode_congr_int hm
    ((Int.natCast_modEq_iff.mpr (Nat.mod_modEq a m)).sub_right (t : ℤ)) k

/-- Canonical residue of `H-a` modulo `m` (no truncated subtraction of `a` from `H`). -/
def reflectRep (H m a : ℕ) := (H + m - a%m) % m

private lemma reflectRep_spec (H m a : ℕ) (hm : 0 < m) : reflectRep H m a + a ≡ H [MOD m] := by
  have ha := Nat.mod_lt a hm
  calc
    _ ≡ H + m - a%m + a%m [MOD m] := (Nat.mod_modEq _ m).add (Nat.mod_modEq a m).symm
    _ = H + m := Nat.sub_add_cancel (by omega)
    _ ≡ H [MOD m] := by simp [Nat.ModEq]

/-- Exact reflection of the finite sets, via `n ↦ H-n`; valid also at an occupied endpoint. -/
theorem lane_card_reflect (H m a : ℕ) (hm : 0 < m) :
    (lane 1 H m a).card = (lane 0 H m (reflectRep H m a)).card := by
  have hs := reflectRep_spec H m a hm
  refine card_bij (fun n _ => H-n) ?_ ?_ ?_
  · intro n hn
    simp only [lane, mem_filter, mem_Ico, zero_add] at hn ⊢
    refine ⟨⟨Nat.zero_le _, by omega⟩, hn.2.add_right_cancel ?_⟩
    rw [Nat.sub_add_cancel (by omega : n ≤ H)]; exact hs.symm
  · intro x hx y hy he
    simp only [lane, mem_filter, mem_Ico] at hx hy
    omega
  · intro n hn
    simp only [lane, mem_filter, mem_Ico, zero_add] at hn
    refine ⟨H-n, ?_, by omega⟩
    simp only [lane, mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, hn.2.add_left_cancel ?_⟩
    rw [Nat.add_sub_of_le (by omega : n ≤ H)]; exact hs.symm

private lemma physicalMode_reflect (H m a t : ℕ) (k : ℤ) (hm : 0 < m) (ht : t ≤ H) :
    physicalMode m (reflectRep H m a) t k = physicalMode m a (H-t) (-k) := by
  have hs := Int.natCast_modEq_iff.mpr (reflectRep_spec H m a hm)
  push_cast at hs
  have hf : (reflectRep H m a : ℤ) - t ≡ -((a : ℤ) - (H-t : ℕ)) [ZMOD (m : ℤ)] := by
    rw [Nat.cast_sub ht]; convert hs.sub_right ((a : ℤ) + t) using 1 <;> ring
  simpa only [physicalMode, Int.cast_sub, Int.cast_neg, Int.cast_natCast, neg_div, mul_neg, neg_mul]
    using mode_congr_int hm hf k

/-- Taking `T = ⌈20 Q^J⌉` in the cubic-cutoff lemma costs only a constant
multiple of `Q^(4J)` in the required inverse bias. The extra power of `L`
absorbs this constant throughout the micro-window. -/
def endpointExponent (A : ℝ) (J : ℕ) : ℕ := ⌈(2*A) * ((J*4 : ℕ) : ℝ)⌉₊ + 1

private theorem retune {A L Q : ℝ} (J : ℕ) (hL : 111132 ≤ L) (hQ : 1 ≤ Q)
    (hwindow : Q ≤ L^(2*A)) : ∃ T : ℕ, 0 < T ∧ (T : ℝ)^3 ≤ L^(endpointExponent A J) ∧
      2 * (5/(T : ℝ) + 3*(T : ℝ)^3/L^(endpointExponent A J)) ≤ (Q^J)⁻¹ := by
  let N := ⌈(2*A) * ((J*4 : ℕ) : ℝ)⌉₊
  let q := Q^J
  have h1 : 1 ≤ L := by linarith
  have hl : 0 < L := by linarith
  have hq : 1 ≤ q := one_le_pow₀ hQ
  have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hp : q^4 ≤ L^N := calc
    q^4 = Q^(J*4) := (pow_mul ..).symm
    _ ≤ (L^(2*A))^(J*4) := pow_le_pow_left₀ (by linarith) hwindow _
    _ = L^((2*A)*((J*4 : ℕ) : ℝ)) := by rw [rpow_mul hl.le (2*A) ((J*4 : ℕ) : ℝ), rpow_natCast]
    _ ≤ L^(N : ℝ) := rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
    _ = L^N := rpow_natCast ..
  have hbudget : 111132*q^4 ≤ L^(endpointExponent A J) := calc
    _ ≤ L * L^N := mul_le_mul hL hp (by positivity) hl.le
    _ = _ := by rw [endpointExponent, pow_succ, mul_comm]
  let T := ⌈20*q⌉₊
  have hlo : 20*q ≤ (T : ℝ) := Nat.le_ceil _
  have hhi : (T : ℝ) ≤ 21*q := by
    have ht : (T : ℝ) < 20*q + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have ht : 0 < (T : ℝ) := by linarith only [hlo, hq']
  have hmajor : 12 * (T : ℝ)^3 * q ≤ L^(endpointExponent A J) := calc
    _ ≤ 12 * (21*q)^3 * q := by gcongr
    _ = 111132*q^4 := by ring
    _ ≤ _ := hbudget
  have hcut : (T : ℝ)^3 ≤ L^(endpointExponent A J) := calc
    _ = 1 * (T : ℝ)^3 * 1 := by ring
    _ ≤ 12 * (T : ℝ)^3 * q := by gcongr; norm_num
    _ ≤ _ := hmajor
  have ha : 5/(T : ℝ) ≤ (1/4 : ℝ)/q := (div_le_div_iff₀ ht hq').mpr (by linarith only [hlo])
  have hb : 3*(T : ℝ)^3/L^(endpointExponent A J) ≤ (1/4 : ℝ)/q :=
    (div_le_div_iff₀ (pow_pos hl _) hq').mpr (by linarith only [hmajor])
  refine ⟨T, Nat.cast_pos.mp ht, hcut, ?_⟩
  calc
    _ ≤ 2 * ((1/4 : ℝ)/q + (1/4 : ℝ)/q) := by gcongr
    _ = q⁻¹ := by ring

private theorem EndpointTests.reflect {γ : Type*} {G : Finset γ} {H : ℕ} {m a : γ → ℕ} {L : ℝ} {K : ℕ}
    (hb : EndpointTests G H m a L K) (hm : ∀ g ∈ G, 0 < m g) :
    EndpointTests G H m (fun g => reflectRep H (m g) (a g)) L K := by
  intro t ht k hk hcut
  have ht' : t = 0 ∨ t = H := by simpa using ht
  have hle : t ≤ H := by rcases ht' with rfl | rfl <;> simp
  have hmem : H-t ∈ ({0, H} : Finset ℕ) := by rcases ht' with rfl | rfl <;> simp
  rw [sum_congr rfl (fun g hg => physicalMode_reflect H (m g) (a g) t k (hm g hg) hle)]
  exact hb (H-t) hmem (-k) (neg_ne_zero.mpr hk) (by simpa only [Int.natAbs_neg] using hcut)

/-- Apply the two-sawtooth estimate to the unaltered physical means, handling
noncanonical representatives by periodicity and the empty axis separately. -/
private theorem lane_zero_discrepancy {γ : Type*} (G : Finset γ) (H : ℕ) (m a : γ → ℕ)
    {L Q : ℝ} {J K T : ℕ} (hm : ∀ g ∈ G, 0 < m g) (hL : 0 < L)
    (hT : 0 < T) (hcut : (T : ℝ)^3 ≤ L^K)
    (hbudget : 2 * (5/(T : ℝ) + 3*(T : ℝ)^3/L^K) ≤ (Q^J)⁻¹)
    (hb : EndpointTests G H m a L K) :
    |(∑ g ∈ G, ((lane 0 H (m g) (a g)).card : ℝ)) - ∑ g ∈ G, (H : ℝ)/m g| ≤ G.card / Q^J := by
  rcases G.eq_empty_or_nonempty with rfl | hG
  · simp
  have hcard : 0 < (G.card : ℝ) := by exact_mod_cast hG.card_pos
  have he := count_discrepancy G H m (fun g => a g % m g) (fun _ => 1) hm
    (fun g hg => Nat.mod_lt _ (hm g hg)) (fun _ _ => zero_le_one) T hT
    (G.card * (L^K)⁻¹) (by positivity) (fun t ht k hk hkT => by
      have hkt : (k.natAbs : ℝ) ≤ (T : ℝ)^3 := by exact_mod_cast hkT.le
      have hr := hb t ht k hk (hkt.trans hcut)
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ hcard, mul_comm] at hr
      simp only [Complex.ofReal_one, one_mul]
      change ‖∑ g ∈ G, physicalMode (m g) (a g % m g) t k‖ ≤ _
      rw [sum_congr rfl (fun g hg => physicalMode_mod (m g) (a g) t k (hm g hg))]
      exact hr)
  calc
    _ ≤ 2 * (G.card * (5/(T : ℝ)) + 3*(T : ℝ)^3*(G.card * (L^K)⁻¹)) := by
      simpa only [lane, zero_add, Nat.Ico_zero_eq_range, Nat.ModEq, Nat.mod_mod, one_mul,
        sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] using he
    _ = G.card * (2 * (5/(T : ℝ) + 3*(T : ℝ)^3/L^K)) := by ring
    _ ≤ G.card / Q^J := by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hbudget hcard.le

/-- Aggregate error for the actual lanes (no average of absolute individual
errors). `start=0` is `[0,H)`; `start=1` is `(0,H]` and uses exactly the same tests. -/
theorem endpoint_lane_discrepancy {A L Q : ℝ} {J : ℕ}
    (hL : 111132 ≤ L) (hQ : 1 ≤ Q) (hwindow : Q ≤ L^(2*A))
    {γ : Type*} (G : Finset γ) (H : ℕ) (m a : γ → ℕ) (hm : ∀ g ∈ G, 0 < m g)
    (hb : EndpointTests G H m a L (endpointExponent A J)) (start : ℕ) (hs : start = 0 ∨ start = 1) :
    |(∑ g ∈ G, ((lane start H (m g) (a g)).card : ℝ)) - ∑ g ∈ G, (H : ℝ)/m g| ≤ G.card / Q^J := by
  obtain ⟨T, hT, hcut, hbudget⟩ := retune J hL hQ hwindow
  rcases hs with rfl | rfl
  · exact lane_zero_discrepancy G H m a hm (by linarith) hT hcut hbudget hb
  · have he := lane_zero_discrepancy G H m _ hm (by linarith) hT hcut hbudget (hb.reflect hm)
    rw [sum_congr rfl (fun g hg => congrArg Nat.cast (lane_card_reflect H (m g) (a g) (hm g hg)))]
    exact he

/-- Inputs from one *complete* physical column. No assumption on discrepancy
of a single row, on a surrogate phase, or even on the size of the representative. -/
structure ColumnEndpointData {γ : Type*} (J K : ℕ) (L Q : ℝ) (G : Finset γ) (H : ℕ)
    (d r : γ → ℕ) (b : ℕ → ℕ) (R : γ → ℕ → ℕ) : Prop where
  hd : ∀ g ∈ G, 0 < d g
  row : ∀ g ∈ G, Q ≤ (H : ℝ)/d g
  crt : ∀ h, Squarefree h → h.primeFactors ⊆ inner Q ∪ marks Q → h ≤ ⌊Q⌋₊^J → ∀ g ∈ G,
    (d g).Coprime h ∧ R g h ≡ r g [MOD d g] ∧ ∀ p ∈ h.primeFactors, R g h ≡ b p [MOD p]
  tests : ∀ h, Squarefree h → h.primeFactors ⊆ inner Q ∪ marks Q → h ≤ ⌊Q⌋₊^J →
    EndpointTests G H (fun g => d g*h) (fun g => R g h) L K

/-- The precise offset hypothesis of `physical_column` with its stipulated error. -/
theorem ColumnEndpointData.discrepancy {γ : Type*} {G : Finset γ} {H : ℕ} {d r : γ → ℕ}
    {b : ℕ → ℕ} {R : γ → ℕ → ℕ} {A L Q : ℝ} {J : ℕ}
    (D : ColumnEndpointData J (endpointExponent A J) L Q G H d r b R)
    (hL : 111132 ≤ L) (hQ : 1 ≤ Q) (hwindow : Q ≤ L^(2*A)) (start : ℕ) (hs : start = 0 ∨ start = 1) :
    Discrepancy G start H d r b (inner Q ∪ marks Q) (⌊Q⌋₊^J) ((Q^J)⁻¹) := by
  apply discrepancy_of_reps R D.crt
  intro h hsq hp hj
  have hpos (g) (hg : g ∈ G) : 0 < d g*h := Nat.mul_pos (D.hd g hg) (Nat.pos_of_ne_zero hsq.ne_zero)
  simpa only [div_eq_mul_inv] using endpoint_lane_discrepancy hL hQ hwindow G H _ _ hpos
    (D.tests h hsq hp hj) start hs

/-- Outputs at one scale: a literal cast of the natural marked-card sum and the
uniform upper bound, including on shorter artificial rows. The index type is
chosen *after* the constants, scale and dyad. -/
structure EndpointColumnBounds (J K : ℕ) (L Q c C : ℝ) : Prop where
  off : ∀ {γ : Type u} (G : Finset γ) (H : ℕ) (d r : γ → ℕ) (b : ℕ → ℕ) (R : γ → ℕ → ℕ),
    ColumnEndpointData J K L Q G H d r b R → ∀ start : ℕ, start = 0 ∨ start = 1 →
    c*(Q/log Q)*G.card ≤ ((∑ g ∈ G, (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card : ℕ):ℝ)
  cap : ∀ (start H d r : ℕ) (b : ℕ → ℕ), 0 < d → (H : ℝ)/d ≤ 2*Q → (∀ p ∈ inner Q, d.Coprime p) →
    ((markedSites start H d r b (inner Q) (marks Q)).card : ℝ) ≤ C*(Q/log Q)

/-- f185 `hOff`, on `[0,H)` with exactly one cast of the sum. Take `parent` to
be the box's actual product map; reps are needed only on nonexceptional off columns. -/
theorem EndpointColumnBounds.hOff {J K : ℕ} {L Q c C : ℝ} (B : EndpointColumnBounds.{u} J K L Q c C)
    {ι : Type v} {γ : Type u} (O exc : Finset ι) (G : Finset γ) (H : ℕ)
    (parent : ι → γ → ℕ) (r b : ℕ → ℕ)
    (data : ∀ p ∈ O, p ∉ exc → ∃ R, ColumnEndpointData J K L Q G H (parent p) (r ∘ parent p) b R) :
    ∀ p ∈ O, p ∉ exc → c*(Q/log Q)*G.card ≤
      ((∑ g ∈ G, (markedSites 0 H (parent p g) (r (parent p g)) b (inner Q) (marks Q)).card : ℕ):ℝ) := by
  intro p hp he
  obtain ⟨R, hR⟩ := data p hp he
  exact B.off G H (parent p) (r ∘ parent p) b R hR 0 (Or.inl rfl)

/-- Reindex the already chosen natural-indexed `physical_column` by the finite
axis itself. In particular its constants and its threshold do not depend on the
index type (nor on how many boxes need to call the theorem). -/
private theorem physical_reindex {Q c : ℝ} {J : ℕ}
    (hN : ∀ (G : Finset ℕ) (start H : ℕ) (d r : ℕ → ℕ) (b : ℕ → ℕ),
      (∀ g ∈ G, Q ≤ (H:ℝ)/d g) →
      Discrepancy G start H d r b (inner Q ∪ marks Q) (⌊Q⌋₊^J) ((Q^J)⁻¹) →
      c*(Q/log Q)*G.card ≤ ((∑ g ∈ G, (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card : ℕ):ℝ))
    {γ : Type u} (G : Finset γ) (start H : ℕ) (d r : γ → ℕ) (b : ℕ → ℕ)
    (hrow : ∀ g ∈ G, Q ≤ (H:ℝ)/d g)
    (hD : Discrepancy G start H d r b (inner Q ∪ marks Q) (⌊Q⌋₊^J) ((Q^J)⁻¹)) :
    c*(Q/log Q)*G.card ≤ ((∑ g ∈ G, (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card : ℕ):ℝ) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨g₀, _⟩
  · simp
  let f (i : ℕ) : γ := if hi : i < G.card then (G.equivFin.symm ⟨i, hi⟩).val else g₀
  have hf (i) (hi : i ∈ range G.card) : f i ∈ G := by simp [f, mem_range.mp hi]
  have hsum {M : Type} [AddCommMonoid M] (x : γ → M) :
      ∑ i ∈ range G.card, x (f i) = ∑ g ∈ G, x g := by
    rw [← Fin.sum_univ_eq_sum_range, ← G.sum_coe_sort]
    exact Fintype.sum_equiv G.equivFin.symm _ _ (fun i => by simp [f])
  have hn := hN (range G.card) start H (fun i => d (f i)) (fun i => r (f i)) b
    (fun i hi => hrow _ (hf i hi)) (fun h hs hp hlev => by
      rw [hsum (fun g => ((joint start H (d g) (r g) b h).card : ℝ)),
        hsum (fun g => (H : ℝ)/(d g*h : ℕ)), card_range]
      exact hD h hs hp hlev)
  simpa only [hsum (fun g => (markedSites start H (d g) (r g) b (inner Q) (marks Q)).card),
    card_range] using hn

/-- Absolute `J,c,C`, then a single exponent depending only on `A` and the
already fixed `J`. Both the threshold in `L` and the constants are uniform for
all dyads in the window, both endpoint conventions, and every finite axis. -/
theorem physical_column_endpoints : ∃ J : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ A : ℝ, 0 < A →
    ∃ K : ℕ, K = endpointExponent A J ∧ 0 < K ∧ ∀ᶠ L : ℝ in atTop,
      ∀ Q : ℝ, L^A ≤ Q → Q ≤ L^(2*A) → EndpointColumnBounds.{u} J K L Q c C := by
  obtain ⟨J, c, hc, C, hC, hall⟩ := physical_column (γ := ℕ)
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp hall
  refine ⟨J, c, hc, C, hC, fun A hA => ⟨endpointExponent A J, rfl, Nat.zero_lt_succ _, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (111132:ℝ),
    (tendsto_rpow_atTop hA).eventually_ge_atTop (max 1 Q₀)] with L hL hlarge
  intro Q hlo hhi
  have hQ : 1 ≤ Q := (le_max_left _ _).trans (hlarge.trans hlo)
  obtain ⟨hOff, hCap⟩ := hQ₀ Q ((le_max_right _ _).trans (hlarge.trans hlo))
  refine ⟨?_, hCap⟩
  intro γ G H d r b R D start hs
  exact physical_reindex hOff G start H d r b D.row (D.discrepancy hL hQ hhi start hs)

/-- The same uniform package at the physical choice `L = log H`. -/
theorem physical_column_endpoints_log : ∃ J : ℕ, ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ A : ℝ, 0 < A →
    ∃ K : ℕ, K = endpointExponent A J ∧ 0 < K ∧ ∀ᶠ H : ℕ in atTop,
      ∀ Q : ℝ, (log H)^A ≤ Q → Q ≤ (log H)^(2*A) → EndpointColumnBounds.{u} J K (log H) Q c C := by
  obtain ⟨J, c, hc, C, hC, h⟩ := physical_column_endpoints.{u}
  refine ⟨J, c, hc, C, hC, fun A hA => ?_⟩
  obtain ⟨K, he, hk, hb⟩ := h A hA
  exact ⟨K, he, hk, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hb⟩

end
end Erdos970.Annulus
