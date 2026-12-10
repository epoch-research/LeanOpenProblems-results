import Submission.Proof.W9.OffRow
import Submission.Proof.W9.EndSum
import Submission.Proof.W9.ProbeAccount

/-! # Rational prime-probe sparse-off endgame, conditional only on the tiny-sieve lower count

The local and global counting inequalities require no distribution hypothesis on the prime moduli.
The weighted prime supply can therefore be provided separately by the lower/BV sieve.
-/
namespace W9
open Finset Filter

noncomputable def smallCut (a : ℝ) (H : ℕ) : ℕ := ⌊(H:ℝ)^a⌋₊

theorem smallCut_bounds {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000) :
    ∀ᶠ H : ℕ in atTop, 2 ≤ smallCut a H ∧ smallCut a H ≤ H ∧
      (a/2)*Real.log H ≤ Real.log (smallCut a H) ∧
      ((smallCut a H : ℕ):ℝ)^2000 ≤ (H:ℝ)^(3/20 : ℝ) := by
  have hpow := (tendsto_rpow_atTop (by linarith : 0 < a/2)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hpow.eventually_ge_atTop 2, eventually_ge_atTop (2 : ℕ)] with H hhalf hH
  change 2 ≤ (H:ℝ)^(a/2) at hhalf
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have h0 : (0:ℝ) < H := zero_lt_one.trans_le h1
  have hsq : ((H:ℝ)^(a/2))^2 = (H:ℝ)^a := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; congr 1; norm_num
  have hlo : (H:ℝ)^(a/2) ≤ smallCut a H := by
    have hff := Nat.lt_floor_add_one ((H:ℝ)^a)
    rw [←hsq] at hff
    change (H:ℝ)^(a/2) ≤ (⌊(H:ℝ)^a⌋₊ : ℝ)
    rw [←hsq]; nlinarith only [hhalf,hff,sq_nonneg ((H:ℝ)^(a/2)-2)]
  have hu : (smallCut a H:ℝ) ≤ (H:ℝ)^a := Nat.floor_le (Real.rpow_nonneg h0.le _)
  have hyH : (H:ℝ)^a ≤ H := by simpa using Real.rpow_le_rpow_of_exponent_le h1 (show a≤1 by linarith)
  refine ⟨by exact_mod_cast hhalf.trans hlo, by exact_mod_cast hu.trans hyH, ?_, ?_⟩
  · simpa [Real.log_rpow h0] using Real.log_le_log (Real.rpow_pos_of_pos h0 _) hlo
  · calc
      _ ≤ ((H:ℝ)^a)^2000 := pow_le_pow_left₀ (by positivity) hu _
      _ = (H:ℝ)^(a*2000) := by rw [Real.rpow_mul h0.le, ←Real.rpow_natCast (H^a:ℝ)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

private theorem probeScale_lb {H y v : ℕ} {T : Finset ℕ} (hy : 2 ≤ y) (hyH : y ≤ H) (hv : 0<v)
    (hT : T ⊆ Nat.primesLE y) (hpar : (¬ 2∣v) → 2∉T) :
    (Real.exp (-6)/3) * ((H:ℝ)/(Real.log H)^(2:ℝ)) ≤ probeScale H v T := by
  have hp : (0:ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  have hφ : (1:ℝ) ≤ (v:ℝ)/v.totient := (one_le_div hp).mpr (by exact_mod_cast Nat.totient_le v)
  have hl : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have hly : Real.log y ≤ Real.log H := Real.log_le_log (by positivity) (by exact_mod_cast hyH)
  have hlH := hl.trans_le hly
  have he : 0 ≤ Real.exp (-6)/3 := by positivity
  have hV : (Real.exp (-6)/3)/Real.log H ≤ V v T :=
    (div_le_div_of_nonneg_left he hl hly).trans (V_lower_log y v T hy hT hpar)
  rw [show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]
  unfold probeScale
  calc
    _ = H * (1 : ℝ) * ((Real.exp (-6)/3)/Real.log H) / Real.log H := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hφ (by positivity)) hV (by positivity) (by positivity)) hlH.le

/-- On each small-off-sieved row the generic two-residue upper is on the same scale as the
lower prime-probe count, with an error `≤H^.15`. -/
theorem off_row_norm {X : Finset ℤ} {A b u sig : ℤ} {H v m s y : ℕ} {r : ℕ → ℤ} {T : Finset ℕ} {a : ℝ}
    (ha : 0<a) (hlogH : 0<Real.log H) (hlogy : (a/2)*Real.log H ≤ Real.log y)
    (hyE : (y:ℝ)^2000 ≤ (H:ℝ)^(3/20 : ℝ))
    (hI : X ⊆ Ioc A (A+H)) (hm : 0 < m) (hv : 0 < v) (hp : s.Prime)
    (hy : 2 ≤ y) (hs : y < s) (hH : s ≤ H) (hmv : m.Coprime v) (hms : m.Coprime s)
    (hsign : sig = 1 ∨ sig = -1) (hb : ∀ n ∈ X, n ≡ b [ZMOD (s:ℤ)])
    (hT : T ⊆ Nat.primesLE y) (hpar : (¬ 2 ∣ v) → 2 ∉ T)
    (hoff : ∀ p ∈ T, ¬ (p:ℤ) ∣ (v:ℤ)*r p-u) (hTm : ∀ p ∈ T, ¬p ∣ m)
    (hw : ∀ n ∈ X, ∃ t : ℕ, t.Prime ∧ y < t ∧ (v : ℤ) * n - u = sig * m * t ∧
      ∀ p ∈ T, ¬ (n ≡ r p [ZMOD (p : ℤ)])) :
    (X.card:ℝ) ≤ (16/a)*probeScale H v T/s + (H:ℝ)^(3/20 : ℝ) := by
  refine (off_row_le hI hm hv hp hy hs hH hmv hms hsign hb hT hpar hoff hTm hw).trans (add_le_add ?_ hyE)
  have hl : 0<Real.log y := (mul_pos (by positivity : (0:ℝ)<a/2) hlogH).trans_le hlogy
  have hi : 1/Real.log y ≤ (2/a)/Real.log H := by
    rw [le_div_iff₀ hlogH, one_div_mul_eq_div, div_le_div_iff₀ hl ha]; linarith only [hlogy]
  have hV := V_pos_le_one hT hpar
  let Z : ℝ := 8*(H/(s:ℝ))*((v:ℝ)/v.totient)*V v T
  have hZ : 0≤Z := mul_nonneg (by positivity) hV.1.le
  calc
    _ = Z * (1/Real.log y) := by dsimp only [Z]; ring
    _ ≤ Z * ((2/a)/Real.log H) := mul_le_mul_of_nonneg_left hi hZ
    _ = _ := by unfold probeScale; dsimp only [Z]; ring

/-- This hypothesis is precisely the prime supply from the **small** off-center sieve.
The normalized escape theorem below has no input involving any medium or large off-prime row. -/
structure ProbeInputs (A : ℤ) (H v m y : ℕ) (u sig : ℤ) (P T : Finset ℕ)
    (r : ℕ→ℤ) (X : Finset ℤ) (c : ℝ) : Prop where
  v_pos : 0 < v
  m_small : m = 1 ∨ m = 2
  m_v : m.Coprime v
  m_two : m = 2 → ¬ (2:ℤ)∣(v:ℤ)*r 2-u
  sign : sig=1 ∨ sig=(-1)
  small : T ⊆ Nat.primesLE y
  parity : (¬2∣v) → 2∉T
  off : ∀p∈T, ¬(p:ℤ)∣(v:ℤ)*r p-u
  unram : ∀p∈T, ¬p∣m
  all_small : ∀p∈P, p≤y → ¬(p:ℤ)∣(v:ℤ)*r p-u → ¬p∣m → p∈T
  interval : X ⊆ Ioc A (A+H)
  witness : ∀n∈X, ∃t:ℕ, t.Prime ∧ y<t ∧ (v:ℤ)*n-u = sig*m*t ∧ ∀p∈T, ¬ n≡r p [ZMOD (p:ℤ)]
  supply : c * probeScale H v T ≤ (X.card:ℝ)

/-- Any fixed positive lower prime-probe constant `c` forces a positive reciprocal mass of
off-center primes from the selected set, on `[H^a,√H)`, in a true cover. Equivalently, if
that mass is small then there is a surviving integer in the actual candidate set. -/
theorem escape_of_probe_supply {a c C : ℝ} (ha : 0 < a) (ha' : a ≤ 1/20000)
    (hc : 0 < c) (hC : 0 < C) :
    ∃ ν > (0:ℝ), ∀ᶠ H : ℕ in atTop, ∀ (A : ℤ) (P : Finset ℕ) (r : ℕ→ℤ) (v m : ℕ)
      (u sig : ℤ) (T : Finset ℕ) (X : Finset ℤ),
      (∀p∈P, p.Prime) → (P.card:ℝ) ≤ C*Real.sqrt H →
      ProbeInputs A H v m (smallCut a H) u sig P T r X c →
      recipMass ((probeOff P v u r).filter fun p ↦ (H:ℝ)^a ≤ (p:ℝ) ∧ (p:ℝ) < Real.sqrt H) ≤ ν →
      ∃n∈X, n∈Ioc A (A+H) ∧ ∀p∈P, ¬ n≡r p [ZMOD (p:ℤ)] := by
  obtain ⟨ν,hν,hmain⟩ := eventually_exists_modEq_avoiding_sparse_off 2 hC (show 0<16/a by positivity) hc
    (show 0 < Real.exp (-6)/3 by positivity)
  refine ⟨ν,hν,?_⟩
  filter_upwards [hmain, smallCut_bounds ha ha', eventually_ge_atTop (2:ℕ)] with H hmain hcutt hH
  intro A P r v m u sig T X hP hcard h hmass
  let y := smallCut a H
  change 2 ≤ y ∧ y ≤ H ∧ (a/2)*Real.log H ≤ Real.log y ∧ (y:ℝ)^2000 ≤ (H:ℝ)^(3/20 : ℝ) at hcutt
  obtain ⟨holes,_,hholes,haccount⟩ := probe_account hP h.v_pos h.m_small h.m_two h.sign h.all_small h.witness
  have hm : 0 < m := by rcases h.m_small with e | e <;> omega
  have hreal : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  let K : ℝ := (y+1:ℕ)
  have hclass (n) (hn:n∈X) (he:n∉holes) (p) (hp:p∈P) (hh:n≡r p [ZMOD (p:ℤ)]) :
      (p ∈ probeOff P v u r ∧ K ≤ p) ∨ endCut H < p := by
    have hz := haccount n hn he p hp hh
    exact Or.inl ⟨hz.1, by change (↑(y+1) : ℝ) ≤ ↑p; exact_mod_cast (Nat.succ_le_iff.mpr hz.2)⟩
  have hrow (p) (hp : p ∈ probeOff P v u r) (hl : K ≤ p) (hr : (p:ℝ) ≤ endCut H) :
      (((X.filter fun n ↦ n≡r p [ZMOD (p:ℤ)]).card):ℝ) ≤ (16/a)*probeScale H v T/p + (H:ℝ)^(3/20 : ℝ) := by
    have hprime := hP p (mem_probeOff.mp hp).1
    have hpy : y < p := by
      change (↑(y+1) : ℝ) ≤ ↑p at hl
      exact Nat.succ_le_iff.mp (by exact_mod_cast hl : y+1≤p)
    have hep : p ≤ H := by
      exact_mod_cast hr.trans (show endCut H ≤ H from by
        simpa [endCut] using Real.rpow_le_rpow_of_exponent_le hreal (by norm_num : (3/4:ℝ)≤1))
    have hmp : m.Coprime p := by
      apply Nat.Coprime.symm; rw [hprime.coprime_iff_not_dvd]; intro hd
      have := Nat.le_of_dvd hm hd
      rcases h.m_small with e | e <;> omega
    exact off_row_norm ha (Real.log_pos (by exact_mod_cast (show 1<H by omega))) hcutt.2.2.1 hcutt.2.2.2
      ((filter_subset ..).trans h.interval) hm h.v_pos hprime hcutt.1 hpy hep h.m_v hmp h.sign
      (fun n hn ↦ (mem_filter.mp hn).2) h.small h.parity h.off h.unram (fun n hn ↦ h.witness n (mem_filter.mp hn).1)
  have hmass' : recipMass ((probeOff P v u r).filter fun p ↦ K ≤ p ∧ (p:ℝ) < Real.sqrt H) ≤ ν := by
    apply LE.le.trans (recipMass_mono ?_) hmass
    intro p hp
    obtain ⟨hp,hk,hr⟩ := mem_filter.mp hp
    have eh : (H:ℝ)^a < K := by simpa [K,y,smallCut,Nat.cast_add_one] using Nat.lt_floor_add_one ((H:ℝ)^a)
    exact mem_filter.mpr ⟨hp,eh.le.trans hk,hr⟩
  obtain ⟨n,hn,hz,_,hf⟩ := hmain A X holes P (probeOff P v u r) r K (probeScale H v T)
    h.interval (probeScale_lb hcutt.1 hcutt.2.1 h.v_pos h.small h.parity) h.supply hP hcard
    probeOff_subset ((Nat.cast_le.mpr hholes).trans hcard) hclass hrow hmass'
  exact ⟨n,hn,hz,hf⟩

end W9
