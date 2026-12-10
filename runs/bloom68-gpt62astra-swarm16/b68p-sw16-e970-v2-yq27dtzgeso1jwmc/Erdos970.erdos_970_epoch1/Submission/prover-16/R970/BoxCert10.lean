import Submission.R970.GraphSupply10

/-! # Physical cap and column certificate from a common economical source

For an actual rough slab box the only remaining phase inputs are the physical
endpoint tests at its off terminals, the size of their exceptional set, and (in
the source case) economy on the original frozen prefix. No graph bounds, source
comparison, extra fits or row counts are assumed at the extended prefixes. -/
namespace Erdos970.GraphSupply
open Annulus GraphBridge GraphConsumer F185 PhysicalBox10 LargeGraphRows10 Finset Filter Real
noncomputable section
variable {rates : Rates} {J K s H : ℕ} {A Q R : ℝ} {b : Box ℕ (List ℕ)} {r label : ℕ → ℕ}

abbrev lower (b : Box ℕ (List ℕ)) (u : List ℕ) := b.m*u.prod

theorem row_eq (t T : ℕ) (B : ℚ) : rowSource T t B = SourceLift14.row B T (t:ℤ) := by
  simp only [rowSource,SourceLift14.row,Int.cast_natCast]

/-- The physical-class requirement imposed only on the original frozen prefix. -/
abbrev Economy (r : ℕ → ℕ) (H m : ℕ) (B : ℚ) : Prop :=
  ((SourceLift14.row B m (r m)).den : ℝ) * (1 + |(B:ℝ)|/H) ≤ (H:ℝ)^(0.001:ℝ)

/-- With no source every terminal is off. Otherwise it is the unique actual
label at the terminal itself (not at an auxiliary local row) that tests fit. -/
def off (S : Finset ℕ) (label : ℕ → ℕ) : Option ℚ → Finset ℕ
  | none => S
  | some B => offSet S B label

theorem off_subset (S : Finset ℕ) (label : ℕ → ℕ) (src : Option ℚ) : off S label src ⊆ S := by
  cases src with
  | none => exact Subset.rfl
  | some B => exact offSet_subset ..

theorem mem_off {S : Finset ℕ} {src : Option ℚ} {P : ℕ} : P ∈ off S label src ↔
    P ∈ S ∧ ∀ B ∈ src, ¬ SourceLift14.Fits B P (label P) := by
  cases src with
  | none => simp [off]
  | some B => simp [off, GraphBridge.Fits, SourceLift14.Fits]

private theorem frozen_sq (geo : Geometry b s H R Q) {P : ℕ} (hp : P ∈ b.ps) {u : List ℕ}
    (hu : u ∈ b.gs) : Squarefree (lower b u * P) :=
  geo.parent_eq P hp u hu ▸ (geo.leaf P hp u hu).sq

private theorem lower_dvd (geo : Geometry b s H R Q) {P : ℕ} (hp : P ∈ b.ps) {u : List ℕ}
    (hu : u ∈ b.gs) : lower b u ∣ b.parent P u := by rw [geo.parent_eq P hp u hu]; exact dvd_mul_right ..

private theorem lower_ne (w : Analytic rates.c₂ A s H R Q) (geo : Geometry b s H R Q) : b.ps.Nonempty :=
  geo.terms ▸ w.inhabited

/-- All of `RowData` including coprimality and inheritance of the representative
at `T` from the *same* `r (T*P)` as in the endpoint tests. -/
theorem Geometry.rows (geo : Geometry b s H R Q) (w : Analytic rates.c₂ A s H R Q) (ph : Phase r label) :
    RowData b H Q (lower b) (r ∘ lower b) r label := by
  obtain ⟨P₀,h₀⟩ := lower_ne w geo
  have hQ := w.env.two_le_Q
  refine ⟨geo.parent_eq, fun u hu => ?_, fun P hp => ?_, fun P hp u hu => ?_⟩
  · have sq := (frozen_sq geo h₀ hu).of_mul_left
    exact ⟨Nat.pos_of_ne_zero sq.ne_zero, ph.digit _ sq, fun p hp =>
      Nat.Coprime.of_dvd_left (lower_dvd geo h₀ hu) ((geo.leaf P₀ h₀ u hu).coprime hQ hp)⟩
  · have hP : P ∈ closedPrimes R := geo.terms ▸ hp
    have hpr := (mem_closedPrimes.mp hP).1
    refine ⟨hpr, fun p h => ?_⟩
    exact (Nat.coprime_primes hpr (small_prime hQ h).1).mpr (w.larger P hP p h).ne'
  · have sq := (geo.leaf P hp u hu).sq
    exact ⟨Nat.coprime_of_squarefree_mul (frozen_sq geo hp hu), ((geo.leaf P hp u hu).width (by linarith)).1,
      ph.of_dvd sq (lower_dvd geo hp hu), ph.test _ sq P (mem_closedPrimes.mp (geo.terms ▸ hp)).1
        (by rw [geo.parent_eq P hp u hu]; exact dvd_mul_left ..)⟩

/-- Original prefix economy suffices for the graph at *every* independent lower
word. The same fixed rational `B` is used throughout a box, including its sign. -/
theorem Geometry.height (geo : Geometry b s H R Q) (w : Analytic rates.c₂ A s H R Q)
    (ph : Phase r label) {B : ℚ} (econ : Economy r H b.m B) {u : List ℕ} (hu : u ∈ b.gs) :
    let f := rowSource (lower b u) (r (lower b u)) B
    (LargeGraphRows10.height R f)^2 ≤ R ∧ ∀ P ∈ b.ps, f.den < P := by
  obtain ⟨P,hP⟩ := lower_ne w geo
  have hl := geo.leaf P hP u hu
  have hR := zero_lt_one.trans w.env.one_lt_R
  have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) w.env.two_le_Q
  have hS : P ∈ closedPrimes R := geo.terms ▸ hP
  have sq := (frozen_sq geo hP hu).of_mul_left
  have ht : 0 < lower b u := Nat.pos_of_ne_zero sq.ne_zero
  have hT : 0 < ((lower b u : ℕ) : ℝ) := Nat.cast_pos.mpr ht
  have hp2 : (P:ℝ) ≤ 2*R := by linarith only [hR,(mem_closedPrimes.mp hS).2.2]
  have hl' : (H : ℝ)/(2*Q) ≤ ((lower b u : ℕ) : ℝ)*P := by
    simpa only [geo.parent_eq P hP u hu, Nat.cast_mul,lower] using hl.low
  have ratio := RowLift11.ratio_of_leaf hT hR hQ hp2 hl'
  have con := ph.of_dvd sq (show b.m ∣ lower b u from dvd_mul_right ..)
  obtain ⟨len,logs⟩ := geo.word P hP u hu
  have h := RowLift11.graph_height w.env u len (fun q hq => by simpa only [one_mul] using logs q hq)
    (Nat.pos_of_mul_pos_right ht) (Nat.pos_of_mul_pos_left ht) (Int.natCast_modEq_iff.mpr con)
    (Int.natCast_nonneg _) (by exact_mod_cast ph.digit _ sq) ratio econ
  rw [row_eq]
  exact ⟨h.2.1, fun p hp => h.2.2 p (by linarith only [hR,(mem_closedPrimes.mp (geo.terms ▸ hp)).2.1])⟩

/-- The literal one-cast f450 graph mean, before any fit restriction. -/
theorem Geometry.allPrimeMean (geo : Geometry b s H R Q) (w : Analytic rates.c₂ A s H R Q)
    (ph : Phase r label) {B : ℚ} (econ : Economy r H b.m B) :
    AllPrimeMean rates.c₂ Q b.ps b.gs (lower b) (r ∘ lower b) label B := by
  intro u hu
  rw [geo.terms]
  exact w.allMean _ _ (geo.height w ph econ hu).1

/-- Joint source table, actual counts on `[0,H)` or `(0,H]`, using the same
uniform cap as `Dyad.endpoint`. -/
theorem Dyad.natSource (D : Dyad rates J K A s H Q) (hlo : (H:ℝ)^(0.37:ℝ) ≤ R)
    (hhi : R ≤ (H:ℝ)^(0.43:ℝ)) (geo : Geometry b s H R Q) (ph : Phase r label) {B : ℚ}
    (econ : Economy r H b.m B) (start : ℕ) (hs : start ≤ 1) :
    ∃ art, NatSourceOn rates (Q/log Q) b.ps b.gs (off b.ps label (some B))
      (fun P g => (sites start H Q r label (b.parent P g)).card) art := by
  have w := D.graph R hlo hhi
  exact natSourceOn rates D.endpoint (by linarith only [w.env.two_le_Q]) (geo.rows w ph) B
    (fun P hP _ hu => (geo.height w ph econ hu).2 P hP) (geo.allPrimeMean w ph econ) start hs

/-- Only the *endpoint test* portion of `OffData`, now on the literal `d*h`
representative provided at every modulus. -/
abbrev Tested (J K : ℕ) (L Q : ℝ) (b : Box ℕ (List ℕ)) (H : ℕ) (r : ℕ → ℕ) (O exc : Finset ℕ) : Prop :=
  ∀ P ∈ O, P ∉ exc → ∀ h, Squarefree h → h.primeFactors ⊆ inner Q ∪ marks Q → h ≤ ⌊Q⌋₊^J →
    EndpointTests b.gs H (fun u => b.parent P u*h) (fun u => r (b.parent P u*h)) L K

/-- The final clean-tag plug-in. No row height bound, cap, prime count, mean,
extra CRT condition or off-column discrepancy supplied by the caller. -/
def Dyad.cert (D : Dyad rates J K A s H Q) (hlo : (H:ℝ)^(0.37:ℝ) ≤ R)
    (hhi : R ≤ (H:ℝ)^(0.43:ℝ)) (geo : Geometry b s H R Q) (ph : Phase r label)
    (src : Option ℚ) (econ : ∀ B ∈ src, Economy r H b.m B) (exc : Finset ℕ)
    (small : rates.c₁ * exc.card ≤ rates.gain * b.ps.card)
    (tested : Tested J K (log H) Q b H r (off b.ps label src) exc) :
    b.Cert rates (Q/log Q) (siteCount (sites 0 H Q r label)) := by
  have hQ := (D.graph R hlo hhi).env.two_le_Q
  have ot := offData_of_tests ph hQ _ _ (off_subset b.ps label src) geo.leaf tested
  cases src with
  | none => exact certOfNoSource rates D.endpoint b H r label exc small ot
  | some B =>
    exact certOfEndpoints rates D.endpoint b H r label _ exc (off_subset b.ps label (some B)) small ot
      (.inr (D.natSource hlo hhi geo ph (econ B rfl) 0 (Nat.zero_le 1)))

/-- Real cap for every tagged leaf, without source/cleanliness hypotheses. -/
theorem Dyad.cap (D : Dyad rates J K A s H Q) (hlo : (H:ℝ)^(0.37:ℝ) ≤ R)
    (hhi : R ≤ (H:ℝ)^(0.43:ℝ)) (geo : Geometry b s H R Q) (start : ℕ) :
    b.Capped rates (Q/log Q) (siteCount (sites start H Q r label)) :=
  capped rates D.endpoint geo.leaf (D.graph R hlo hhi).env.two_le_Q start

end
end Erdos970.GraphSupply
