import Submission.R970.MesoGeomPaid14
import Submission.R970.EndpointInverse4

/-! # Full physical columns off a clean source, with p4's actual integer decoder

One natural-height threshold handles the full mesoscopic window, entire decoder
images, all modes, geometric costs, freezing, and the relative exception bound.
No abstract inverse, selected draw, code, or per-terminal entropy premise.
-/
namespace Erdos970.MesoGeom14.Dense
open Real Filter Finset Grid4 RadialFreeze4 EndpointInverse4
open scoped Classical
noncomputable section
universe u

/-- The last arguments of the box caller. A single true grid position suffices
for radial payment. There is no conclusion about the size of a mean on that
position; the estimate in `OnPrefix` is on the *whole* physical box. -/
abbrev BoxTests {s : ℕ} (D : PrimeBox (Fin s)) (H : ℕ) (Z A K Dmode J ε : ℝ) : Prop :=
  let L := log H; let δ := 1/L^K
  ∀ {S : Finset ℕ}, (∀ p ∈ S, Z ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Z) →
  ∀ {ι : Type u} [Fintype ι] (F : Columns D S ι) (label : (p : ℕ) → ZMod p),
    (Fintype.card ι:ℝ) ≤ 4*L^Dmode → (∀ i, F.k i ≠ 0 ∧ |(F.k i:ℝ)| ≤ L^K) →
    (∀ i, F.t i ∈ Set.Icc 0 (H:ℝ)) → (∀ i (p : ↥S), ∃ x : D.Vertex, ∃ r : D.R,
      (H:ℝ) / (((F.v i*p.val:ℕ):ℝ) * D.radius x r) ≤ 2*L^(2*A)) →
    F.OnPrefix label H Z δ J ε

/-- Optional adapter to the `BoxTests` leaf bound from just the original
prefix: testing an additional core factor cannot increase `H/(v*P*g)`. -/
theorem leaves_of_prefix {s m : ℕ} {S : Finset ℕ} {ι : Type u} {D : PrimeBox (Fin s)}
    (F : Columns D S ι) {H U : ℝ} (hH : 0 ≤ H) (hm : 0 < m) (hmv : ∀ i, m ∣ F.v i)
    (leaf : ∀ p : ↥S, ∃ x : D.Vertex, ∃ r : D.R, H / ((m*p.val*D.radius x r:ℕ):ℝ) ≤ U) :
    ∀ i (p : ↥S), ∃ x : D.Vertex, ∃ r : D.R, H / (((F.v i*p.val:ℕ):ℝ) * D.radius x r) ≤ U := by
  intro i p
  obtain ⟨x,r,h⟩ := leaf p
  let := F.nz i
  rw [Nat.cast_mul (m*p.val)] at h
  refine ⟨x,r,(div_le_div_of_nonneg_left hH (mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hm (F.prime _ p.property).pos))
    (Nat.cast_pos.mpr (D.radius_pos x r))) ?_).trans h⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right p.val (Nat.le_of_dvd (Nat.pos_of_neZero _) (hmv i)))) (Nat.cast_nonneg _)

/-- Consume the actual `EndpointInverse4.Rectangle`: its only decoder fields
are `.card` and `.dense`. No independent assumption of paid bias or of radial
transfer. `templates` depends on `D,n,δ,k`, never on `P` or its physical label. -/
private theorem eventual_finish (A K Dmode J : ℝ) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H; let δ := 1/L^K
      ∀ {s : ℕ} (D : PrimeBox (Fin s)) {Y Z : ℝ}, L^(3/100:ℝ) ≤ Y → exp (4/10*Y) ≤ (D.R.card:ℝ) →
        (H:ℝ)^(37/100:ℝ) ≤ Z → Z ≤ (H:ℝ)^(43/100:ℝ) →
        Rectangle D (descriptionSamples L) δ H (1*(H:ℝ)^(1/100000:ℝ)) (L^K) (2*L^(2*A)) →
        BoxTests.{u} D H Z A K Dmode J ε := by
  filter_upwards [eventually_of_paid.{u} K J hK hε, eventually_joint Dmode] with H run cost
  intro L δ s D Y Z hY hR hZ hZ' w S hterm ι inst F label hM hk ht leaf
  apply run F label hY hR hZ hZ' hterm
  intro i
  let T := DigitalDecode4.templates D (descriptionSamples L) δ (F.k i)
  refine ⟨T, cost _ _ hM ((w.card (F.k i)).trans_eq (one_mul _)), ?_⟩
  intro p hbig
  let := F.nz i
  let : NeZero p.val := ⟨(F.prime _ p.property).ne_zero⟩
  exact w.dense (F.hv i p) (F.hg i p) (F.rv i) label (F.k i) (hk i).1 (hk i).2 (F.t i) (ht i) (leaf i p) hbig

/-- Full physical `PrimeBox` caller. Choose `s=scaleAxes ⌈K⌉₊`, which is odd;
a larger fixed axis count works too. Choose a single global source list and
clean selector on the *original* prefix, as in `Columns.OnPrefix`; the result
is a common `E ⊆ Off.offSet` and strict smallness for every mode off `E`.
`hR` counts row primes (not the size of their moduli). -/
theorem eventually_box (s : ℕ) (A K Cg Dmode J : ℝ) (hs : scaleAxes ⌈K⌉₊ ≤ s)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : 2*A+2*K < Cg) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H
      ∀ {Y Z : ℝ}, L^(3/100:ℝ) ≤ Y → Y ≤ L^(8/100:ℝ) →
      (H:ℝ)^(37/100:ℝ) ≤ Z → Z ≤ (H:ℝ)^(43/100:ℝ) →
      ∀ (D : PrimeBox (Fin s)) (ur : ℝ) (u : Fin s → ℝ), D.InCells ur u (L^(-Cg)) →
        (∀ a (p : D.S a), (p.val:ℝ) ≤ exp (45/100*Y)) →
        (∀ r : D.R, (r.val:ℝ) ∈ Set.Icc (exp (40/100*Y)) (exp (51/100*Y))) →
        (∀ r : D.R, ∀ i j : Fin s, i ≠ j → sqrt ((r.val:ℝ)/((D.S i).card*((D.S j).card:ℝ))) ≤ exp (-(4/100)*Y)) →
        exp (4/10*Y) ≤ (D.R.card:ℝ) → BoxTests.{u} D H Z A K Dmode J ε := by
  have hinv := eventually_rectangle (F := K) (B := 2*A) (C := 2) (Cg := Cg) s hs hK (by linarith)
    (by norm_num) (by linarith) (by linarith) (by norm_num : (0:ℝ)<1/100000) zero_lt_one
  filter_upwards [eventual_finish.{u} A K Dmode J hK hε, hinv] with H finish inv
  intro L Y Z hY hY' hZ hZ' D ur u hc haxis hrow hpair hR
  exact finish D hY hR hZ hZ' (inv Y hY hY' D haxis hrow hpair ur u hc)

/-- Primary one-call specialization to the *actual* mesoscopic full-cell profile.
Axis/row prime sizes, row population, mixing, disjointness and radial cells all
come from `b` itself. No paid/inverse/grid/bias hypothesis. -/
theorem eventually_profile_box (s : ℕ) (A K Cg Dmode J : ℝ) (hs : scaleAxes ⌈K⌉₊ ≤ s)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hg : 2*A+2*K < Cg) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H
      ∀ {Y Z : ℝ}, L^(3/100:ℝ) ≤ Y → Y ≤ L^(8/100:ℝ) →
      (H:ℝ)^(37/100:ℝ) ≤ Z → Z ≤ (H:ℝ)^(43/100:ℝ) →
      ∀ (M : CellProfile4.Lanes (L^(-Cg))) (b : CellProfile4.Profile s M Y),
        BoxTests.{u} b.toPrimeBox H Z A K Dmode J ε := by
  filter_upwards [eventually_box.{u} s A K Cg Dmode J hs hA hK hg hε] with H run
  intro L Y Z hY hY' hZ hZ' M b
  exact run hY hY' hZ hZ' b.toPrimeBox b.ur b.u b.inCells b.axis_le b.row_bounds
    (fun r i j _ ↦ b.testBias r i j) (by simpa only [show (4/10:ℝ) = 40/100 by norm_num] using b.row_card_lower)

end
end Erdos970.MesoGeom14.Dense
