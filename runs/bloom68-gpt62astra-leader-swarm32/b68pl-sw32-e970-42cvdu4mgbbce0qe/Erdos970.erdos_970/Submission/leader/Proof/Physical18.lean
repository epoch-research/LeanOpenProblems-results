import Submission.Proof.PhysicalRow18
import Submission.Proof.Norm15
import Submission.Proof.Catalog16

/-!
# Literal Keys18 tests on the signed Row15 diagnostics

The sparse conversion needs period support only on the observed tiny primes
and on medium labels that survive the mask. Import `PhysicalRow18` alone
for the geometry and F0 (it needs only `SignedRow15` and `Keys18`).
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Physical18
open Finset Filter Brun18.DelMeso
open scoped Classical
noncomputable section

/-- The actual catalog statistic at the *observed* core, with both the
empirical histogram and its reciprocal model marked by the identical mask `S`. -/
def maskedDefect (H : ℕ → ℕ → Prop) (w : ℝ) (S : Finset ℕ) (n : ℕ) (r : List ℕ) : ℝ :=
  Catalog16.defect (HistLink15.lc w) (HistLink15.labels w) r (Row15.avoid H (Row15.small w) n)
    (fun _ ↦ 1) (fun j ↦ Catalog16.mark (Row15.medium w) S (Row15.hits H j))
    (Catalog16.mark (Row15.medium w) S (fun p ↦ 1/(p:ℝ)))

theorem masked_full (H : ℕ → ℕ → Prop) (w : ℝ) (n : ℕ) (r : List ℕ) :
    maskedDefect H w (Row15.medium w) n r = HistLink15.typedDefect H w n r := by
  have full (z : ℕ → ℝ) : Catalog16.mark (Row15.medium w) (Row15.medium w) z =
      (fun p : Row15.medium w ↦ z p) := by
    funext p; simp [Catalog16.mark, p.property]
  unfold maskedDefect; simp only [full]; rfl

/-- No condition on any medium prime *outside* the mask. -/
theorem masked_eq (a : ℤ) {q M : ℕ} (hq : 0 < q) (w : ℝ) (S : Finset ℕ) (n : ℕ) (r : List ℕ)
    (hs : Controls (Row15.small w) q M) (hS : Controls (Row15.medium w ∩ S) q M) :
    maskedDefect (Row15.slotHit a q) w S n r =
      maskedDefect (rowHit (-a) (Keys.trueRow (-a) M q)) w S n r := by
  unfold maskedDefect
  rw [avoid_eq_core a hq _ _ hs, avoid_rowHit]
  congr 1
  funext j p
  by_cases hp : (p:ℕ) ∈ S
  · have h := hS p (mem_inter.mpr ⟨p.property, hp⟩)
    simp only [Catalog16.mark, if_pos hp, Row15.hits, slotHit_iff a hq j h.1 h.2.1 h.2.2]
  · simp [Catalog16.mark, hp]

theorem typed_eq (a : ℤ) {q M : ℕ} (hq : 0 < q) (w : ℝ) (n : ℕ) (r : List ℕ)
    (hs : Controls (Row15.small w) q M) (hm : Controls (Row15.medium w) q M) :
    HistLink15.typedDefect (Row15.slotHit a q) w n r =
      HistLink15.typedDefect (rowHit (-a) (Keys.trueRow (-a) M q)) w n r := by
  simpa only [masked_full] using masked_eq a hq w (Row15.medium w) n r hs (by simpa using hm)

/-- A genuine `Keys.Test`: `B` can inspect exact slot length, observed core
cardinality, and the *signed* defect, so it can use either f445 or f461 scaling. -/
def maskedTest (a : ℤ) (w : ℝ) (S : Finset ℕ) (r : List ℕ) (B : ℕ → ℕ → ℝ → Prop) : Keys.Test :=
  fun n row ↦ B n (Keys.core (Row15.small w) (fun _ ↦ -a) n row).card
    (maskedDefect (rowHit (-a) row) w S n r)

theorem catalog_masked_iff (a : ℤ) (Y M : ℕ) {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q)
    (w : ℝ) (S : Finset ℕ) (r : List ℕ) (B : ℕ → ℕ → ℝ → Prop)
    (hs : Controls (Row15.small w) (m*Q) M) (hS : Controls (Row15.medium w ∩ S) (m*Q) M) :
    Keys.digit (-a) m Q ∈ Keys.catalog (maskedTest a w S r B) M Q (Keys.key (-a) Y M m) ↔
      let n := Row15.size a Y (m*Q)
      let H := Row15.slotHit a (m*Q)
      B n (Row15.avoid H (Row15.small w) n).card (maskedDefect H w S n r) := by
  rw [Keys.catalog_iff _ (-a) Y M hm hQ]; dsimp only [maskedTest]
  rw [← size_eq_length a Y (Nat.mul_pos hm hQ), avoid_eq_core a (Nat.mul_pos hm hQ) _ _ hs,
    masked_eq a (Nat.mul_pos hm hQ) w S _ r hs hS]

/-- Derive the control hypotheses from the exact f461 roughness and period support.
There is no divisibility assumption on medium primes outside `S`. -/
theorem grid_controls {w : ℝ} (hw : 1 ≤ w) {q M : ℕ} (S : Finset ℕ)
    (hf : ∀ p∈Row15.small (w^2), ¬p ∣ q)
    (hM₀ : ∀ p∈Row15.small w, p ∣ M) (hM₁ : ∀ p∈Row15.medium w ∩ S, p ∣ M) :
    Controls (Row15.small w) q M ∧ Controls (Row15.medium w ∩ S) q M := by
  have hw0 := zero_le_one.trans hw
  have bank (p : ℕ) (hp : p ∈ Row15.small w ∨ p ∈ Row15.medium w) : p ∈ Row15.small (w^2) := by
    apply (Mertens10.mem_primeBand (by norm_num) (sq_nonneg w)).2
    rcases hp with hp|hp
    · obtain ⟨hpp, h0, h1⟩ := (Mertens10.mem_primeBand le_rfl hw0).1 hp
      exact ⟨hpp, h0, h1.trans (by nlinarith)⟩
    · obtain ⟨hpp, h0, h1⟩ := (Mertens10.mem_primeBand hw0 (sq_nonneg w)).1 hp
      exact ⟨hpp, hw0.trans_lt h0, h1⟩
  exact ⟨fun p hp ↦ ⟨(mem_filter.mp hp).2, hf p (bank _ (Or.inl hp)), hM₀ p hp⟩,
    fun p hp ↦ ⟨(mem_filter.mp (mem_inter.mp hp).1).2, hf p (bank _ (Or.inr (mem_inter.mp hp).1)), hM₁ p hp⟩⟩

/-- In particular the literal primorial-times-mask product suffices, with no
further residue hypotheses. This is a support lemma, not a size bound on `M`. -/
theorem primorial_controls {w : ℝ} (hw : 1 ≤ w) {q : ℕ} (S : Finset ℕ)
    (hf : ∀ p∈Row15.small (w^2), ¬p ∣ q) :
    let M := primorial ⌊w⌋₊ * ∏ p∈S, p
    Controls (Row15.small w) q M ∧ Controls (Row15.medium w ∩ S) q M := by
  apply grid_controls hw S hf
  · intro p hp
    obtain ⟨hpp, _, hle⟩ := (Mertens10.mem_primeBand le_rfl (zero_le_one.trans hw)).1 hp
    exact dvd_mul_of_dvd_left (hpp.dvd_primorial_iff.2 ((Nat.le_floor_iff (zero_le_one.trans hw)).2 hle)) _
  · intro p hp; exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_inter.mp hp).2) _

/-- Reference (unthinned) normalized test. It reproduces f461's exact
alternatives on a table supporting the full medium bank. This particular
full-period test is not asserted to be affordable or rare. -/
def normalizedTest (a : ℤ) (w : ℝ) (K t : ℕ) (ε B ν : ℝ) : Keys.Test := fun n row ↦
  let U : ℝ := (Keys.core (Row15.small w) (fun _ ↦ -a) n row).card
  (n:ℝ) ≤ w^(K+1) ∧
  (ε*n*Row15.V (Row15.small w) < |U-n*Row15.V (Row15.small w)| ∨
    (0<U ∧ B*w^(-ν)*n≤U ∧ ∃r, SlotCost15.Ticket w n K t r ∧
      w^(-(K:ℝ)) ≤ (r.map (SlotCost15.rate w)).prod ∧ (r.map (SlotCost15.rate w)).prod≤1 ∧
      ε*U < |HistLink15.typedDefect (rowHit (-a) row) w n r|))

/-- The postcondition of f461, in both directions, on the exact row. -/
theorem normalized_iff (a : ℤ) (Y M : ℕ) {q : ℕ} (hq : 0 < q) (w : ℝ) (K t : ℕ) (ε B ν : ℝ)
    (hs : Controls (Row15.small w) q M) (hm : Controls (Row15.medium w) q M) :
    normalizedTest a w K t ε B ν (Keys.length (-a) Y q) (Keys.trueRow (-a) M q) ↔
      let n := Row15.size a Y q
      let U : ℝ := (Row15.avoid (Row15.slotHit a q) (Row15.small w) n).card
      (n:ℝ) ≤ w^(K+1) ∧
      (ε*n*Row15.V (Row15.small w) < |U-n*Row15.V (Row15.small w)| ∨
        (0<U ∧ B*w^(-ν)*n≤U ∧ ∃r, SlotCost15.Ticket w n K t r ∧
          w^(-(K:ℝ)) ≤ (r.map (SlotCost15.rate w)).prod ∧ (r.map (SlotCost15.rate w)).prod≤1 ∧
          ε*U < |HistLink15.typedDefect (Row15.slotHit a q) w n r|)) := by
  dsimp only [normalizedTest]
  rw [← size_eq_length a Y hq, avoid_eq_core a hq _ _ hs]
  simp_rw [typed_eq a hq w _ _ hs hm]

/-- Literal application of the actual `SlotCost15.normalized_anomaly` using
its original quantifier order. The output works at every period supporting
both banks. For masking/thinning use `catalog_masked_iff` instead. -/
theorem normalized_actual (K : ℕ) (δ c₀ : ℝ) (hd : 0<δ) (hc₀ : 0<c₀) :
    ∃ ε>0, ∀ (B ν : ℝ), 0<ν → ∀ᶠ w : ℝ in atTop, ∀ (b N Y d e : ℕ) (a : ℤ),
      1<b → 0<N → w=SlotCost15.base b N → 0<d → 0<e → d≤Y.sqrt → e≤Y.sqrt →
      let q := d.lcm e
      let t := SlotCost15.level b Y.sqrt d e / N
      t≤K → w^c₀ ≤ Row15.size a Y q → (∀p∈Row15.small (w^2), ¬p∣q) →
      (Y:ℝ)*Row15.V (Row15.small w)*(Row15.clip w t+δ)/q <
        |Row15.disc (Row15.Z a Y (Row15.small (w^2))) ((Y:ℝ)*Row15.V (Row15.small (w^2))) q| →
      ∀ M : ℕ, (∀p∈Row15.small w ∪ Row15.medium w, p∣M) →
        normalizedTest a w K t ε B ν (Keys.length (-a) Y q) (Keys.trueRow (-a) M q) := by
  obtain ⟨ε, hε, h⟩ := SlotCost15.normalized_anomaly K δ c₀ hd hc₀
  refine ⟨ε,hε,fun B ν hν ↦ ?_⟩
  filter_upwards [h B ν hν, eventually_ge_atTop (1 : ℝ)] with w h hw b N Y d e a hb hN heq hd' he' hdY heY q t ht hn hf hbad M hpM
  have hc := grid_controls hw (Row15.medium w) hf
    (fun p hp ↦ hpM p (mem_union_left _ hp)) (fun p hp ↦ hpM p (mem_union_right _ (mem_inter.mp hp).1))
  exact (normalized_iff a Y M (Nat.lcm_pos hd' he') w K t ε B ν hc.1 (by simpa using hc.2)).2
    (h b N Y d e a hb hN heq hd' he' hdY heY ht hn hf hbad)

end
end Erdos970.Physical18
