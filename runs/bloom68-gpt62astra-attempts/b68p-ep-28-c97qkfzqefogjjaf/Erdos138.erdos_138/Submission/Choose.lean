import Submission.Criteria
import Submission.Tables
import Submission.Multiplicity

/-! # Choosing the three coloring tables -/

namespace E138

/-- Apply the table lemma to the distinct words of a family having sufficient mass.
The protection set is independent of this filter. -/
private theorem exists_family_table {σ κ : Type*} [Fintype σ] [DecidableEq κ]
    {k L CB PB : ℕ} (W : σ → Word κ k) (protect : Finset (Word κ k))
    (pre : κ → Bool) {d H : ℝ} (hL : 0 < L) (hd : 1 ≤ d) (hH : 0 ≤ H)
    (hC : (Finset.univ.image W).card ≤ CB) (hP : protect.card ≤ PB)
    (hc : ∀ s v, count (W s) v ≤ L) (hp : ∀ w ∈ protect, ∀ v, count w v ≤ 2)
    (hcost : (2 : ℝ) * CB * Real.exp (-(Real.exp (-d)) * ((k : ℝ) / 4) / (4 * L)) +
      PB * Real.exp ((k : ℝ) - d * H / 2) < 1) :
    ∃ b : κ → Bool,
      (∀ s, (k : ℝ) / 4 ≤ mass (W s) → ∀ c : Bool,
        Real.exp (-d) * ((k : ℝ) / 4) / 4 ≤ (hits (W s) (fun v => xor (pre v) (b v)) c : ℝ)) ∧
      (∀ w ∈ protect, (hits w b true : ℝ) ≤ H) := by
  classical
  let create := (Finset.univ.image W).filter fun w => (k : ℝ) / 4 ≤ mass w
  have hsize : create.card ≤ CB := (Finset.card_filter_le ..).trans hC
  obtain ⟨b, hb, hb'⟩ := exists_table hL create protect pre d ((k : ℝ) / 4) H hd (by positivity) hH
    (fun _ hw => (Finset.mem_filter.mp hw).2) (by
      intro w hw
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
      exact hc s) hp (by
      refine lt_of_le_of_lt ?_ hcost
      gcongr)
  refine ⟨b, ?_, hb'⟩
  intro s hs
  exact hb _ (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem W (Finset.mem_univ s), hs⟩)

/-- Choose the base colors, the residue-key flips, and finally the exact-key flips. -/
theorem choose_tables {σ : Type*} [Fintype σ] {k r T l u YB MB BB AB : ℕ} {q : ℝ}
    (Y E : σ → Fin k → ℕ) (law : ∀ s, Law r T (Y s) (E s)) (P : ℕ → ℕ)
    (hP : ∀ v, (P v).Prime ∧ k < P v) (hl : 0 < l) (hq : 1 ≤ q)
    (hY : (Finset.univ.image Y).card ≤ YB)
    (hM : (Finset.univ.image (fun s => med l u P (law s).C (Y s) (E s))).card ≤ MB)
    (hB : (Finset.univ.image (fun s => big u (Y s) (E s))).card ≤ BB)
    (hA : Fintype.card σ ≤ AB) (hbu : Budget k l YB MB BB AB q) :
    ∃ (f : ℕ → Bool) (g j : ℕ × ℕ → Bool), ∀ s,
      Certificates l u q P (law s).C (Y s) (E s) f g j := by
  classical
  have hS : (Finset.univ.image (fun s => small l (Y s))).card ≤ YB := calc
    _ = ((Finset.univ.image Y).image (small l)).card := by simp only [Finset.image_image, Function.comp_def]
    _ ≤ _ := Finset.card_image_le.trans hY
  obtain ⟨f, hf, _⟩ := exists_family_table (PB := 0) (d := 1) (H := 0)
    (fun s => small l (Y s)) ∅ (fun _ => false) hl le_rfl le_rfl hS (by simp)
    (fun s => count_small_le l (Y s)) (by simp) (by simpa using hbu.smallCost)

  -- Protection counts all progressions, including ones with a low-mass creation word.
  have numProtect (V : σ → Word (ℕ × ℕ) k) : (Finset.univ.image V).card ≤ AB :=
    Finset.card_image_le.trans (by simpa using hA)
  have countProtect (V : σ → Word (ℕ × ℕ) k) (hV : ∀ s v, count (V s) v ≤ 2) :
      ∀ w ∈ Finset.univ.image V, ∀ v, count w v ≤ 2 := by
    intro w hw
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hw
    exact hV s

  let R (s : σ) := residue P (law s).C (Y s) (E s)
  have prime := fun v => (hP v).1
  have above := fun v => (hP v).2
  obtain ⟨g, hg, hg'⟩ := exists_family_table (L := 2) (H := (k : ℝ) / 1000)
    (fun s => med l u P (law s).C (Y s) (E s)) (Finset.univ.image R) (fun v => f v.1)
    (by decide) hq (by positivity) hM (numProtect R)
    (fun s => count_med_le_two (law s) P prime above l u)
    (countProtect R (fun s => count_residue_le_two (law s) P prime above)) hbu.medCost

  let X (s : σ) := exactWord (Y s) (E s)
  have hlast : 1 ≤ lastRate q := by
    rw [lastRate, le_div_iff₀ (Real.exp_pos _), one_mul]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (zero_le_one.trans hq))).trans hq
  obtain ⟨j, hj, hj'⟩ := exists_family_table (L := 2) (H := Real.exp (-q) * (k : ℝ) / 1000)
    (fun s => big u (Y s) (E s)) (Finset.univ.image X) (fun v => midColor f g (v.1, v.2 % P v.1))
    (by decide) hlast (by positivity) hB (numProtect X) (fun s => count_big_le_two (law s) u)
    (countProtect X (fun s => count_exactWord_le_two (law s))) hbu.bigCost

  refine ⟨f, g, j, fun s => ⟨?_, hg s, hj s, ?_, ?_⟩⟩
  · simpa using hf s
  · exact hg' _ (Finset.mem_image_of_mem R (Finset.mem_univ s))
  · exact hj' _ (Finset.mem_image_of_mem X (Finset.mem_univ s))

end E138
