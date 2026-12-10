import Submission.NearMeanPairs
import Submission.MergeDP

/-! Direct interface to the cyclic pair counts and arbitrary exceptional
row tests in `MergeDP`. All digit gates are evaluated on the actual layout. -/

noncomputable section
namespace Erdos66.NearMean
open Filter Finset Topology Schedule
variable {P : ℕ → ℕ → Prop} {a r F : ℕ → ℕ} {c : ℕ} {pad : Bool}
variable {S : Ladder P a r F c pad} {A : Geom.Layout} {lag : ℕ}

/-- Freeze a shell's active tests; outside the active window its row is free. -/
def gateRow (A : Geom.Layout) (s f i d : ℕ) : Prop := A.lo s ≤ f → f < A.hi s → A.allowed f i d

/-- Joint, target-specific digit-row predicate on an actual antidiagonal,
with inclusive top factor `j`. Can carry any frozen bad-row test. -/
def rows (A : Geom.Layout) (L R : ℕ → ℕ → ℕ → Prop) (j n x : ℕ) : Prop :=
  ∀ f < j+1, L f (Radix.digit A.K f x) (Radix.digit A.M f x) ∧
    R f (Radix.digit A.K f (n-x)) (Radix.digit A.M f (n-x))

lemma gates_iff_rows (H : S.Aligned lag A) (s t n x : ℕ) : gates A s t n x ↔
    rows A (gateRow A s) (gateRow A t) (max s t) n x := by
  constructor
  · rintro ⟨h₁,h₂⟩ f _; exact ⟨h₁ f,h₂ f⟩
  · intro h; constructor <;> intro f hl hu
    · exact (h f (by rw [H.hi_eq] at hu; dsimp [Ladder.topEnd] at hu; omega)).1 hl hu
    · exact (h f (by rw [H.hi_eq] at hu; dsimp [Ladder.topEnd] at hu; omega)).2 hl hu

/-- Actual cyclic count for the two frozen `liveAt` gates. The cyclic pair is
ordered, with `a+b ≡ n`; no true stage cuts appear in this definition. -/
def cyclicRaw (A : Geom.Layout) (s t n : ℕ) : ℕ :=
  Radix.cyclicCount A.K A.M (gateRow A s) (gateRow A t) (max s t+1) n

lemma raw_rows_eq_cyclic (H : S.Aligned lag A) (L R : ℕ → ℕ → ℕ → Prop) (j n u : ℕ)
    (hper : S.U j ∣ S.B j) (hu : u+S.B j ≤ n+1) :
    PeriodMean.raw (rows A L R j n) u (S.B j) = Radix.cyclicCount A.K A.M L R (j+1) n := by
  classical
  have hB : Radix.prodBase A.M (j+1) = S.B j := by simpa only [H.hi_eq,Ladder.topEnd,Radix.prodBase,Geom.P] using H.period j
  have hU : Radix.prodBase A.K (j+1) = S.U j := by simpa only [H.hi_eq,Ladder.topEnd,Radix.prodBase,Geom.P] using H.labels j
  rw [← Radix.blockSet_card_eq A.K A.M L R (j+1) n u (hB ▸ S.B_pos _) (hU ▸ hB ▸ hper) (hB ▸ hu)]
  unfold PeriodMean.raw; congr 1; ext x
  simp only [mem_filter,Radix.mem_blockSet,hB,rows]

lemma raw_gates_eq_cyclic (H : S.Aligned lag A) (s t n u : ℕ) (hper : S.U (max s t) ∣ S.B (max s t))
    (hu : u+S.B (max s t) ≤ n+1) :
    PeriodMean.raw (gates A s t n) u (S.B (max s t)) = cyclicRaw A s t n := by
  have he : gates A s t n = rows A (gateRow A s) (gateRow A t) (max s t) n :=
    funext fun x ↦ propext (gates_iff_rows H s t n x)
  rw [he]; exact raw_rows_eq_cyclic H _ _ _ _ _ hper hu

/-- Pure full-period DP hypothesis; transfer supplies both the shifted block
identity and every geometric/weight estimate, including the boundary loss. -/
theorem fullFlat_of_cyclic (H : S.Aligned lag A) (hp : ∀ᶠ j in atTop, S.U j ∣ S.B j)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t →
      |densityInv S s t * cyclicRaw A s t n / S.B j - 1| ≤ ε) : FullFlat S A := by
  intro ε hε; filter_upwards [hp,hc ε hε] with j hj h s t n u he hst hu
  subst j; rw [raw_gates_eq_cyclic H s t n u hj hu]
  exact h s t n rfl hst

theorem tendsto_independentNear_of_cyclic (H : S.Aligned lag A) (hd : 2 ≤ lag)
    (hp : ∀ᶠ j in atTop, S.U j ∣ S.B j) {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ s t n : ℕ, max s t=j → Adj s t →
      |densityInv S s t * cyclicRaw A s t n / S.B j - 1| ≤ err j) :
    Tendsto (fun n : ℕ ↦ independentNear S lag A n / Real.log n) atTop (𝓝 1) := by
  apply tendsto_independentNear H hd (fullFlat_of_cyclic H hp ?_)
  intro ε hε; filter_upwards [hc,he.eventually_lt_const hε] with j hj hj' s t n e hst
  exact (hj s t n e hst).trans hj'.le

/-- One-hit exceptional bound, directly from the DP count of two arbitrary
row predicates. A union of exceptional rows can be charged by summation. -/
theorem exceptional_cyclic_le (H : S.Aligned lag A) (hd : 2 ≤ lag) : ∀ᶠ j in atTop,
    ∀ s t n : ℕ, max s t=j → Adj s t → S.U j ∣ S.B j →
    ∀ (Q : ℕ → Prop) (L R : ℕ → ℕ → ℕ → Prop) (ε : ℝ), 0 ≤ ε →
      (∀ x ∈ slice A s t n, Q x → rows A L R j n x) →
      densityInv S s t * Radix.cyclicCount A.K A.M L R (j+1) n ≤ ε*S.B j →
      weighted S lag A s t n Q ≤ 8*ε*Real.log n := by
  filter_upwards [exceptional_le H hd] with j hj s t n e hst hper Q L R ε hε hQ hc
  exact hj s t n e hst Q _ ε hε hQ (fun u hu ↦ by rwa [raw_rows_eq_cyclic H L R j n u hper hu])

end Erdos66.NearMean
