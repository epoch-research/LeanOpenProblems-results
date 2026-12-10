import Submission.RollEdges5
import Submission.RollSlices11
import Submission.RollRate25
import Submission.RollFarFamily18

/-! # Actual stage tests imply an asymptotic ordered representation function

The four types of tests below are the near good, near bad, middle-remote and
tiny summand tests for the rolling model. Their individual finite Bernoulli
estimates must be supplied by the corresponding graph concentration results.
Only the good tests are unioned over compressed signatures. All arithmetic,
horizon handling, finite unions and compactness in this assembly are explicit.
-/

namespace Erdos66.Roll.Model
open Filter Finset AdditiveCombinatorics
open scoped Topology
variable (M : Model)

/-- Sampling the actual finite key universe with the actual compensated rates. -/
noncomputable def prob5 (B : ℕ) (P : (Key → Bool) → Prop) : ℝ :=
  Bern.prob (fun i : M.keyUniverse B ↦ M.rate i.val) (fun b ↦ P (M.liftMask B b))

/-- Signed absolute fluctuation of a good-pair slice. -/
def goodHit5 (v n : ℕ) (uv : Bool × Bool) (g : ℝ) (on : Key → Bool) : Prop :=
  let i := adj (v-1) uv.1
  let j := adj (v-1) uv.2
  let E := M.goodPairs n i j
  g ≤ |(M.onCount i j E on : ℝ) - M.pairMean M.rate i j E|

def badHit5 (v n : ℕ) (uv : Bool × Bool) (x : ℝ) (on : Key → Bool) : Prop :=
  let i := adj (v-1) uv.1
  let j := adj (v-1) uv.2
  x ≤ (M.onCount i j (M.badPairs n i j) on : ℝ)

def midHit5 (v n : ℕ) (rs : ℕ × ℕ) (x : ℝ) (on : Key → Bool) : Prop :=
  x ≤ (M.onCount rs.1 rs.2 (M.pairs n rs.1 rs.2 (M.midKeep n v rs.2)) on : ℝ)

def tinyHit5 (n : ℕ) (ε : ℝ) (on : Key → Bool) : Prop :=
  2 * ε * Real.log ((n:ℝ)+1) ≤ ((M.orientedTiny n on).card : ℝ)

/-- Per-stage conclusions of the finite graph tail work. No sample outside
its true stage or beyond the actual finite horizon is tested. -/
structure GraphTail5 (v d : ℕ) (g x pg pr : ℝ) : Prop where
  good : ∀ B n, n ∈ Ico (M.N v) (M.N (v+1)) → n ≤ B → ∀ uv,
    M.prob5 B (M.goodHit5 v n uv g) ≤ pg
  bad : ∀ B n, n ∈ Ico (M.N v) (M.N (v+1)) → n ≤ B → ∀ uv,
    M.prob5 B (M.badHit5 v n uv x) ≤ pr
  mid : ∀ B n, n ∈ Ico (M.N v) (M.N (v+1)) → n ≤ B → ∀ rs ∈ M.midFamily v d,
    M.prob5 B (M.midHit5 v n rs x) ≤ pr

open scoped Classical in
/-- A cardinal bound separately for each of the four good slices. -/
def Entropy5 (v : ℕ) (a : ℝ) : Prop := ∀ uv : Bool × Bool,
  let i := adj (v-1) uv.1
  let j := adj (v-1) uv.2
  (((Ico (M.N v) (M.N (v+1))).image (fun n ↦ M.edges i j (M.goodPairs n i j))).card : ℝ) ≤ a

/-- Deterministic pointwise implication proved by comparing all four tests
to the prescribed intensity. -/
def Cover5 (v d : ℕ) (ε F tol : ℝ) : Prop := ∀ n ∈ Ico (M.N v) (M.N (v+1)), ∀ on : Key → Bool,
  let g := ε * Real.log (M.N v)
  let x := g / F
  tol * Real.log n < |(sumRep (M.selected on) n : ℝ)-Real.log n| →
    (∃ uv, M.goodHit5 v n uv g on) ∨ (∃ uv, M.badHit5 v n uv x on) ∨
      (∃ rs ∈ M.midFamily v d, M.midHit5 v n rs x on) ∨ M.tinyHit5 n ε on

/-- One finite-stage estimate in terms of the actual masks, at the canonical
thresholds with separate graph tails, raw-exception means and profile count. -/
theorem probStage5 {v d : ℕ} {ε F a pg pr tol : ℝ} (hF : 4*(d:ℝ)+7 ≤ F)
    (hp : 0 ≤ pg) (hr : 0 ≤ pr) (he : M.Entropy5 v a)
    (hg : M.GraphTail5 v d (ε * Real.log (M.N v)) (ε * Real.log (M.N v) / F) pg pr)
    (ht : ∀ B n, n ∈ Ico (M.N v) (M.N (v+1)) → n ≤ B → M.prob5 B (M.tinyHit5 n ε) ≤ pr)
    (hc : M.Cover5 v d ε F tol) (B : ℕ) :
    M.prob5 B (M.failStage B v fun n r ↦ |(r:ℝ)-Real.log n| ≤ tol*Real.log n) ≤
      4*a*pg + ((M.N (v+1)-M.N v : ℕ) : ℝ)*(F*pr) := by
  classical
  let J := (univ : Finset (Bool×Bool)).disjSum ((M.midFamily v d).disjSum (univ : Finset Unit))
  let g := ε * Real.log (M.N v)
  let x := g / F
  let i := fun uv : Bool×Bool ↦ adj (v-1) uv.1
  let j := fun uv : Bool×Bool ↦ adj (v-1) uv.2
  let E := fun (uv : Bool×Bool) (n : ℕ) ↦ M.goodPairs n (i uv) (j uv)
  let raw (n : ℕ) : (Bool×Bool) ⊕ (ℕ×ℕ) ⊕ Unit → (Key → Bool) → Prop :=
    Sum.elim (fun uv ↦ M.badHit5 v n uv x) (Sum.elim (fun rs ↦ M.midHit5 v n rs x) (fun _ ↦ M.tinyHit5 n ε))
  have hcard : (J.card : ℝ) ≤ F := by
    apply le_trans _ hF
    have h := M.card_midFamily v d
    have hj : J.card = 4+(M.midFamily v d).card+1 := by simp [J]; omega
    exact_mod_cast (show J.card ≤ 4*d+7 by omega)
  have hF0 : 0 ≤ F := (by positivity : 0 ≤ (J.card:ℝ)).trans hcard
  have hh := M.prob_failStage_le_packet_tests M.rate B v (fun k ↦ M.rate_valid k.val)
    (fun n r ↦ |(r:ℝ)-Real.log n| ≤ tol*Real.log n) i j E (fun _ ↦ J) raw
    (fun _ _ ↦ pr) g pg a (F*pr) hp (mul_nonneg hF0 hr) he (fun uv n hn hnB ↦ hg.good B n hn hnB uv)
    (by
      intro n hn hnB z hz
      rcases z with uv | rs
      · exact hg.bad B n hn hnB uv
      rcases rs with rs | u
      · exact hg.mid B n hn hnB rs (by simpa [J] using hz)
      · exact ht B n hn hnB)
    (by intro n hn; simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard hr)
    (by
      intro n hn _ b hfail
      rcases hc n hn (M.liftMask B b) (lt_of_not_ge hfail) with ⟨uv,huv⟩|⟨uv,huv⟩|⟨rs,hrs,hr⟩|hr
      · exact Or.inl ⟨uv,huv⟩
      · exact Or.inr ⟨.inl uv,by simp [J],huv⟩
      · exact Or.inr ⟨.inr (.inl rs),by simp [J,hrs],hr⟩
      · exact Or.inr ⟨.inr (.inr ()),by simp [J],hr⟩)
  simpa only [prob5, Fintype.card_prod, Fintype.card_bool, Nat.cast_ofNat, Nat.cast_mul, show (2:ℝ)*2=4 by norm_num] using hh

/-- Final finite-law to limit step. All hypotheses are now on the actual
rolling model `M`, including its compensated key law and actual pair sets.
A single global key assignment realizes the asymptotic. -/
theorem stageSolve5 (hl : Monotone M.left) (width : ℕ → ℕ) (eps F : ℕ → ℝ) (tol : ℕ → ℝ) (D : ℝ)
    (htol : Tendsto tol atTop (𝓝 0)) (hF : ∀ d : ℕ, 4*(d:ℝ)+7 ≤ F d)
    (hent : ∀ᶠ v in atTop, M.Entropy5 v (Real.exp (D*Real.log (M.L v))))
    (hgraph : ∀ᶠ v in atTop, M.GraphTail5 v (width v) (eps (width v)*Real.log (M.N v))
      (eps (width v)*Real.log (M.N v)/F (width v))
      (8*Real.exp (-((D+1)*Real.log (M.L v)))) (4*Real.exp (-(4*Real.log (M.N v)))))
    (htiny : ∀ᶠ v in atTop, ∀ B n, n ∈ Ico (M.N v) (M.N (v+1)) → n ≤ B →
      M.prob5 B (M.tinyHit5 n (eps (width v))) ≤ 4*Real.exp (-(4*Real.log (M.N v))))
    (hcover : ∀ᶠ v in atTop, M.Cover5 v (width v) (eps (width v)) (F (width v)) (tol v))
    (hsum : Summable fun v ↦ 4*Real.exp (D*Real.log (M.L v))*(8*Real.exp (-((D+1)*Real.log (M.L v)))) +
      ((M.N (v+1)-M.N v : ℕ) : ℝ)*(F (width v)*(4*Real.exp (-(4*Real.log (M.N v)))))) :
    ∃ on : Key → Bool, Tendsto (fun n ↦ (sumRep (M.selected on) n : ℝ)/Real.log n) atTop (𝓝 1) := by
  apply M.exists_one_of_packet_budget hl M.rate M.rate_valid tol _ htol hsum
  · intro v
    have h : 0 ≤ F (width v) := (by positivity : (0:ℝ) ≤ 4*(width v:ℝ)+7).trans (hF _)
    positivity
  · filter_upwards [hent, hgraph, htiny, hcover] with v he hg ht hc
    exact M.probStage5 (hF _) (by positivity) (by positivity) he hg ht hc

end Erdos66.Roll.Model
