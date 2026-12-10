import Submission.Proof.Work.JointCalls19
import Submission.Proof.Work.TermDirty32
import Submission.Proof.Work.SplitDirty32
import Submission.Proof.Work12.BlueBase
import Submission.Proof.Work12.SplitBase
import Submission.Proof.Work.RootConclusion

/-! # Interleaving the split and compressed polar estimates

Every call is to a genuine good-input estimate (or to a supplied geometric
dispatch). The critical same-key cycle is broken by proving the two **bare**
compressed estimates independently of the split estimate at that key. Only then
is the split estimate used to close the nonbare compressed cases by completion.
-/

namespace Erdos1083.PolarJoint19
open PolarClaims5 PolarOuter19 PolarForest32
open Filter
open scoped EuclideanGeometry

private abbrev BareKey (m : Mode) (B s : ℕ) :=
  ∀ P, P+B=s → P ≤ B → 0 < P → TermDone m P B 0 0

private abbrev SplitKey (d s : ℕ) :=
  ∀ e f, (d-e)+(d-f)=s → e < d → f < d → SplitDone d e f

private abbrev TermKey (B s : ℕ) :=
  ∀ (m : Mode) (P e f : ℕ), (P-e)+(B-f)=s → P ≤ B → e < P → f < B → TermDone m P B e f

private abbrev Key (d s : ℕ) := SplitKey d s ∧ TermKey d s

/-- A split branch plus its already verified strict-leaf implementation. -/
private theorem finishSplit {d e f : ℕ} (he : e < d) (hf : f < d) (c : SplitGate d e f)
    (step : ∀ L, 2 ≤ L → ∀ ε : ℝ, 0 < ε → SplitBranch d e f L ε) : SplitDone d e f :=
  fun L hL ε hε ↦ step L hL ε hε <| PolarPeel32.split_dirty he hf hε.le hL
    fun t v ht hv hlt ↦ c.promoted t v ht hv hlt L hL ε hε

private theorem master {B s : ℕ}
    (witness : ∀ m, BareStep m) (splitBare : BareSplit) (splitPos : PositiveSplit)
    (reverse : ∀ m, ReverseStep m)
    (lower : ∀ b < B, ∀ u, Key b u) (earlier : ∀ u < s, Key B u) : Key B s := by
  have before (m : Mode) (p b t v : ℕ) (hpb : p ≤ b) (ht : t < p) (hv : v < b)
      (h : b < B ∨ b = B ∧ (p-t)+(b-v) < s) : TermDone m p b t v := by
    rcases h with h | ⟨rfl,h⟩
    · exact (lower b h ((p-t)+(b-v))).2 m p t v rfl hpb ht hv
    · exact (earlier ((p-t)+(b-v)) h).2 m p t v rfl hpb ht hv
  -- Phase 1a/b: the two honest coordinate-witness estimates, with same-mode bills.
  have doBare (m : Mode) (hw : m=.neg → BareKey .witt B s) : BareKey m B s := by
    intro P hs hPB hP
    by_cases hOne : P=1
    · exact fun _ hε ↦ termClaim_a_one m (by omega) hPB (by omega) hε
    have c : BareCalls m P B := {
      smaller := fun p b t v hp ht hv hb hlt ↦ before m p b t v hp ht hv (by omega)
      promoted := fun t v ht hv hlt ↦ before m P B t v hPB ht hv (by omega)
      witt := fun h ↦ hw h P hs hPB hP }
    intro ε hε
    exact witness m P B hPB (by omega) c ε hε <| PolarPeel32.term_dirty hP (by omega) hε.le
      fun t v ht hv hlt ↦ c.promoted t v ht hv (by omega) ε hε
  have bw : BareKey .witt B s := doBare .witt (by simp)
  have bn : BareKey .neg B s := doBare .neg (fun _ ↦ bw)
  have bare (m : Mode) : BareKey m B s := by cases m <;> assumption
  -- Phase 2: the split proof cannot access a nonbare compressed claim at this key.
  have split : SplitKey B s := by
    intro e f hk he hf
    have c : SplitGate B e f := {
      term := by
        intro m p b t v hp ht hv h
        rcases h with hl | ⟨rfl, (hl | ⟨rfl,rfl,hpB⟩)⟩
        · exact before m p b t v hp ht hv (Or.inl hl)
        · exact before m p b t v hp ht hv (Or.inr ⟨rfl,by omega⟩)
        · by_cases hsame : p+b=s
          · exact bare m p hsame hp ht
          · exact before m p b 0 0 hp ht hv (by omega)
      smaller := fun d' t v ht hv hlt ↦ (lower d' hlt _).1 t v rfl ht hv
      promoted := fun t v ht hv hlt ↦ (earlier ((B-t)+(B-v)) (by omega)).1 t v rfl ht hv }
    by_cases ha : B-e=1
    · exact fun L hL _ hε ↦ splitClaim_a_one ha hf hL hε.le
    by_cases hb : B-f=1
    · exact fun L hL _ hε ↦ splitClaim_b_one hb he hL hε.le
    by_cases hred : 0 < e
    · exact finishSplit he hf c (splitPos B e f he hf (by omega) (by omega) hred c)
    by_cases hblue : 0 < f
    · have h := finishSplit hf he c.swapped (splitPos B f e hf he (by omega) (by omega) hblue c.swapped)
      exact fun L hL ε hε ↦ splitClaim_swap (h L hL ε hε)
    have e0 : e=0 := by omega
    have f0 : f=0 := by omega
    subst e; subst f
    exact finishSplit he hf c (splitBare B (by omega) c)
  -- Phase 3: completion into dimension B preserves the key. Donor promotions
  -- strictly decrease the effective sum, so they cannot use the current claim.
  refine ⟨split, ?_⟩
  intro m P e f hk hPB he hf
  by_cases hpos : 0 < e+f
  · by_cases ha : P-e=1
    · exact fun _ hε ↦ termClaim_a_one m ha hPB hf hε
    by_cases hb : B-f=1
    · exact fun _ hε ↦ termClaim_b_one m hPB hb he hε.le
    exact reverse m P B e f hPB he hf (by omega) (by omega) hpos
      (split (B-P+e) f (by omega) (by omega) hf)
      (fun t hlt ht ↦ before m P B t f hPB ht hf (by omega))
  have e0 : e=0 := by omega
  have f0 : f=0 := by omega
  subst e; subst f
  exact bare m P (by omega) hPB he

/-- The joint ordering yields both full families. No key comparison lets one
recover the claim currently being proved, even when a nominal budget is unchanged. -/
theorem all (witness : ∀ m, BareStep m) (splitBare : BareSplit) (splitPos : PositiveSplit)
    (reverse : ∀ m, ReverseStep m) : AllSplits ∧ ∀ m, AllTerms m := by
  have keys : ∀ d s, Key d s := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d lower =>
      intro s
      induction s using Nat.strong_induction_on with
      | h s earlier => exact master witness splitBare splitPos reverse lower earlier
  exact ⟨fun d e f ↦ (keys d _).1 e f rfl, fun m P B e f ↦ (keys B _).2 m P e f rfl⟩

/-- Conditional endpoint for the reverse/one-sided-completion route. -/
theorem conjecture_of_reverse (witness : ∀ m, BareStep m) (splitBare : BareSplit)
    (splitPos : PositiveSplit) (reverse : ∀ m, ReverseStep m) :
    ∀ d : ℕ, 3 ≤ d → ∃ o : ℕ → ℝ, o =o[atTop] (1 : ℕ → ℝ) ∧
      ∀ᶠ n : ℕ in atTop, (minimalDistinctDistances (ℝ^d) n : ℝ) =
        (n : ℝ) ^ ((2 : ℝ) / (d : ℝ) - o n) :=
  RootConclusion.conjecture_of_split fun d hd ↦
    (all witness splitBare splitPos reverse).1 d 0 0 (by omega) (by omega) 4 (by decide)

end Erdos1083.PolarJoint19
