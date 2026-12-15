import Submission.SynchronizedGaps.Joint

/-!
# Sequential form of the synchronized initial interval

Every member of the joint set has a single strictly increasing tower
parameter sequence and a single sequence of positive raw gaps which is
realized by globally consecutive primes at *each* chosen scale.  The
normalized gaps converge in the base-log normalization.
-/

open Filter Finset Set Real
open scoped Topology
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace SynchronizedGaps

open Maynard.PrimeDifferenceLimits Maynard.SixthConsecutive

/-- Diagonal extraction from the exact, jointly quantified approximation
property. -/
theorem sequence_of_joint_approx {r : ℕ} (f : Fin r → ℕ → ℕ) (C : ℝ)
    (happrox : ∀ ε : ℝ, 0 < ε → ∀ T : ℕ,
      ∃ t : ℕ, T ≤ t ∧ ∃ d : ℕ, 0 < d ∧
        |(d : ℝ) / Real.log (tower t : ℝ) - C| < ε ∧
        ∀ s : Fin r, GapAt (f s t) d) :
    ∃ t d : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d n) ∧
      (∀ n s, GapAt (f s (t n)) (d n)) ∧
      Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) := by
  classical
  have happ (n : ℕ) : ∃ t : ℕ, n ≤ t ∧ ∃ d : ℕ, 0 < d ∧
      |(d : ℝ) / Real.log (tower t : ℝ) - C| < 1 / ((n : ℝ) + 1) ∧
      ∀ s : Fin r, GapAt (f s t) d := by
    exact happrox (1 / ((n : ℝ) + 1)) (by positivity) n
  choose t ht d hd hclose hgap using happ
  have htend : Tendsto t atTop atTop := Filter.tendsto_atTop_mono ht tendsto_id
  have hlim : Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ))
      atTop (𝓝 C) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' ?_ ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact Filter.Eventually.of_forall (fun _ => dist_nonneg)
    · exact Filter.Eventually.of_forall (fun n => by
        simpa only [Real.dist_eq] using (hclose n).le)
  obtain ⟨φ, hφ, htmono⟩ := Filter.strictMono_subseq_of_tendsto_atTop htend
  refine ⟨t ∘ φ, d ∘ φ, htmono, ?_, ?_, ?_⟩
  · intro n
    exact hd (φ n)
  · intro n s
    exact hgap (φ n) s
  · simpa only [Function.comp_def] using hlim.comp hφ.tendsto_atTop

/-- A joint limit admits actual synchronized gap sequences. -/
theorem jointSet_sequence {r : ℕ} (f : Fin r → ℕ → ℕ) {C : ℝ}
    (hC : C ∈ jointSet f) :
    ∃ t d : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d n) ∧
      (∀ n s, GapAt (f s (t n)) (d n)) ∧
      Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) :=
  sequence_of_joint_approx f C (jointSet_approx f hC)

/-- Strong simultaneous recurrence on an initial interval, in sequence form. -/
theorem joint_initial_interval_sequences {r : ℕ} (f : Fin r → ℕ → ℕ)
    (hdom : ∀ᶠ t : ℕ in atTop, ∀ s, tower t ≤ f s t) :
    ∃ c : ℝ, 0 < c ∧ c ≤ sixthWindow ∧ ∀ C : ℝ, 0 ≤ C → C ≤ c →
      ∃ t d : ℕ → ℕ, StrictMono t ∧ (∀ n, 0 < d n) ∧
        (∀ n s, GapAt (f s (t n)) (d n)) ∧
        Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ)) atTop (𝓝 C) := by
  obtain ⟨c, hc, hcw, happ⟩ := joint_initial_interval f hdom
  exact ⟨c, hc, hcw, fun C hC hCc =>
    sequence_of_joint_approx f C (happ C hC hCc)⟩

/-- A positive base-log target forces the synchronized raw gaps themselves
to tend to infinity; this is not a fixed-gap recurrence. -/
theorem positive_joint_gap_tendsto (t d : ℕ → ℕ) (ht : StrictMono t)
    {C : ℝ} (hC : 0 < C)
    (hlim : Tendsto (fun n => (d n : ℝ) / Real.log (tower (t n) : ℝ))
      atTop (𝓝 C)) : Tendsto d atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (tower (t n) : ℝ)) atTop atTop := by
    have htower : Tendsto (fun n : ℕ => (tower (t n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_tower.comp ht.tendsto_atTop)
    exact Real.tendsto_log_atTop.comp htower
  have hprod : Tendsto (fun n : ℕ => (C / 2) * Real.log (tower (t n) : ℝ))
      atTop atTop := Filter.Tendsto.const_mul_atTop (by linarith) hlog
  have hbound : ∀ᶠ n : ℕ in atTop,
      (C / 2) * Real.log (tower (t n) : ℝ) ≤ (d n : ℝ) := by
    have hnear := hlim.eventually (Ioi_mem_nhds (show C / 2 < C by linarith))
    filter_upwards [hnear, hlog.eventually_gt_atTop 0] with n hn hl
    exact (le_div_iff₀ hl).mp hn.le
  have hreal : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono' atTop hbound hprod
  exact tendsto_natCast_atTop_iff.mp hreal

/-- Any finite family of divergent natural-number sequences has one common
subsequence along which all its members are strictly increasing. -/
theorem finite_common_strictMono {r : ℕ} (m : Fin r → ℕ → ℕ)
    (hm : ∀ s, Tendsto (m s) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s, StrictMono (m s ∘ φ) := by
  induction r with
  | zero =>
    exact ⟨id, strictMono_id, fun s => Fin.elim0 s⟩
  | succ r ih =>
    let m' : Fin r → ℕ → ℕ := fun s => m s.castSucc
    obtain ⟨φ, hφ, hprior⟩ := ih m' (fun s => hm s.castSucc)
    have hlast : Tendsto (m (Fin.last r) ∘ φ) atTop atTop :=
      (hm (Fin.last r)).comp hφ.tendsto_atTop
    obtain ⟨ψ, hψ, hnew⟩ := Filter.strictMono_subseq_of_tendsto_atTop hlast
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro s
    refine Fin.lastCases ?_ (fun i => ?_) s
    · simpa only [Function.comp_assoc] using hnew
    · simpa only [m', Function.comp_assoc] using (hprior i).comp hψ

#print axioms sequence_of_joint_approx
#print axioms jointSet_sequence
#print axioms joint_initial_interval_sequences
#print axioms finite_common_strictMono
#print axioms positive_joint_gap_tendsto

end SynchronizedGaps
