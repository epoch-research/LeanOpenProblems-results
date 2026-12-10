import Submission.SeamRemote
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Selecting one assignment uniformly over all signatures, with no independence between blocks. -/
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped BigOperators unitInterval
noncomputable section
namespace Erdos66.Seam
variable {V E Ω J : Type*}

def Subexp (S : ℕ → Finset J) (u : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ((S k).card : ℝ) ≤ Real.exp (η*u k)
variable [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem ae_blocks (S : ℕ → Finset J) (A : ℕ → J → Set Ω) (u : ℕ → ℝ)
    (hu : Summable u) (hbd : ∀ᶠ k in atTop, (∑ i ∈ S k, P.real (A k i)) ≤ u k) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ i ∈ S k, ω ∉ A k i := by
  let B := fun k ↦ ⋃ i ∈ S k, A k i
  have hs : Summable (fun k ↦ P.real (B k)) := by
    refine hu.of_norm_bounded_eventually_nat ?_
    filter_upwards [hbd] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_biUnion_finset_le ..).trans hk
  have hx := hs.tsum_ofReal_ne_top
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hx
  filter_upwards [ae_eventually_notMem hx] with ω hω
  filter_upwards [hω] with k hk i hi h
  exact hk (Set.mem_iUnion₂.mpr ⟨i,hi,h⟩)

theorem ae_uniform_of_tails (S : ℕ → Finset J) (u : ℕ → ℝ) (Y : ℕ → J → Ω → ℝ)
    (hscale : ∀ᶠ (k : ℕ) in atTop, (k : ℝ) ≤ u k) (hS : Subexp S u)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ᶠ k in atTop,
      ∀ i ∈ S k, P.real {ω | ε*u k < Y k i ω} ≤ C*Real.exp (-c*u k)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k, Y k i ω ≤ ε*u k := by
  have fixed (ε : ℝ) (he : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ i ∈ S k, Y k i ω ≤ ε*u k := by
    obtain ⟨C,c,hC,hc,hbd⟩ := ht ε he
    let A := fun k i ↦ {ω | ε*u k < Y k i ω}
    have hh := Real.summable_exp_nat_mul_iff.mpr (show -c/2 < 0 by linarith)
    have hF := ae_blocks (P:=P) S A _ (hh.mul_left C) (by
      filter_upwards [hscale,hS (c/2) (half_pos hc), hbd] with k hk hn hb
      calc
        (∑ i ∈ S k, P.real (A k i)) ≤ (S k).card • (C*Real.exp (-c*u k)) :=
          (S k).sum_le_card_nsmul _ _ hb
        _ ≤ Real.exp (c/2*u k)*(C*Real.exp (-c*u k)) := by
          rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hn (by positivity)
        _ = C*Real.exp ((u k)*(-c/2)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ C*Real.exp ((k:ℝ)*(-c/2)) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonpos_right hk (show -c/2 ≤ 0 by linarith))) hC)
    simpa only [A, Set.mem_ofPred_eq, not_lt] using hF
  have hc : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop, ∀ i ∈ S k, Y k i ω ≤ (1/((m:ℝ)+1))*u k :=
    ae_all_iff.mpr fun m ↦ fixed _ (by positivity)
  filter_upwards [hc] with ω hω ε he
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt he
  filter_upwards [hω m,hscale] with k hk hku i hi
  exact (hk i hi).trans (mul_le_mul_of_nonneg_right hm.le ((Nat.cast_nonneg k).trans hku))

theorem ae_uniform_good (p : V → I) (S : ℕ → Finset J) (u : ℕ → ℝ)
    (s : ℕ → J → E → Finset V) (q : ℕ → J → Finset E)
    (hscale : ∀ᶠ (k : ℕ) in atTop, (k : ℝ) ≤ u k) (hS : Subexp S u) {M : ℝ} (hM : 0 < M)
    (hm : ∀ᶠ k in atTop, ∀ i ∈ S k, mass p (s k i) (q k i) ≤ M*u k)
    (hd : ∀ᶠ k in atTop, ∀ i ∈ S k, ((q k i : Finset E) : Set E).PairwiseDisjoint (s k i)) :
    ∀ᵐ ω ∂law p, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k,
      |cnt (q k i) (hit ∘ s k i) ω - mass p (s k i) (q k i)| ≤ ε*u k := by
  apply ae_uniform_of_tails S u _ hscale hS
  intro ε he
  let t := min 1 (ε/(2*M))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have htε : t*(2*M) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨2,t*ε/2,by norm_num,by positivity,?_⟩
  filter_upwards [hm,hd,hscale] with k hmk hdk huk i hi
  let m := mass p (s k i) (q k i)
  let Z := cnt (q k i) (hit ∘ s k i)
  have hsub : {ω | ε*u k < |Z ω - m|} ⊆ {ω | m+ε*u k ≤ Z ω} ∪ {ω | Z ω ≤ m-ε*u k} := by
    intro ω hω; change _ < |Z ω - m| at hω; rcases lt_abs.mp hω with H | H
    · exact Or.inl (by change m+ε*u k ≤ Z ω; linarith)
    · exact Or.inr (by change Z ω ≤ m-ε*u k; linarith)
  obtain ⟨h1,h2⟩ := matching_deviation p (s k i) (q k i) (hdk i hi) t (ε*u k) ht.le (min_le_left ..)
  have hu0 : 0 ≤ u k := (Nat.cast_nonneg k).trans huk
  have hh : -t*(ε*u k)+t^2*m ≤ -(t*ε/2)*u k := by
    calc
      _ ≤ -t*(ε*u k)+t^2*(M*u k) := by gcongr; exact hmk i hi
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left htε (mul_nonneg ht.le hu0)]
  calc
    _ ≤ _ := measureReal_mono hsub (measure_ne_top (law p) _)
    _ ≤ _ := measureReal_union_le ..
    _ ≤ _ := add_le_add h1 h2
    _ ≤ _ := by grw [Real.exp_le_exp.mpr hh]; ring_nf; rfl

theorem ae_uniform_rare [DecidableEq V] (p : V → I) (S : ℕ → Finset J) (u : ℕ → ℝ)
    (s : ℕ → J → E → Finset V) (q : ℕ → J → Finset E) (D : ℕ → J → ℕ)
    (hscale : ∀ᶠ (k : ℕ) in atTop, (k : ℝ) ≤ u k) (hS : Subexp S u)
    (hend : ∀ᶠ k in atTop, ∀ i ∈ S k, ∀ e ∈ q k i, (s k i e).card ≤ 2)
    (hdeg : ∀ᶠ k in atTop, ∀ i ∈ S k, ∀ v, ((q k i).filter (fun e ↦ v ∈ s k i e)).card ≤ D k i)
    (hcols : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ S k, ((2*D k i+1 : ℕ) : ℝ) ≤ Real.exp (η*u k))
    (hm : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ i ∈ S k,
      (Real.exp ((2*D k i+1 : ℕ):ℝ) - 1) * mass p (s k i) (q k i) ≤ η*u k) :
    ∀ᵐ ω ∂law p, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ i ∈ S k,
      cnt (q k i) (hit ∘ s k i) ω ≤ ε*u k := by
  apply ae_uniform_of_tails S u _ hscale hS
  intro ε he
  refine ⟨1,ε/2,by norm_num,half_pos he,?_⟩
  filter_upwards [hend,hdeg,hcols (ε/4) (by positivity),hm (ε/4) (by positivity)]
    with k hk hkd hc hkm i hi
  calc
    _ ≤ _ := rare_upper p (s k i) (q k i) (D k i) (hk i hi) (hkd i hi) (ε*u k)
    _ ≤ Real.exp (ε/4*u k) * Real.exp (-(ε*u k)+ε/4*u k) := mul_le_mul (hc i hi) (Real.exp_le_exp.mpr (add_le_add_right (hkm i hi) _)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, one_mul]; congr 1; ring
end Erdos66.Seam
