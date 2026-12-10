import Submission.Proof.Coherent128Boundary
import Submission.Proof.Coherent128Outer

/-! # One coherent chart on every sufficiently large full covered square

`full_squares` is uniform before the modulus, translate and any masks.
`Conclusion` uses closed intervals of actual primes, including denominator
primes as mismatches. Its compact-band assertion is a genuine limit; its
log-bank assertion fixes the accuracy, then the exponent, then the square.
The cutoff in the last field can depend on the accuracy but the rational
at a given square, the dense-owner constants, and `J` cannot. -/
namespace Erdos970.Research.Coherent128
open Real Filter Finset Owners128 Focus127 Supply126 LinePack125
open scoped Classical Topology
noncomputable section

abbrev area (x : ℕ) : ℝ := ((x^2:ℕ):ℝ)
abbrev logs (x : ℕ) := log (area x)

/-- Exactly the sum over all nonmatching primes, not a conditional mass on
column factors. `Matches` tests the denominator unit as well as the residue. -/
def mismatch (a : ℤ) (f : ℚ) (lo hi : ℝ) : ℝ :=
  ∑ p ∈ (interval lo hi).filter (fun p => ¬ Matches f p (-(a:ZMod p))), (p:ℝ)⁻¹

theorem mismatch_eq (z : Square) (f : ℚ) (lo hi : ℝ) :
    mismatch z.a f lo hi = recip (bad z f (interval lo hi)) := by
  unfold mismatch recip
  congr 1; ext p; rw [mem_filter,mem_bad]

/-- A dense dyad of genuinely private, individually secondary-rich, *installed*
matched owners. Its two full-dyad endpoints are in [.47,.48] in exponent. -/
def DenseDyad (x n : ℕ) (a : ℤ) (f : ℚ) (K d : ℝ) (P : ℕ) (O : Finset ℕ) : Prop :=
  (∃ j : ℕ, P=2^j) ∧ (area x)^v₀ ≤ P ∧ 2*(P:ℝ) ≤ (area x)^w₀ ∧ d*P/logs x ≤ O.card ∧
    ∀ p ∈ O, p ∈ n.primeFactors ∧ P≤p ∧ p<2*P ∧ SharpRow x n a K p ∧ Matches f p (-(a:ZMod p))

theorem Cohort.dyad_output {z : Square} {f : ℚ} {K d : ℝ} {P : ℕ} {O : Finset ℕ} (c : Cohort z f K d P O)
    (bn : 1≤(z.N:ℝ)) : DenseDyad z.x z.n z.a f K d P O := by
  refine ⟨c.dyad,c.lower,c.upper,c.count,?_⟩
  intro p hp; obtain ⟨l,u,row,hit⟩ := c.rows p hp
  have hi : (p:ℝ)≤(z.N:ℝ)^w₀ := (by exact_mod_cast u.le : (p:ℝ)≤2*P).trans c.upper
  refine ⟨interval_installed bn 0 (show w₀≤1/2 by norm_num [w₀]) ?_,l,u,row,hit⟩
  exact (mem_interval (rpow_nonneg (Nat.cast_nonneg _) _)).mpr ⟨row.1,Nat.cast_nonneg _,hi⟩

/-- A single output predicate, for a family indexed by an arbitrary filter.
In particular the threshold for a fixed band or tolerance is not claimed
uniform in all bands or all tolerances simultaneously. -/
structure Conclusion {ι : Type*} (l : Filter ι) (x n : ι → ℕ) (a : ι → ℤ) (F : ι → ℚ) (K d : ℝ) (J : ℕ) : Prop where
  owners : ∀ v w : ℝ, 1/3<v → v<w → w<1/2 → Tendsto (fun i => mismatch (a i) (F i) ((area (x i))^v) ((area (x i))^w)) l (𝓝 0)
  targets : ∀ ε > (0:ℝ), ∃ M₀ > (0:ℝ), ∀ M ≥ M₀, ∀ᶠ i in l,
    mismatch (a i) (F i) ((logs (x i))^M) ((logs (x i))^(2*M)) < ε
  dense : ∀ᶠ i in l, ∃ P O, DenseDyad (x i) (n i) (a i) (F i) K d P O
  height : ∀ᶠ i in l, ((F i).den:ℝ)≤(logs (x i))^J ∧ 1+|(F i:ℝ)|/area (x i)≤(logs (x i))^J
  cofactor : ∀ ε > (0:ℝ), ∃ C : ℕ, 0<C ∧ ∀ᶠ i in l,
    mismatch (a i) (F i) ((logs (x i))^C) ((area (x i))^u₀) < ε

/-- Equivalence spelling out `large`: the asymptotic threshold is in `x`,
not in a cost parameter that might have been reset on a new completion. -/
theorem large_iff {H : Square → Prop} : (∀ᶠ z in large, H z) ↔ ∀ᶠ x : ℕ in atTop, ∀ n a (w : Full x n a), H ⟨x,n,a,w⟩ := by
  rw [large,eventually_comap]; constructor <;> intro h
  · filter_upwards [h] with x hx; exact fun n a w => hx ⟨x,n,a,w⟩ rfl
  · filter_upwards [h] with x hx; rintro ⟨y,n,a,w⟩ rfl; exact hx n a w

/-- Uniform across *all* large actual squares. Chart selection is before
any later accuracy or band. There is no exceptional word or new lift in
the ordinary and cofactor calls of `matched_tests`. -/
theorem full_squares : ∃ K > (0:ℝ), ∃ d > (0:ℝ), ∃ (J : ℕ) (F : Square → ℚ),
    Conclusion large Square.x Square.n Square.a F K d J := by
  obtain ⟨F,k,c,kp,cp,start⟩ := seed_chart
  obtain ⟨K,Kp,d,dp,rich⟩ := dense_matches kp.le cp.le
  have cohort := start.and rich |>.mono (fun z h => h.2 (F z) h.1)
  obtain ⟨J,height⟩ := ordinary_height kp.le cp.le Kp.le dp
  refine ⟨K,Kp,d,dp,J,F,⟨?_,?_,?_,?_,?_⟩⟩
  · intro v w hv vw hw
    apply Metric.tendsto_nhds.mpr; intro ε ep
    have half := half_pos ep; have vp : 0<v := by linarith only [hv]
    filter_upwards [start,outer_deletion kp.le cp.le hv vw hw half,(tendsto_rpow_atTop vp |>.comp area_grows).eventually_ge_atTop (ε/2)⁻¹] with z seed loss far
    rw [Real.dist_eq,sub_zero,mismatch_eq,abs_of_nonneg (sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact (closed_loss (rpow_nonneg (Nat.cast_nonneg _) w) half far).trans_lt (by linarith only [loss (F z) seed])
  · intro ε ep; obtain ⟨M₀,mp,loss⟩ := raw_deletion kp.le cp.le (half_pos ep)
    refine ⟨M₀,mp,?_⟩; intro M hm
    filter_upwards [start,loss M hm,(tendsto_rpow_atTop (mp.trans_le hm) |>.comp log_grows).eventually_ge_atTop (ε/2)⁻¹,log_grows.eventually_ge_atTop 0] with z seed del far hl
    rw [mismatch_eq]; exact (closed_loss (rpow_nonneg hl (2*M)) (half_pos ep) far).trans_lt (by linarith only [del (F z) seed])
  · filter_upwards [cohort,area_grows.eventually_ge_atTop 1] with z ⟨P,O,rc⟩ big
    exact ⟨P,O,rc.dyad_output big⟩
  · filter_upwards [start,cohort,height] with z seed rc ht; exact ht _ seed rc
  · intro ε ep
    obtain ⟨C,pos,del⟩ := defect_deletion kp.le cp.le Kp.le dp (lt_min ep (by norm_num : (0:ℝ)<1/2000)) (min_le_right ..)
    refine ⟨C,pos,?_⟩; filter_upwards [start,cohort,del] with z seed rc del
    rw [mismatch_eq]; exact (del (F z) seed rc).trans_le (min_le_left ..)

/-- Pullback does not require choosing another chart or subsequence. -/
theorem Conclusion.pull {ι κ : Type*} {l : Filter ι} {l' : Filter κ} {x n : ι → ℕ} {a : ι → ℤ} {F : ι → ℚ} {K d : ℝ} {J : ℕ}
    (h : Conclusion l x n a F K d J) {g : κ → ι} (t : Tendsto g l' l) : Conclusion l' (x ∘ g) (n ∘ g) (a ∘ g) (F ∘ g) K d J where
  owners v w hv vw hw := (h.owners v w hv vw hw).comp t
  targets ε ep := by obtain ⟨M₀,mp,loss⟩ := h.targets ε ep; exact ⟨M₀,mp,fun M hm => t.eventually (loss M hm)⟩
  dense := t.eventually h.dense
  height := t.eventually h.height
  cofactor ε ep := by obtain ⟨C,cp,loss⟩ := h.cofactor ε ep; exact ⟨C,cp,t.eventually loss⟩

end
end Erdos970.Research.Coherent128
