import Submission.Proof.Packet126Inputs
import Submission.Proof.Packet126Scales

/-! # Covered124/Common (10)–(12): fixed-table empirical menus

Main entry points:
* `physical_catalogue`: one common catalogue of short records for all
  owners with high gridded masked population score; literal CRT rule,
  same installed glyph at sampled primes and at the target.
* `weak_catalogue`, `Slots.exists_honest_fit`: arbitrary shared trial-blind
  coefficient, exact honest record and rational weak-list certificate.
* `trial_moment`, `Record.uniform_moment`: (11)–(12), independent of how
  the record was obtained, including for spurious separated records.
* `catalogue_log`, `catalogue_sublinear`, `eventually_dyad_cost`: bit cost
  (in nats) and real-scale specialization of the finite moment price.

The score in `physical_catalogue` starts **after** physical recentering and
rounding the smooth weight. No group-selection, Fourier tail, prime-density
or physical height theorem is assumed by the underlying finite modules.
-/
namespace Erdos970.Research.Packet126
open Finset LinePack125 Filter Real
open scoped BigOperators Topology
noncomputable section

/-- Finite (10)–(12), with one actual residue table `g` in both roles. The
only per-owner finite advice is the grid cell and the sampled name/digit
pairs. `weight` (including extra numerical masks) receives *no* digits.
The last conjunct of (13), if needed, is supplied by `Record.compatible`.
-/
theorem physical_catalogue {r k d G V m S j Y Qhi : ℕ} (A : Slots r)
    (bound : ∀ i x, A.name i x < V) (cap : ∀ i, k ≤ A.len i) (lo : ∀ i, d ≤ A.len i)
    (hk : 0 < k) (hd : 0 < d) (hG : 0 < G) (hV : 0 < V) {B : Bank} {W : ℚ} (win : Window B Y W)
    (upper : ∀ q ∈ B.Q, q ≤ Qhi) (h : ℤ) (hh : ∀ q ∈ B.Q, (h : ZMod q) ≠ 0)
    (weight : Fin G → ℕ → (Fin r → ℕ) → ℂ) (hw : ∀ b q, q ∈ B.Q → ∀ n, ‖weight b q n‖ ≤ 1)
    (H : Finset ℕ) (g : Glyph) (grid : ℕ → Fin G) {δ : ℚ} (hδ : 0 < δ)
    (collision : (r*k : ℝ)^2/d ≤ δ)
    (eraseCost : momentBudget r k j Y (V^r) Qhi W ≤ (δ : ℝ) * ((S+1 : ℕ) * (δ : ℝ)^(2*j)))
    (high : ∀ p ∈ H, 4 * (δ : ℝ) ≤ ∑ q ∈ B.Q, (B.weight q : ℝ) *
      ‖𝔼 y, A.integrand bound (crtRule h weight) m h (grid p)
        (residueDigits hV (fun s => g s p)) (fun q => g q p) q y‖) :
    let I := catalogue r k G V
    let M := fun R : Record r k G V => R.menu (crtRule h weight) m h S δ
    Real.log I.card ≤ Real.log G + 2*(r : ℝ)*k*Real.log V ∧
      (∀ R ∈ I, Width B (M R) S) ∧
      (∀ R ∈ I, erased B (candidates (R.score (crtRule h weight) m h) δ) S ≤ (δ : ℝ)) ∧
      (∀ p ∈ H, ∃ R ∈ I, Fits B g (M R) δ p) := by
  let C : Rule r G V := crtRule h weight
  have hc (b q) (hq : q ∈ B.Q) (u : Row r V) : ‖C b q u‖ ≤ 1 := crtRule_bound h b q u (hw b q hq _)
  obtain ⟨_,width,fits⟩ := weak_catalogue A bound cap lo hk hd win upper h hh C hc H g grid _ hδ collision eraseCost high
  refine ⟨catalogue_log _ _ _ _ hG hV, width, ?_, fits⟩
  intro R hR
  have dt : (0:ℝ) < δ := by exact_mod_cast hδ
  exact (R.erased_le hR C win upper hk dt hh hc).trans ((div_le_iff₀ (by positivity)).mpr eraseCost)

/-- Round a positive real threshold slightly *up* to use the rational
LinePack125 interface: `5τ` of input then pays the finite `4δ` test.
Both numerical loss tests are monotone in this direction. -/
theorem rounded_threshold {τ E risk : ℝ} {S j : ℕ} (ht : 0 < τ) (hr : risk ≤ τ)
    (hm : E ≤ τ*((S+1 : ℕ)*τ^(2*j))) :
    ∃ δ : ℚ, τ ≤ (δ:ℝ) ∧ 0 < δ ∧ 4*(δ:ℝ) ≤ 5*τ ∧ risk ≤ δ ∧
      E ≤ (δ:ℝ)*((S+1 : ℕ)*(δ:ℝ)^(2*j)) := by
  obtain ⟨δ,lo,hi⟩ := exists_rat_btwn (show τ < (5/4:ℝ)*τ by linarith)
  refine ⟨δ,lo.le,by exact_mod_cast ht.trans lo,by linarith,hr.trans lo.le,hm.trans ?_⟩
  gcongr; exact (ht.trans lo).le

/-- Why a *fixed* order suffices for the powers in Common. These weaker
arithmetic margins follow, e.g., from `r ≥ 500(b+1)` and `M > 10000b`.
The real bound `(a=M/8)` includes the additional `b` needed for the
measure of oversized lists to be smaller than the required fit. -/
theorem common_order_margins (M b : ℝ) (r : ℕ) (hM : 0 < M) (hr : 0 < r)
    (slots : 500*b ≤ r) (scale : 100*b < M) :
    let j := ⌈5*M/r⌉₊
    2*M < (r*j : ℕ)/2 ∧ b*(2*j+1) < M/8 := by
  let j := ⌈5*M/r⌉₊
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have low : 5*M ≤ j*(r:ℝ) := (div_le_iff₀ hr').mp (Nat.le_ceil _)
  have high : ((j:ℝ)-1)*r ≤ 5*M := (le_div_iff₀ hr').mp (by
    have := Nat.ceil_lt_add_one (show 0 ≤ 5*M/r by positivity); dsimp only [j]; linarith)
  have pos : 0 < j := Nat.one_le_ceil_iff.mpr (by positivity)
  have one : (1:ℝ) ≤ j := by exact_mod_cast pos
  have sm := mul_le_mul_of_nonneg_right slots (sub_nonneg.mpr one)
  change 2*M < ((r*j:ℕ):ℝ)/2 ∧ b*(2*(j:ℝ)+1) < M/8
  push_cast; constructor <;> nlinarith

/-- Simultaneous fixed-order dyadic specialization. The sole density input
is `2Y/#targets ≤ c log(2Y)`. For Common take `e=2M`, `a=M/8`,
`j=ceil(5M/r)`. The conclusion supplies the `eraseCost` of `weak_catalogue`
for any rational threshold no smaller than `L⁻ᵇ` (monotonicity). -/
theorem eventually_dyad_cost (r j t : ℕ) {b a e c : ℝ} (hc : 0 ≤ c)
    (order : e < (r*j : ℕ)/2) (width : b*(2*j+1) < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Y U H : ℕ, 1 < Y → 2*j ≤ Y → U ≤ Y^t → (Y : ℝ) ≤ L^e →
      (2*Y : ℝ)/H ≤ c*log (2*Y : ℝ) →
      momentBudget r ⌊sqrt L⌋₊ j Y U (2*Y) (1/(H : ℝ)) ≤
        L^(-b)*((⌊L^a⌋₊+1 : ℕ) * (L^(-b))^(2*j)) := by
  let T : ℝ := (1+t*(2*j-1) : ℕ)
  let J : ℝ := 2*(j:ℝ)^(2*j*r)
  have erase := eventually_erase (C := J+c*log 2*T) (D := c*e*T) j width
  filter_upwards [erase,eventually_diagonal order,eventually_gt_atTop (0:ℝ)] with L he hd hL
  intro Y U H hY hj hU hYe density
  have dy := dyad_budget (Q := range H) (k := ⌊sqrt L⌋₊) (r := r) hY hj hU (by simpa using density)
  simp only [card_range] at dy
  apply dy.trans; apply le_trans _ he
  have upper : log (2*Y : ℝ) ≤ log 2 + e*log L := by
    rw [log_mul (by norm_num) (by positivity)]
    exact add_le_add_right ((log_le_log (by positivity) hYe).trans_eq (log_rpow hL e)) _
  have diag : J * Y / (⌊sqrt L⌋₊ : ℝ)^(r*j) ≤ J := by
    rw [mul_div_assoc]; exact mul_le_of_le_one_right (by dsimp [J]; positivity) (hd Y hYe)
  have off := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left upper hc) (show 0 ≤ T by dsimp [T]; positivity)
  change J * Y / (⌊sqrt L⌋₊ : ℝ)^(r*j) + c*log (2*Y:ℝ)*T ≤ _
  linarith only [diag,off]

end
end Erdos970.Research.Packet126
