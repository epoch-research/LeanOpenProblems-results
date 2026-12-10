import Submission.ChartFinal28
import Submission.ChartMissing25
import Submission.Latin23
import Submission.PartialLatin15

/-! # Characteristic rigidity of nearly optimal quotient graphs

The finite linearity/diagram counting yields a chart. Complete each chart
row and column as a permutation. Integer budgets for the chart transfer to
the Latin near-power estimate. Tuning real tolerances and allowing an
arbitrary sufficiently large graph order gives the order restriction.
-/
namespace Erdos713.ChartStability
open Filter

-- The field-order calculation after the approximate group argument. The
-- first inequality is from many separate involutions, the second from packing.
private theorem ratio_of_group {q d z h : ℝ} (hd : 0 < d) (hz : 0 < z)
    (hu : 0 ≤ h) (hh : h ≤ 1/4) (hqD : q ≤ d) (hDq : d ≤ (1+h)*q)
    (lower : (1-h)*d ≤ z) (upper : (1-2*h)*z ≤ d) :
    |q/z - 1| ≤ 4*h := by
  apply abs_le.mpr
  constructor
  · have lhs : (1-4*h)*(1+h) ≤ (1-2*h) := by nlinarith [sq_nonneg h]
    have H : (1-4*h)*(1+h)*z ≤ (1+h)*q :=
      (mul_le_mul_of_nonneg_right lhs hz.le).trans (upper.trans hDq)
    have HH : (1-4*h)*z ≤ q := by
      exact (le_of_mul_le_mul_left (a := 1+h) (by nlinarith [H]) (by linarith))
    linarith [(le_div_iff₀ hz).mpr HH]
  · have lhs : 1 ≤ (1+4*h)*(1-h) := by nlinarith [mul_nonneg hu (show 0 ≤ 1-4*h by linarith)]
    have H := (mul_le_mul_of_nonneg_right lhs hd.le).trans
      (show (1+4*h)*(1-h)*d ≤ (1+4*h)*z by
        nlinarith only [mul_le_mul_of_nonneg_left lower (show 0 ≤ 1+4*h by linarith)])
    have HH : q ≤ (1+4*h)*z := hqD.trans (by simpa only [one_mul] using H)
    linarith [(div_le_iff₀ hz).mpr HH]

/-- An intercalate-rich chart of order `d`, with `√n ≤ d ≤ (1+η)√n`,
and an almost-group deduction at fixed constant `K`, implies rigidity of
`√n`. The tuning `t≈γd` is only used here and no threshold depends on `n`. -/
theorem near_power_of_latin {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∃ N0 : ℕ, ∀ n ≥ N0, ∀ (d s : ℕ),
      Real.sqrt n ≤ (d:ℝ) → (d:ℝ) ≤ (1+η)*Real.sqrt n →
      s ≤ d^3 → (1-η)*(d:ℝ)^3 ≤ (s:ℝ) →
      (∀ t : ℕ, 0 < t → K*(d^3-s) ≤ t^3 → 100*t < d →
        ∃ k : ℕ, d ≤ 2^k + t ∧ (d-2*t)*2^k ≤ d^2) →
      ∃ k : ℕ, |Real.sqrt n/(2:ℝ)^k - 1| ≤ ε := by
  let g : ℝ := min (ε/10) (1/200)
  have hg : 0 < g := lt_min (by linarith) (by norm_num)
  have hge : 4*g ≤ ε := by dsimp [g]; linarith [min_le_left (ε/10) (1/200:ℝ)]
  have hg2 : g ≤ 1/200 := min_le_right _ _
  let η : ℝ := min g (g^3 / (8*((K:ℝ)+1)))
  have hηg : η ≤ g := min_le_left _ _
  have hη : 0 < η := lt_min hg (by positivity)
  have hc : η * (8*((K:ℝ)+1)) ≤ g^3 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right g _)
  refine ⟨η,hη,by linarith,⌈(2/g)^2⌉₊,?_⟩
  intro n hn d s hdlo hdhi hs hsize group
  have hroot : 2/g ≤ Real.sqrt n := (Real.le_sqrt (by positivity) (by positivity)).mpr
    ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have hd2 : 2 ≤ g*(d:ℝ) := by
    have := (div_le_iff₀ hg).mp (hroot.trans hdlo); linarith
  have hd : 0 < (d:ℝ) := by nlinarith
  let t := ⌊g*(d:ℝ)⌋₊
  have ht_le : (t:ℝ) ≤ g*d := Nat.floor_le (by positivity)
  have ht_lo : g*d / 2 ≤ (t:ℝ) := by
    have := Nat.lt_floor_add_one (g*(d:ℝ)); dsimp [t]; linarith
  have hr : 100*t < d := by
    have := mul_le_mul_of_nonneg_right hg2 hd.le
    exact_mod_cast (show (100:ℝ)*(t:ℝ) < (d:ℝ) by linarith)
  have hl : K*(d^3-s) ≤ t^3 := by
    have H₀ : (d:ℝ)^3 - s ≤ η*d^3 := by linarith
    have H₁ : (K:ℝ)*η ≤ g^3/8 := by nlinarith
    have H₂ := mul_le_mul_of_nonneg_right H₁ (show 0 ≤ (d:ℝ)^3 by positivity)
    have H₃ := mul_le_mul_of_nonneg_left H₀ (show 0 ≤ (K:ℝ) by positivity)
    have H₄ := pow_le_pow_left₀ (by positivity) ht_lo 3
    rw [← Nat.cast_le (α := ℝ)]; push_cast [Nat.cast_sub hs]
    nlinarith only [H₂,H₃,H₄]
  have htpos : (0:ℝ) < t := by linarith only [ht_lo,hd2]
  obtain ⟨k,hlo,hhi⟩ := group t (by exact_mod_cast htpos) hl hr
  refine ⟨k,(ratio_of_group hd (pow_pos (by norm_num) k)
    hg.le (by linarith) hdlo ?_ ?_ ?_).trans hge⟩
  · exact hdhi.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · have h : (d:ℝ) ≤ (2:ℝ)^k+t := by exact_mod_cast hlo
    linarith
  · have h' : (d:ℝ)^2 ≥ ((d:ℝ)-2*t)*(2:ℝ)^k := by
      have hdt : 2*t ≤ d := by omega
      have h₀ : ((d-2*t:ℕ):ℝ) * (2:ℝ)^k ≤ (d:ℝ)^2 := by exact_mod_cast hhi
      simpa only [Nat.cast_sub hdt,Nat.cast_mul,Nat.cast_ofNat] using h₀
    have hl' : (1-2*g)*d*(2:ℝ)^k ≤ (d:ℝ)^2 :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h'
    exact (le_of_mul_le_mul_right (a := (d:ℝ)) (by nlinarith only [hl']) hd)

/-- A small relative error in a degree estimate remains small after taking
a fixed tensor power. -/
private theorem add_pow_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (a : ℕ) :
    (1+u)^a ≤ 1+((2:ℝ)^a-1)*u := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    rw [pow_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+u by linarith)
    have ht := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := a)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr ht) (mul_nonneg h0 (sub_nonneg.mpr h1))]

/-- Turn an almost-optimal count of quadrangles into a near-optimal count
of intercalates in one chart. All error quantities in this statement
are *absolute*, not log-density losses. -/
private theorem deficit_from_quads {n q d m r C s : ℝ}
    (hq : 0 < q) (hq2 : q^2=n) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hscale : 1 ≤ r*q) (hdlo : q ≤ d) (hdhi : d ≤ (1+2*r)*q)
    (hmiss : m ≤ 6*r*n^2) (hC : 0 ≤ C)
    (budget : n^4 ≤ C*(m*n^2+n^3*d) + n*d^3*s) :
    (1 - (8*C+126)*r)*d^3 ≤ s := by
  have hn : 0 < n := hq2 ▸ by positivity
  have hd : 0 < d := hq.trans_le hdlo
  have qle : q ≤ r*n := by
    rw [← hq2]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hq.le]
  have dt : d ≤ 2*r*n := by
    have := mul_le_mul_of_nonneg_right hr' hq.le; nlinarith only [this,hdhi,qle]
  have M : m*n^2 + n^3*d ≤ 8*r*n^4 := by
    have h₁ := mul_le_mul_of_nonneg_right hmiss (sq_nonneg n)
    have h₂ := mul_le_mul_of_nonneg_left dt (show 0 ≤ n^3 by positivity)
    nlinarith only [h₁,h₂]
  have p6 : (1+2*r)^6 ≤ 1+126*r := by
    have := add_pow_le (by positivity) hr' 6; norm_num at this ⊢; linarith
  have d6 : d^6 ≤ (1+126*r)*n^3 := by
    calc d^6 ≤ ((1+2*r)*q)^6 := pow_le_pow_left₀ hd.le hdhi _
      _ = (1+2*r)^6*n^3 := by rw [mul_pow,← hq2]; ring
      _ ≤ _ := by gcongr
  have q6 : n^3 ≤ d^6 := by
    rw [← hq2]; convert_to q^6 ≤ _; · ring
    exact pow_le_pow_left₀ hq.le hdlo _
  have rpos : 0 ≤ (8*C+126)*r := by positivity
  -- replace just the excess degree factor using q^6 ≤ d^6
  have pp : (1-(8*C+126)*r)*d^6 ≤ (1-8*C*r)*n^3 := by
    nlinarith only [d6, mul_le_mul_of_nonneg_left q6 rpos]
  have zz : n*d^3*((1-(8*C+126)*r)*d^3) ≤ n*d^3*s := by
    nlinarith only [budget,mul_le_mul_of_nonneg_left M hC,mul_le_mul_of_nonneg_left pp hn.le]
  exact le_of_mul_le_mul_left zz (by positivity)

/-- The basic degree-square budget for missing joins. Here `m` may include
*all* diagonal pairs as missing. This is why the innocuous `n·E` appears.
Use only the lower extremal coefficient and the stated maximum degree. -/
theorem miss_le_of_CS {n q E m r : ℝ} (hq : 0 < q) (hq2 : q^2=n) (hr : 0 ≤ r)
    (hr' : r ≤ 1) (hscale : 1 ≤ r*q) (hE : (1-r)*n*q ≤ E)
    (hE' : E ≤ 2*n*q) (missCS : m*n + E^2 ≤ n^3 + E*n) :
    m ≤ 6*r*n^2 := by
  have hn : 0 < n := hq2 ▸ by positivity
  have qle : q ≤ r*n := by
    nlinarith only [mul_le_mul_of_nonneg_right hscale hq.le,
      congrArg (fun z : ℝ ↦ r*z) hq2]
  have ee : ((1-r)*n*q)^2 ≤ E^2 := by
    apply pow_le_pow_left₀ _ hE
    exact mul_nonneg (mul_nonneg (by linarith) hn.le) hq.le
  have hsq : ((1-r)*n*q)^2 = (1-r)^2*n^3 := by rw [← hq2]; ring
  rw [hsq] at ee
  apply le_of_mul_le_mul_right (a := n) _ hn
  nlinarith only [missCS, ee, mul_le_mul_of_nonneg_right hE' hn.le,
      mul_le_mul_of_nonneg_left qle (show 0 ≤ 2*n^2 by positivity),
      mul_nonneg (show 0 ≤ r^2 + 2*r by positivity) (show 0 ≤ n^3 by positivity)]

/-- Absolute-constant quadruple loss with an unscaled join-count input
implies the order conclusion uniformly. The choice of padded chart order
`d` is `⌈(1+δ)√n⌉`, so graph/chart lemmas need only an upper degree cap.
`group` is the finite deduction from the chart completion & Latin theorem. -/
theorem rigidity_of_budgets {ε : ℝ} (hε : 0 < ε) (C K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      let d := ⌈(1+δ)*Real.sqrt n⌉₊
      ∀ (m s : ℕ) (E : ℝ),
      (1-δ)*n*Real.sqrt n ≤ E → E ≤ n*(d:ℝ) →
      (m:ℝ)*n+E^2 ≤ (n:ℝ)^3+E*n →
      n^4 ≤ C*(m*n^2+n^3*d)+n*d^3*s → s ≤ d^3 →
      (∀ t : ℕ, 0 < t → K*(d^3-s) ≤ t^3 → 100*t < d →
        ∃ k : ℕ, d ≤ 2^k + t ∧ (d-2*t)*2^k ≤ d^2) →
      ∃ k : ℕ, |Real.sqrt n/(2:ℝ)^k - 1| ≤ ε := by
  obtain ⟨η,hη,hη1,n₁,H⟩ := near_power_of_latin hε K
  let δ : ℝ := η/(8*C+128)
  have hden : (0:ℝ) < 8*C+128 := by positivity
  have hδ : 0 < δ := div_pos hη hden
  have hδe : (8*(C:ℝ)+128)*δ = η := by dsimp [δ]; field_simp
  have hδsmall : 2*δ ≤ η := by nlinarith only [hδe,hδ, mul_nonneg (show 0 ≤ (C:ℝ) by positivity) hδ.le]
  refine ⟨δ,hδ,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop n₁, eventually_ge_atTop (⌈(1/δ)^2⌉₊:ℕ)] with n hn₁ hn₂
  let q := Real.sqrt (n:ℝ)
  let d := ⌈(1+δ)*q⌉₊
  have hqsq : q^2 = n := Real.sq_sqrt (by positivity)
  have hr : 1/δ ≤ q := (Real.le_sqrt (by positivity) (by positivity)).mpr
    ((Nat.le_ceil _).trans (by exact_mod_cast hn₂))
  have hq : 0 < q := (one_div_pos.mpr hδ).trans_le hr
  have hw : 1 ≤ δ*q := by nlinarith only [(div_le_iff₀ hδ).mp hr]
  have hdl : q ≤ (d:ℝ) := (show q ≤ (1+δ)*q by nlinarith [mul_nonneg hδ.le hq.le]).trans (Nat.le_ceil _)
  have hdh : (d:ℝ) ≤ (1+2*δ)*q := by
    have ht : (d:ℝ) < (1+δ)*q+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [ht,hw]
  have hdE : (d:ℝ) ≤ 2*q := by
    nlinarith only [hdh,mul_le_mul_of_nonneg_right (hδsmall.trans hη1) hq.le]
  change ∀ (m s : ℕ) (E : ℝ), (1-δ)*(n:ℝ)*q ≤ E → E ≤ n*(d:ℝ) →
    (m:ℝ)*n+E^2 ≤ (n:ℝ)^3+E*n →
    n^4 ≤ C*(m*n^2+n^3*d)+n*d^3*s → s ≤ d^3 → _
  intro m s E hE hE' CS quad hs group
  have eh : E ≤ 2*n*q := hE'.trans (by nlinarith only [mul_le_mul_of_nonneg_left hdE (n.cast_nonneg (α := ℝ))])
  have mhi := miss_le_of_CS hq hqsq hδ.le (by linarith) hw hE eh CS
  have st := deficit_from_quads (C := (C:ℝ)) (s := (s:ℝ)) hq hqsq hδ.le (hδsmall.trans hη1) hw hdl hdh mhi
    (by exact_mod_cast Nat.zero_le C) (by exact_mod_cast quad)
  apply H n hn₁ d s hdl
    (hdh.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)) hs _ group
  exact (mul_le_mul_of_nonneg_right (show 1-η ≤ 1-(8*(C:ℝ)+126)*δ by nlinarith)
      (show 0 ≤ (d:ℝ)^3 by positivity)).trans st
end Erdos713.ChartStability

open Filter Finset Function
open scoped Classical

namespace Erdos713.ChartStability

noncomputable abbrev num {X : Type*} (p : X → Prop) := Nat.card {x : X // p x}
noncomputable abbrev badPairs {V : Type*} (G : SimpleGraph V) :=
  num fun p : V × V ↦ ¬Chart28.HasJoin G p.1 p.2
noncomputable abbrev intercalates {X : Type*} (E : X → X → X → Prop) :=
  num fun u : X × X × X ↦ Chart28.Success E u.1 u.2.1 u.2.2

/-- Direct conversion (including definitional equality of record counts)
between the chart-module and Latin-completion APIs. -/
def ofLatin {X : Type*} (E : X → X → X → Prop) (h : Chart28.PartialLatin E) :
    PartialLatin.Chart X X X :=
  ⟨E,fun {_ _ _ _} ↦ h.1 _ _ _ _,fun {_ _ _ _} ↦ h.2.1 _ _ _ _,fun {_ _ _ _} ↦ h.2.2 _ _ _ _⟩

/-- Final Latin ingredient, exact natural error counts in input/output. -/
def PermRigidity (K : ℕ) : Prop := ∀ d t : ℕ, ∀ R C : Fin d → Equiv.Perm (Fin d),
    let S := PartialLatin.faults (fun u : Fin d × Fin d ↦ R u.1 u.2) (fun u ↦ C u.2 u.1)
    let F := PartialLatin.faults
      (fun u : Fin d × Fin d × Fin d ↦ (((R u.1)⁻¹ * R u.2.1)^2) u.2.2) (fun u ↦ u.2.2)
    0 < t → K*(F+d*S) ≤ t^3 → 100*t < d → ∃ k : ℕ, d ≤ 2^k + t ∧ (d-2*t)*2^k ≤ d^2

theorem sandwich_of_chart (K : ℕ) (pwr : PermRigidity K) (d : ℕ)
    (E : Fin d → Fin d → Fin d → Prop) (part : Chart28.PartialLatin E) :
    intercalates E ≤ d^3 ∧ ∀ t, 0 < t → (2*K)*(d^3-intercalates E) ≤ t^3 →
       100*t < d → ∃ k : ℕ, d ≤ 2^k+t ∧ (d-2*t)*2^k ≤ d^2 := by
  obtain ⟨R,C,_,_,h₂,h₃⟩ := PartialLatin.complete_with_budget (ofLatin E part)
  change _ * Nat.card (Fin d) + intercalates E ≤ (Nat.card (Fin d))^3 at h₂
  change _ + intercalates E ≤ (Nat.card (Fin d))^3 at h₃
  rw [Nat.card_fin] at h₂ h₃
  refine ⟨by omega,?_⟩
  intro t hpos ht ht'
  apply pwr d t R C hpos _ ht'
  apply le_trans _ ht
  rw [mul_assoc, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm d]
  omega

/-- An absolute-constant chart calculation. `d` need not be the exact
maximum degree and may pad all three pencils. -/
def QuadBudget : Prop := ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
    0 < n → 0 < d → (∀ x, G.degree x ≤ d) → Chart28.BaseLinear G → Chart28.AvoidNF G →
    ∃ E : Fin d → Fin d → Fin d → Prop, Chart28.PartialLatin E ∧
      n^4 ≤ n*d^3*intercalates E + 6*badPairs G*n^2 + 4*n^2*d^3 + 6*badPairs G*d^4 + 63*n^3*d

/-- Degree-square / missing pairs counting for base-linear graphs. -/
def MissingBudget : Prop := ∀ n (G : SimpleGraph (Fin n)), Chart28.BaseLinear G →
    (badPairs G:ℝ)*n + (2*(G.edgeFinset.card:ℝ))^2 ≤ (n:ℝ)^3 + (2*(G.edgeFinset.card:ℝ))*n

private theorem quad_coarse {s m n d : ℕ} (d2 : d^2 ≤ 9*n)
    (hc : n^4 ≤ n*d^3*s+6*m*n^2+4*n^2*d^3+6*m*d^4+63*n^3*d) :
    n^4 ≤ 500*(m*n^2+n^3*d)+n*d^3*s := by
  have hx := Nat.mul_le_mul_left (4*n^2*d) d2
  have hy := Nat.mul_le_mul_left (6*m) (pow_le_pow_left' d2 2)
  nlinarith only [hx,hy,hc,Nat.zero_le (m*n^2),Nat.zero_le (n^3*d)]

theorem graph_rigidity (missing : MissingBudget) (quad : QuadBudget) (K : ℕ) (pwr : PermRigidity K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ᶠ N : ℕ in atTop, ∀ Q : SimpleGraph (Fin N),
      (Chart28.BaseLinear Q ∧ Chart28.AvoidNF Q) → (1-e)*N*Real.sqrt N ≤ 2*(Q.edgeFinset.card:ℝ) →
      (∀ v, (Q.degree v:ℝ) ≤ (1+e)*Real.sqrt N) →
      ∃ k : ℕ, |Real.sqrt N/(2:ℝ)^k - 1| ≤ ε := by
  obtain ⟨δ,hδ,hδ1,hB⟩ := rigidity_of_budgets hε 500 (2*K)
  let e : ℝ := min δ (1/100)
  have he : 0 < e := lt_min hδ (by norm_num)
  have hed : e ≤ δ := min_le_left _ _
  refine ⟨e,he,min_le_right _ _,?_⟩
  filter_upwards [hB,eventually_ge_atTop 1] with n hn h1
  intro Q hQ hE hD
  let q := Real.sqrt (n:ℝ)
  let d := ⌈(1+δ)*q⌉₊
  have hq1 : 1 ≤ q := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using (show 1 ≤ (n:ℝ) by exact_mod_cast h1))
  have hqr : q^2=n := Real.sq_sqrt (by positivity)
  have hd : q ≤ (d:ℝ) := (show q ≤ (1+δ)*q by nlinarith [mul_nonneg hδ.le (show 0 ≤ q by linarith)]) |>.trans (Nat.le_ceil _)
  have hd3 : (d:ℝ) ≤ 3*q := by
    have h : (d:ℝ) < (1+δ)*q+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [h,hq1,mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ q by linarith)]
  have hd2 : d^2 ≤ 9*n := by
    have hd2' := pow_le_pow_left₀ (Nat.cast_nonneg d) hd3 2
    exact_mod_cast (show (d:ℝ)^2 ≤ 9*n by nlinarith only [hd2',hqr])
  have cap (v) : Q.degree v ≤ d := by
    exact_mod_cast (hD v).trans (le_trans (mul_le_mul_of_nonneg_right (show 1+e ≤ 1+δ by linarith)
      (Real.sqrt_nonneg (n:ℝ))) (Nat.le_ceil ((1+δ)*q)))
  have dpos : 0 < d := by exact_mod_cast (show (0:ℝ)<d by linarith)
  obtain ⟨L,hpart,hL⟩ := quad n d Q h1 dpos cap hQ.1 hQ.2
  obtain ⟨S_le,group⟩ := sandwich_of_chart K pwr d L hpart
  apply hn (badPairs Q) (intercalates L) (2*Q.edgeFinset.card)
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)) (Real.sqrt_nonneg _)).trans hE
  · have degsum : (∑ v : Fin n, Q.degree v) ≤ n*d := by
      simpa using (Finset.sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ ↦ cap x))
    rw [Q.sum_degrees_eq_twice_card_edges] at degsum
    exact_mod_cast degsum
  · exact missing n Q hQ.1
  · exact quad_coarse hd2 hL
  · exact S_le
  · exact group

end Erdos713.ChartStability

namespace Erdos713.ChartStability

private theorem faults_eq_cnt {A B : Type*} [Fintype A] (f g : A → B) :
    PartialLatin.faults f g = Latin.cnt (fun a ↦ f a ≠ g a) := by
  classical
  simp only [PartialLatin.faults, Nat.card_eq_fintype_card, Fintype.card_subtype, Latin.cnt]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

variable {X : Type*} [Fintype X]

private theorem colErr_eq_faults (R C : X → Equiv.Perm X) :
    Latin.colErr R C = PartialLatin.faults (fun u : X × X ↦ R u.1 u.2) (fun u ↦ C u.2 u.1) := by
  rw [← Latin.row_col, PartialLatin.faults_prod]
  simp only [Latin.rowErr, faults_eq_cnt]

private theorem interTotal_eq_faults (R : X → Equiv.Perm X) :
    Latin.interTotal R = PartialLatin.faults
      (fun u : X × X × X ↦ (((R u.1)⁻¹ * R u.2.1) ^ 2) u.2.2) (fun u ↦ u.2.2) := by
  simp_rw [PartialLatin.faults_prod]
  simp only [Latin.interTotal, Latin.inter_eq_square, Latin.hd, Equiv.Perm.one_apply, faults_eq_cnt]

private theorem permRigidity20 : PermRigidity 20 := by
  simp only [PermRigidity, ← interTotal_eq_faults, ← colErr_eq_faults]
  intro d t R C ht herr hsmall
  simpa only [Fintype.card_fin] using Latin.order_near_pow_of_inter R C ht
    (by simpa only [Fintype.card_fin] using hsmall)
    (by simpa only [Fintype.card_fin] using herr)
/-- The finite chart extraction on `Fin n` gives the exact quadruple budget. -/
theorem quadBudget : QuadBudget := by
  intro n d G hn hd hΔ hlin hnf
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using
    Chart28.exists_intercalating_chart G hlin hnf hd hΔ

private theorem missingBudget : MissingBudget := by
  intro n G hG
  exact_mod_cast Chart28.missing_budget_fin G hG

/-- A nearly extremal ordinary graph with at most one common neighbor for
any two distinct vertices, omitting the non-Fano incidence subgraph, is
close in square-root order to a power of two. -/
theorem macro_stability (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/100 ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ Q : SimpleGraph (Fin N),
      (Chart28.BaseLinear Q ∧ Chart28.AvoidNF Q) → (1-e)*N*Real.sqrt N ≤ 2*(Q.edgeFinset.card:ℝ) →
      (∀ v, (Q.degree v:ℝ) ≤ (1+e)*Real.sqrt N) →
      ∃ k : ℕ, |Real.sqrt N/(2:ℝ)^k - 1| ≤ ε :=
  graph_rigidity missingBudget quadBudget 20 permRigidity20 ε hε

end Erdos713.ChartStability
