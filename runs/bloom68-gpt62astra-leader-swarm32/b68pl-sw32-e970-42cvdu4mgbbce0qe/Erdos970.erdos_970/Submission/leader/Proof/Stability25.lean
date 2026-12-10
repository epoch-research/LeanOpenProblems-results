import Submission.Proof.Disc25

/-! Stability of the true-price Buchstab observation recurrence. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Contract1 Disc25 Real Finset
open scoped BigOperators
namespace Stability25

/-- `w j = V_j/r`; `l j` is the true log-dilation at step `j`. -/
structure Prices (δ:ℝ) where
  w : ℕ → ℝ
  m : ℕ → ℝ
  l : ℕ → ℝ
  wpos : ∀ j, 0 < w j
  wsmall : w 0 ≤ 1/4
  mpos : ∀ j, 0 ≤ m j
  meshsize : ∀ j, m j ≤ δ
  mesh : ∀ j, w (j+1) = w j*(1-m j)
  perturb : ∀ j, |l j*w j-1| ≤ δ
  toll : ∃ K ≥ (0:ℝ), ∀ j, |l j*w j-1| ≤ K*w j

private lemma Prices.anti {δ:ℝ} (P:Prices δ) : Antitone P.w := by
  apply antitone_nat_of_succ_le;intro j;rw [P.mesh]
  nlinarith [mul_nonneg (P.wpos j).le (P.mpos j)]

/-- The model profiles need just their one-step integral secants and an
exponentially decaying local Lipschitz constant. -/
structure Profiles where
  lo : ℝ → ℝ
  hi : ℝ → ℝ
  secant : ∀ {u x:ℝ}, 2 ≤ x → x ≤ u →
    (u-x)*hi (u-1) ≤ u*lo u - x*lo x ∧
    u*hi u-x*hi x ≤ (u-x)*lo (u-1)
  shift : ∃ D ≥ (0:ℝ), ∀ {u v:ℝ}, 2 ≤ u → |v-(u-1)| ≤ 1/4 →
    |lo v - lo (u-1)| ≤ D*exp (-(2*u))*|v-(u-1)| ∧
    |hi v - hi (u-1)| ≤ D*exp (-(2*u))*|v-(u-1)|

/-- Counts are divided by actual row length `exp t`. No choice of the phase
of a child row is required beyond an exact decrement identity. -/
structure Observation (α : Type*) {δ:ℝ} (P:Prices δ) where
  val : ℕ → ℝ → α → ℝ
  child : ℕ → ℝ → α → α
  step : ∀ j t a, val (j+1) t a = val j t a - P.m j * val j (t-P.l j) (child j t a)

def defect {α:Type*} {δ:ℝ} (P:Prices δ) (F:Profiles) (S:Observation α P)
    (j:ℕ) (t:ℝ) (a:α) : ℝ :=
  max (t^2*(P.w j * F.lo (t*P.w j) - S.val j t a))
      (t^2*(S.val j t a - P.w j * F.hi (t*P.w j)))

/-- The constants arising at the fixed-wheel first mesh point and at
subcritical child rows are independent of the recursion depth. -/
structure Endpoints {α:Type*} {δ:ℝ} (P:Prices δ) (F:Profiles) (S:Observation α P) : Prop where
  wheel : ∃ A ≥ (0:ℝ), ∀ t ≥ (1:ℝ), ∀ a, 2 ≤ t*P.w 0 → defect P F S 0 t a ≤ A*rate (t*P.w 0)
  short : ∃ B ≥ (0:ℝ), ∀ j t, 1 ≤ t → ∀ a, t*P.w j < 2 → defect P F S j t a ≤ B

private lemma TrueTransfer {w m t l K:ℝ} {lo hi : ℝ→ℝ} {obs afterV child : ℝ}
    (ht:0<t) (ht':0<t-l) (hw:0<w) (hm:0 ≤ m)
    (hF:(t*w-(t*w*(1-m)))*hi (t*w-1) ≤ t*w*lo (t*w)-(t*w*(1-m))*lo (t*w*(1-m)) ∧
      t*w*hi (t*w)-(t*w*(1-m))*hi (t*w*(1-m)) ≤ (t*w-(t*w*(1-m)))*lo (t*w-1))
    (hD: |lo ((t-l)*w) - lo (t*w-1)| ≤ K*exp (-(2*(t*w)))*w ∧
         |hi ((t-l)*w) - hi (t*w-1)| ≤ K*exp (-(2*(t*w)))*w)
    (hS:afterV=obs-m*child) :
    max (t^2*(w*(1-m)*lo (t*w*(1-m))-afterV)) (t^2*(afterV-w*(1-m)*hi (t*w*(1-m)))) ≤ max (t^2*(w*lo (t*w) - obs)) (t^2*(obs-w*hi (t*w))) +
        m*((t*w)/((t-l)*w))^2 *
          max ((t-l)^2*(w*lo ((t-l)*w)-child)) ((t-l)^2*(child-w*hi ((t-l)*w))) +
        K*(m*(t*w)^2*exp (-(2*(t*w)))) := by
  let u := t*w
  let v := (t-l)*w
  let z := u*(1-m)
  let e := K*exp (-(2*u))*w
  let obsdef := max (t^2*(w*lo u-obs)) (t^2*(obs-w*hi u))
  let subdef := max ((t-l)^2*(w*lo v-child)) ((t-l)^2*(child-w*hi v))
  have h1 : t^2*(w*lo u - obs) ≤ obsdef := le_max_left ..
  have h2 : t^2*(obs - w*hi u) ≤ obsdef := le_max_right ..
  have hl : (t-l)^2*(w*lo v-child) ≤ subdef := le_max_left ..
  have hh : (t-l)^2*(child-w*hi v) ≤ subdef := le_max_right ..
  have hscale : (u/v)^2 * (t-l)^2 = t^2 := by dsimp [u,v];field_simp
  have hcl : m*t^2*(w*lo v-child) ≤ m*(u/v)^2*subdef := by
    have h := mul_le_mul_of_nonneg_left hl (by positivity:0 ≤ m*(u/v)^2)
    calc _ = m*(u/v)^2 * ((t-l)^2*(w*lo v-child)) := by rw [←hscale]; ring
         _ ≤ _ := h
  have hch : m*t^2*(child-w*hi v) ≤ m*(u/v)^2*subdef := by
    have h := mul_le_mul_of_nonneg_left hh (by positivity:0 ≤ m*(u/v)^2)
    calc _ = m*(u/v)^2 * ((t-l)^2*(child-w*hi v)) := by rw [←hscale]; ring
         _ ≤ _ := h
  change (u-z)*hi (u-1) ≤ u*lo u-z*lo z ∧ u*hi u-z*hi z ≤ (u-z)*lo (u-1) at hF
  have hF1 := mul_le_mul_of_nonneg_left hF.1 ht.le
  have hF2 := mul_le_mul_of_nonneg_left hF.2 ht.le
  have hD1 : lo (u-1) - lo v ≤ e := by dsimp [u,v,e];linarith only [(abs_le.mp hD.1).1]
  have hD2 : hi v - hi (u-1) ≤ e := (abs_le.mp hD.2).2
  have hE1 := mul_le_mul_of_nonneg_left hD1 (by positivity:0 ≤ m*t^2*w)
  have hE2 := mul_le_mul_of_nonneg_left hD2 (by positivity:0 ≤ m*t^2*w)
  change max (t^2*(w*(1-m)*lo z-afterV)) (t^2*(afterV-w*(1-m)*hi z)) ≤ obsdef + m*(u/v)^2*subdef + K*(m*u^2*exp (-(2*u)))
  rw [hS]
  -- Only expand occurrences in the linear coefficients, not the profile arguments.
  let L := lo u
  let L' := lo z
  let E := exp (-(2*u))
  let H := hi u
  let H' := hi z
  let l₀ := lo (u-1)
  let h₀ := hi (u-1)
  let l₁ := lo v
  let h₁ := hi v
  change t*((u-z)*h₀) ≤ t*(u*L - z*L') at hF1
  change t*(u*H-z*H') ≤ t*((u-z)*l₀) at hF2
  change max (t^2*(w*(1-m)*L'-(obs-m*child))) (t^2*((obs-m*child)-w*(1-m)*H')) ≤ obsdef + m*(u/v)^2*subdef + K*(m*u^2*E)
  change t^2*(w*L-obs) ≤ obsdef at h1
  change t^2*(obs-w*H) ≤ obsdef at h2
  change m*t^2*(w*l₁-child) ≤ m*(u/v)^2*subdef at hcl
  change m*t^2*(child-w*h₁) ≤ m*(u/v)^2*subdef at hch
  change m*t^2*w*(h₁ - h₀) ≤ m*t^2*w*(K*E*w) at hE2
  change m*t^2*w*(l₀ - l₁) ≤ m*t^2*w*(K*E*w) at hE1
  dsimp only [z,u] at hF1 hF2 hcl hch ⊢
  exact max_le (by linarith only [hF1,hE2,hch,h1]) (by linarith only [hF2,hE1,hcl,h2])

private lemma defect_step {α:Type*} {δ:ℝ} (P:Prices δ) (F:Profiles) (S:Observation α P)
    (hδ:δ<1/4) : ∃ K ≥ (0:ℝ), ∀ j t a, 1 ≤ t → 2 ≤ t*P.w (j+1) →
     defect P F S (j+1) t a ≤ defect P F S j t a +
       P.m j * ((t*P.w j)/((t-P.l j)*P.w j))^2 *
         defect P F S j (t-P.l j) (S.child j t a) +
       K*(P.m j*(t*P.w j)^2*exp (-(2*(t*P.w j)))) := by
  obtain ⟨K,hK,hK'⟩ := P.toll
  obtain ⟨D,hD,hD'⟩ := F.shift
  refine ⟨D*K,mul_nonneg hD hK,?_⟩
  intro j t a ht hx
  have hm := P.mpos j
  have hw := P.wpos j
  have hle : t*P.w (j+1) ≤ t*P.w j := mul_le_mul_of_nonneg_left (P.anti (by omega)) (by linarith)
  have hu := hx.trans hle
  let u := t*P.w j
  let v := (t-P.l j)*P.w j
  have hdist : |v-(u-1)| = |P.l j*P.w j-1| := by dsimp [u,v];rw [show (t-P.l j)*P.w j-(t*P.w j-1)=-(P.l j*P.w j-1) by ring,abs_neg]
  have hdp : |v-(u-1)| ≤ δ := hdist ▸ P.perturb j
  have hdK : |v-(u-1)| ≤ K*P.w j := hdist ▸ hK' j
  have hprof := hD' hu (hdp.trans hδ.le)
  have hh : u*(1-P.m j) = t*P.w (j+1) := by dsimp [u];rw [P.mesh];ring
  have hf := F.secant hx hle
  rw [←hh] at hf
  have ht' : 0<t-P.l j := by
    have hv' := (abs_le.mp hdp).1
    have h : 0<v := by dsimp [u] at *; linarith
    exact pos_of_mul_pos_left h hw.le
  have hup := mul_le_mul_of_nonneg_left hdK (show 0 ≤ D*exp (-(2*u)) by positivity)
  have hL : |F.lo v-F.lo (u-1)| ≤ D*K*exp (-(2*u))*P.w j := by linarith only [hprof.1,hup]
  have hH : |F.hi v-F.hi (u-1)| ≤ D*K*exp (-(2*u))*P.w j := by linarith only [hprof.2,hup]
  have h := TrueTransfer (t:=t) (w:=P.w j) (m:=P.m j) (l:=P.l j) (lo:=F.lo) (hi:=F.hi)
    (by linarith) ht' hw hm hf ⟨hL,hH⟩ (S.step j t a)
  unfold defect;rw [←hh,P.mesh]; exact h

/-- Sharp comparison of actual-price observations with the two sieve profiles.
The normalized error is `O(rate(s)/t²)` uniformly over all rows where `s≥2`.
The constant does not depend on the number of steps, row length or phase. -/
theorem stable {α:Type*} : ∃ δ > (0:ℝ), δ < 1/4 ∧ ∀ (P:Prices δ) (F:Profiles)
    (S:Observation α P), Endpoints P F S → ∃ C > (0:ℝ), ∀ n t a,
    1 ≤ t → 2 ≤ t*P.w n → defect P F S n t a ≤ C*rate (t*P.w n) := by
  obtain ⟨δ,c,hδ,hδ',hc,hc',hcontract⟩ := strict_mesh
  refine ⟨δ,hδ,hδ',?_⟩
  intro P F S hbase
  obtain ⟨A,hA,hA'⟩ := hbase.wheel
  obtain ⟨B,hB,hB'⟩ := hbase.short
  obtain ⟨K,hK,hK'⟩ := defect_step P F S hδ'
  let C := (A+B*(4*exp 7)+K+1)/(1-c)
  have hC : 0<C := by dsimp [C];apply div_pos (by positivity) (by linarith)
  have hbal : A+B*(4*exp 7)+K+C*c ≤ C := by
    have : C*(1-c)=A+B*(4*exp 7)+K+1 := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨C,hC,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t a ht hn
    let u j := t*P.w j
    let v j := (t-P.l j)*P.w j
    let d j := defect P F S j t a
    let q j := charge (P.m j) (u j) (v j)
    let b j := if v j < 2 then P.m j*(u j/v j)^2 else 0
    let f j := P.m j*(u j)^2*exp (-(2*u j))
    have ht0 : 0 < t := by linarith
    have hu (j) (hj:j ≤ n) : 2 ≤ u j := hn.trans (mul_le_mul_of_nonneg_left (P.anti hj) ht0.le)
    have hM (j) (_:j<n) : u (j+1) = u j*(1-P.m j) := by dsimp [u]; rw [P.mesh]; ring
    have hv (j) (_:j<n) : |v j-(u j-1)| ≤ δ := by
      dsimp [v,u];rw [show (t-P.l j)*P.w j-(t*P.w j-1) = -(P.l j*P.w j-1) by ring,abs_neg];exact P.perturb j
    have hloc (j) (hj:j<n) : d (j+1) - d j ≤ C*q j+B*b j+K*f j := by
      have hstep := hK' j t a ht (hu _ (by omega))
      have hmj := P.mpos j
      have hvj := (abs_le.mp (hv j hj)).1
      have hchildt : 1 ≤ t-P.l j := by
        by_contra! h
        have h' := mul_lt_mul_of_pos_right h (P.wpos j)
        have hw := (P.anti (Nat.zero_le j)).trans P.wsmall
        have h2 := hu j hj.le
        change -(δ) ≤ (t-P.l j)*P.w j-(u j-1) at hvj
        linarith
      let child := defect P F S j (t-P.l j) (S.child j t a)
      have hstep' : d (j+1) ≤ d j + P.m j*(u j/v j)^2*child + K*f j := hstep
      have hnn : 0 ≤ P.m j*(u j/v j)^2 := by positivity
      by_cases hv2 : 2 ≤ v j
      · have hb0 : b j = 0 := if_neg (not_lt.mpr hv2)
        have hq : q j = P.m j*(u j/v j)^2*rate (v j) := if_pos hv2
        rw [hb0,hq]
        have ch : child ≤ C*rate (v j) := ih j hj (t-P.l j) _ hchildt hv2
        linarith only [hstep', mul_le_mul_of_nonneg_left ch hnn]
      · have hb : b j = P.m j*(u j/v j)^2 := if_pos (lt_of_not_ge hv2)
        have hq : q j = 0 := if_neg hv2
        have ch : child ≤ B := hB' j _ hchildt _ (lt_of_not_ge hv2)
        rw [hb,hq]
        linarith only [hstep',mul_le_mul_of_nonneg_left ch hnn]
    have htot : d n - d 0 ≤ C*(∑j ∈ range n,q j) + B*(∑j ∈ range n,b j)+K*(∑j ∈ range n,f j) := by
      rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_range_sub d]
      exact sum_le_sum fun j hj=>hloc j (mem_range.mp hj)
    have hq : ∑j ∈ range n,q j ≤ c*rate (u n) := hcontract u P.m v n (fun j hj=>hu _ hj.le)
      (fun j _=>⟨P.mpos _,P.meshsize _⟩) hM hv
    have hf : ∑j ∈ range n,f j ≤ rate (u n) := forcing n hu (fun j _=>P.mpos _) hM
    have hb : ∑j ∈ range n,b j ≤ (4*exp 7)*rate (u n) := boundary n hu (fun j _=>P.mpos _) hM
      (fun j hj=>(hv j hj).trans hδ'.le)
    have h0' := hA' t ht a (hu 0 (Nat.zero_le _))
    have hrate : rate (u 0) ≤ rate (u n) := by
      unfold rate; apply exp_le_exp.mpr
      apply neg_le_neg;apply max_le_max_left;dsimp [u]
      exact sub_le_sub_right (mul_le_mul_of_nonneg_left (P.anti (Nat.zero_le _)) ht0.le) _
    have hbase' : d 0 ≤ A*rate (u n) := h0'.trans (mul_le_mul_of_nonneg_left hrate hA)
    have hrpos : 0 ≤ rate (u n) := (exp_pos _).le
    change d n ≤ C*rate (u n)
    linarith only [htot,hbase',mul_le_mul_of_nonneg_left hq hC.le,mul_le_mul_of_nonneg_left hf hK,
      mul_le_mul_of_nonneg_left hb hB,mul_le_mul_of_nonneg_right hbal hrpos]

#print axioms stable
end Stability25
