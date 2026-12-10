import Mathlib

/-! # Nonparallel asymptotic drifts in a stationary lattice patch of pair-linear rows
A pair of marked lattice positions determines the hot crossing of their respective
rows at most once. For each suspected crossing we expose `t` forward sites on
both rows. If the two row drifts are parallel, they almost lie in a narrow common
strip on that scale. The first forward site fixes the first row, thus also its
dominant axis and slope, so only a short interval of second transverse integer
coordinates remains. No assumption that the rows are straight is made. -/
namespace Erdos101.Drift7
open Finset Filter
open scoped BigOperators Topology Classical ENNReal
abbrev Pt := ℤ × ℤ
abbrev Vec := ℝ × ℝ

def orient {F : Type*} (swap : Bool) (p : F × F) := if swap then p.swap else p

lemma orient_injective {F : Type*} (s : Bool) : Function.Injective (@orient F s) := by
  cases s <;> simp [orient, Function.Injective]

lemma orient_mem {U : Finset ℤ} {p : Pt} (s : Bool) (hp : p ∈ U ×ˢ U) :
    orient s p ∈ U ×ˢ U := by
  cases s <;> simpa [orient, and_comm] using hp

/-- Round the chart height down. Values within an integer tolerance have only
`2*b+1` possibilities, even at the ends of the closed interval. -/
lemma floor_band {p : ℝ} {q : ℤ} {b : ℕ} (h : |(q : ℝ) - p| ≤ b) :
    q - ⌊p⌋ ∈ Icc (-(b : ℤ)) (b : ℤ) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have h₃ : (q : ℝ) - b ≤ p := by linarith
  have h₄ : p ≤ (q : ℝ) + b := by linarith
  have h₅ := Int.floor_mono h₃
  have h₆ := Int.floor_mono h₄
  rw [Int.floor_sub_natCast,Int.floor_intCast] at h₅
  rw [Int.floor_add_natCast,Int.floor_intCast] at h₆
  simp only [mem_Icc]; omega

@[simp] lemma int_card (n : ℕ) : (Icc (-(n : ℤ)) (n : ℤ)).card = 2*n+1 := by
  rw [Int.card_Icc]; omega

/-- Finite two-forward-row encoding. `i,j` are actual row IDs, not just drift
labels. In particular, different rows with the same slope are allowed. `base x`
chooses the support line (or indeed ANY height predictor) from the first forward
site alone, possibly swapping coordinates as a function of that site. -/
theorem charge {I J : Type*} (i : Pt → I) (j : Pt → J) (S : Finset Pt) (t b : ℕ)
    (U : Finset ℤ) (A B : Pt → ℕ → Pt) (axis : Pt → Bool) (base : Pt → ℤ → ℝ)
    (pair : Set.InjOn (fun e => (i e,j e)) S)
    (arow : ∀ e ∈ S, ∀ k < t, i (A e k) = i e) (brow : ∀ e ∈ S, ∀ k < t, j (B e k) = j e)
    (ainj : ∀ e ∈ S, Set.InjOn (A e) (range t)) (binj : ∀ e ∈ S, Set.InjOn (B e) (range t))
    (abnd : ∀ e ∈ S, ∀ k < t, A e k ∈ U ×ˢ U) (bbnd : ∀ e ∈ S, ∀ k < t, B e k ∈ U ×ˢ U)
    (tube : ∀ e ∈ S, ∀ k < t, ∀ l < t, let x := A e k; let y := orient (axis x) (B e l);
      |(y.2 : ℝ) - base x y.1| ≤ b) :
    S.card * t * t ≤ U.card ^ 3 * (2*b+1) := by
  classical
  let D := (S ×ˢ range t) ×ˢ range t
  let T := ((U ×ˢ U) ×ˢ U) ×ˢ Icc (-(b : ℤ)) (b : ℤ)
  let enc : (Pt × ℕ) × ℕ → (Pt × ℤ) × ℤ := fun ⟨⟨e,k⟩,l⟩ =>
    let x := A e k; let y := orient (axis x) (B e l)
    ((x,y.1),y.2 - ⌊base x y.1⌋)
  have h : D.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn enc
    · rintro ⟨⟨e,k⟩,l⟩ h
      obtain ⟨⟨he,hk⟩,hl⟩ : (e ∈ S ∧ k < t) ∧ l < t := by simpa [D] using h
      have hy := orient_mem (axis (A e k)) (bbnd e he l hl)
      have hf := floor_band (tube e he k hk l hl)
      exact mem_product.mpr ⟨mem_product.mpr ⟨abnd e he k hk,(mem_product.mp hy).1⟩, hf⟩
    · rintro ⟨⟨e,k⟩,l⟩ h ⟨⟨f,m⟩,n⟩ h' heq
      obtain ⟨⟨he,hk⟩,hl⟩ : (e ∈ S ∧ k < t) ∧ l < t := by simpa [D] using h
      obtain ⟨⟨hf,hm⟩,hn⟩ : (f ∈ S ∧ m < t) ∧ n < t := by simpa [D] using h'
      change (((_,_): Pt × ℤ), (_:ℤ)) = ((_,_),_) at heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨hx,h₁⟩,h₂⟩ := heq
      rw [hx] at h₁ h₂; rw [h₁] at h₂
      have hy : B e l = B f n := orient_injective (axis (A f m)) (Prod.ext h₁ (sub_left_inj.mp h₂))
      have hef := pair he hf <| Prod.ext ((arow e he k hk).symm.trans ((congrArg i hx).trans (arow f hf m hm)))
        ((brow e he l hl).symm.trans ((congrArg j hy).trans (brow f hf n hn)))
      subst f
      have hk' := ainj e he (mem_range.mpr hk) (mem_range.mpr hm) hx
      have hl' := binj e he (mem_range.mpr hl) (mem_range.mpr hn) hy
      cases hk'; cases hl'; rfl
  simpa only [D, T, card_product, card_range, int_card, pow_succ, pow_zero, one_mul, mul_assoc] using h

/-- Choose the dominant longitudinal axis of a vector. -/
noncomputable def dom (v : Vec) : Bool := decide (|v.1| < |v.2|)
noncomputable def slope (v : Vec) : ℝ := (orient (dom v) v).2 / (orient (dom v) v).1

def Parallel (v w : Vec) : Prop := v.1 * w.2 = v.2 * w.1

lemma graph_axes {v w : Vec} (hv : v ≠ (0,0)) (h : Parallel v w) :
    |slope v| ≤ 1 ∧ (orient (dom v) v).2 = slope v * (orient (dom v) v).1 ∧
      (orient (dom v) w).2 = slope v * (orient (dom v) w).1 := by
  let a := orient (dom v) v; let c := orient (dom v) w
  have hd : |a.2| ≤ |a.1| := by
    by_cases p : |v.1| < |v.2|
    · simpa [a,orient,dom,p] using p.le
    · simpa [a,orient,dom,p] using not_lt.mp p
  have ha : a ≠ (0,0) := by
    intro hu
    apply hv
    apply orient_injective (dom v)
    calc
      _ = (0,0) := hu
      _ = _ := by cases dom v <;> rfl
  have h₁ : a.1 ≠ 0 := by
    intro z; apply ha; apply Prod.ext z
    simpa [z] using hd
  have h₂ : a.1 * c.2 = a.2 * c.1 := by
    cases hr : dom v
    · simpa [a,c,orient,hr,Parallel] using h
    · simpa [a,c,orient,hr,Parallel] using h.symm
  change |a.2 / a.1| ≤ 1 ∧ a.2 = (a.2/a.1)*a.1 ∧ c.2 = (a.2/a.1)*c.1
  refine ⟨abs_div a.2 a.1 ▸ (div_le_one (abs_pos.mpr h₁)).mpr hd,
    (div_mul_cancel₀ a.2 h₁).symm, ?_⟩
  field_simp
  linarith

def Close (p q : Pt) (v : Vec) (k : ℕ) (b : ℝ) : Prop :=
    |(q.1:ℝ) - p.1 - k*v.1| ≤ b ∧ |(q.2:ℝ) - p.2 - k*v.2| ≤ b

lemma close_orient {p q : Pt} {v : Vec} {k : ℕ} {b : ℝ} (hc : Close p q v k b) (s : Bool) :
    Close (orient s p) (orient s q) (orient s v) k b := by
  cases s
  · exact hc
  · exact ⟨hc.2,hc.1⟩

lemma line_error {p q : Pt} {v : Vec} {k : ℕ} {b s : ℝ} (hs : |s| ≤ 1) (_hb : 0 ≤ b)
    (h : v.2 = s*v.1) (hc : Close p q v k b) :
    |((q.2 : ℝ)-p.2) - s*((q.1:ℝ)-p.1)| ≤ 2*b := by
  have hm := mul_le_mul hs hc.1 (abs_nonneg _) zero_le_one
  calc
    _ = |((q.2:ℝ)-p.2-k*v.2) - s*((q.1:ℝ)-p.1-k*v.1)| := by rw [h]; ring_nf
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; linarith only [hm,hc.2]

noncomputable def coordBox (r : ℕ) := Icc (-(r:ℤ)) (r:ℤ)
@[simp] lemma card_coordBox (r : ℕ) : (coordBox r).card = 2*r+1 := int_card r

noncomputable def box (r : ℕ) := coordBox r ×ˢ coordBox r
@[simp] lemma card_box (r : ℕ) : (box r).card = (2*r+1)^2 := by simp [box,pow_two]

lemma close_coord_bound {e q : ℤ} {v : ℝ} {K t r k : ℕ} (hr : r ≤ t) (hk : k < t)
    (he : e ∈ coordBox t) (hv : |v| ≤ K) (hc : |(q:ℝ)-e-k*v| ≤ r) :
    q ∈ coordBox ((K+2)*t) := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp he
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv; obtain ⟨c₁,c₂⟩ := abs_le.mp hc
  have h₃ : -(t:ℝ) ≤ e := by exact_mod_cast h₁
  have h₄ : (e:ℝ) ≤ t := by exact_mod_cast h₂
  have ht : (k:ℝ) ≤ t := by exact_mod_cast hk.le
  have hr' : (r:ℝ) ≤ t := by exact_mod_cast hr
  have hm := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) K)
  have up := mul_le_mul_of_nonneg_left v₂ (Nat.cast_nonneg (α := ℝ) k)
  have dn := mul_le_mul_of_nonneg_left v₁ (Nat.cast_nonneg (α := ℝ) k)
  apply mem_Icc.mpr
  constructor
  · exact_mod_cast (show -((K+2:ℝ)*t) ≤ q by linarith)
  · exact_mod_cast (show (q:ℝ) ≤ (K+2:ℝ)*t by linarith)

/-- Local chart of actual marked crossings, with two distinguished successor
relations. Drifts `v,w` are unary marks, shared by a row's successor sites. -/
structure Web (I J : Type*) where
  hot : Set Pt
  i : Pt → I
  j : Pt → J
  pair : Set.InjOn (fun z => (i z,j z)) hot
  A : Pt → ℕ → Pt
  B : Pt → ℕ → Pt
  arow : ∀ z ∈ hot, ∀ k, i (A z k) = i z
  brow : ∀ z ∈ hot, ∀ k, j (B z k) = j z
  ainj : ∀ z ∈ hot, Function.Injective (A z)
  binj : ∀ z ∈ hot, Function.Injective (B z)
  v : I → Vec
  w : J → Vec

variable {I J : Type*} (W : Web I J)

def Capped (K : ℕ) (v : Vec) := |v.1| ≤ K ∧ |v.2| ≤ K

def Web.Para (e : Pt) : Prop := e ∈ W.hot ∧ W.v (W.i e) ≠ (0,0) ∧ Parallel (W.v (W.i e)) (W.w (W.j e))

def Web.Test (K t r : ℕ) (e : Pt) : Prop := W.Para e ∧
  Capped K (W.v (W.i e)) ∧ Capped K (W.w (W.j e)) ∧
    ∀ k < t, Close e (W.A e k) (W.v (W.i e)) k r ∧ Close e (W.B e k) (W.w (W.j e)) k r

/-- Deterministic f151 counting inequality. `t` is both the side scale and
the number of distinct exposed sites per ray. `r` is allowed absolute deviation
from the linear drift for those steps. -/
theorem finite_count (K t r : ℕ) (hr : r ≤ t) (S : Finset Pt) (hs : S ⊆ box t)
    (pass : ∀ z ∈ S, W.Test K t r z) :
    S.card * t * t ≤ (2*((K+2)*t)+1)^3 * (8*r+1) := by
  classical
  let U := coordBox ((K+2)*t)
  let ax (x : Pt) := dom (W.v (W.i x))
  let base (x : Pt) (u : ℤ) : ℝ := ((orient (ax x) x).2 : ℝ) +
    slope (W.v (W.i x)) * ((u:ℝ) - (orient (ax x) x).1)
  have h₀ : (S : Set Pt) ⊆ W.hot := fun z hz => (pass z hz).1.1
  have bnd {z q : Pt} {v : Vec} {k : ℕ} (hz : z ∈ S) (hk : k < t)
      (hcap : Capped K v) (hc : Close z q v k r) : q ∈ U ×ˢ U :=
    mem_product.mpr ⟨close_coord_bound hr hk (mem_product.mp (hs hz)).1 hcap.1 hc.1,
                    close_coord_bound hr hk (mem_product.mp (hs hz)).2 hcap.2 hc.2⟩
  have ht : ∀ e ∈ S, ∀ k < t, ∀ l < t, let x := W.A e k; let y := orient (ax x) (W.B e l);
      |(y.2:ℝ) - base x y.1| ≤ (4*r:ℕ) := by
    intro e he k hk l hl
    let z := orient (ax e) e
    let x := orient (ax e) (W.A e k)
    let y := orient (ax e) (W.B e l)
    let s := slope (W.v (W.i e))
    obtain ⟨⟨hH,hv,hp⟩,_,_,hm⟩ := pass e he
    obtain ⟨h₁,h₂,h₃⟩ := graph_axes hv hp
    have hx : |((x.2:ℝ)-z.2)-s*((x.1:ℝ)-z.1)| ≤ 2*r :=
      line_error h₁ (Nat.cast_nonneg _) h₂ (close_orient (hm k hk).1 _)
    have hy : |((y.2:ℝ)-z.2)-s*((y.1:ℝ)-z.1)| ≤ 2*r :=
      line_error h₁ (Nat.cast_nonneg _) h₃ (close_orient (hm l hl).2 _)
    have aid := W.arow e hH k
    dsimp only [base,ax]; rw [aid]
    change |(y.2:ℝ) - ((x.2:ℝ) + s*((y.1:ℝ)-x.1))| ≤ (4*r:ℕ)
    push_cast
    calc
      _ = |(((y.2:ℝ)-z.2)-s*((y.1:ℝ)-z.1)) - (((x.2:ℝ)-z.2)-s*((x.1:ℝ)-z.1))| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith
  have h := charge W.i W.j S t (4*r) U W.A W.B ax base (W.pair.mono h₀)
    (fun e he k _ => W.arow e (h₀ he) k) (fun e he k _ => W.brow e (h₀ he) k)
    (fun e he => (W.ainj e (h₀ he)).injOn) (fun e he => (W.binj e (h₀ he)).injOn)
    (fun e he k hk => bnd he hk (pass e he).2.1 ((pass e he).2.2.2 k hk).1)
    (fun e he k hk => bnd he hk (pass e he).2.2.1 ((pass e he).2.2.2 k hk).2) ht
  simpa only [U,card_coordBox,show 2*(4*r)=8*r by ring] using h

def factor (K : ℕ) : ℕ := 9*(2*(K+2)+1)^3

/-- Uniform fractional estimate at scale `d*r`, `d≥1`, with width budget `r≥1`. -/
theorem fraction (K d r : ℕ) (hd : 0 < d) (hr : 0 < r) (S : Finset Pt)
    (hs : S ⊆ box (d*r)) (pass : ∀ z ∈ S, W.Test K (d*r) r z) :
    S.card*d ≤ factor K * (box (d*r)).card := by
  let t := d*r
  have ht : 0 < t := Nat.mul_pos hd hr
  have hb : 2*((K+2)*t)+1 ≤ (2*(K+2)+1)*t := by nlinarith
  have h : S.card*t*t ≤ (2*((K+2)*t)+1)^3*(8*r+1) := finite_count W K t r (by dsimp [t]; nlinarith) S hs pass
  have hc : S.card * d ≤ factor K * t^2 := by
    apply Nat.le_of_mul_le_mul_right (c := t*t) _ (Nat.mul_pos ht ht)
    calc
      _ = (S.card*t*t)*d := by ring
      _ ≤ (((2*(K+2)+1)*t)^3*(9*r))*d := Nat.mul_le_mul_right d (h.trans (Nat.mul_le_mul (Nat.pow_le_pow_left hb _) (by omega)))
      _ = (factor K * t^2)*(t*t) := by unfold factor t; ring
  apply hc.trans (Nat.mul_le_mul_left _ ?_)
  rw [card_box]; exact Nat.pow_le_pow_left (by omega : t ≤ 2*(d*r)+1) _

/-- Birkhoff velocities in the forward direction; only sublinear deviation from
the velocity ray is required. -/
def HasDrift (p : Pt) (a : ℕ → Pt) (v : Vec) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, Close p (a k) v k (ε*k)

lemma hasDrift_of_tendsto {p : Pt} {a : ℕ → Pt} {v : Vec}
    (h₁ : Tendsto (fun k : ℕ => (((a k).1:ℝ)-p.1)/k) atTop (𝓝 v.1))
    (h₂ : Tendsto (fun k : ℕ => (((a k).2:ℝ)-p.2)/k) atTop (𝓝 v.2)) :
    HasDrift p a v := by
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h₁) ε hε, (Metric.tendsto_nhds.mp h₂) ε hε,
    eventually_ge_atTop 1] with k h₁ h₂ hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have aux {x y : ℝ} (h : dist (x/k) y < ε) : |x - k*y| ≤ ε*k := by
    rw [Real.dist_eq, div_sub' hk'.ne', abs_div, abs_of_pos hk'] at h
    exact ((div_lt_iff₀ hk').mp h).le
  exact ⟨aux h₁, aux h₂⟩

lemma drift_test {p : Pt} {a : ℕ → Pt} {v : Vec} (h : HasDrift p a v) (d : ℕ) (hd : 0 < d) :
    ∀ᶠ r : ℕ in atTop, ∀ k < d*r, Close p (a k) v k r := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h (1/d) (by positivity))
  have small (k : ℕ) : ∀ᶠ r : ℕ in atTop, Close p (a k) v k r := by
    obtain ⟨M,hM⟩ := exists_nat_ge (max |((a k).1:ℝ)-p.1-k*v.1| |((a k).2:ℝ)-p.2-k*v.2|)
    filter_upwards [eventually_ge_atTop M] with r hr
    exact ⟨(le_max_left ..).trans (hM.trans (by exact_mod_cast hr)),
           (le_max_right ..).trans (hM.trans (by exact_mod_cast hr))⟩
  filter_upwards [(eventually_all_finset (range K)).2 (fun k _ => small k)] with r hr k hk
  by_cases hlt : k < K
  · exact hr _ (mem_range.mpr hlt)
  · have hcap : (1/(d:ℝ))*k ≤ r := by
      have hk' : (k:ℝ) ≤ d*r := by exact_mod_cast hk.le
      field_simp; linarith
    exact ⟨(hK k (by omega)).1.trans hcap, (hK k (by omega)).2.trans hcap⟩

open MeasureTheory

/-- Mean occupancy from the first-moment count. No ergodicity, independence,
spatial pointwise theorem, or uniform control of row drift deviations assumed. -/
lemma incidence_mean {Ω L : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Finset L) (G : L → Set Ω) (hm : ∀ z ∈ S, MeasurableSet (G z))
    (p c : ℝ) (hp : ∀ z ∈ S, μ.real (G z) = p)
    (hbound : ∀ ω, (S.filter (fun z => ω ∈ G z)).card ≤ c) :
    (S.card:ℝ)*p ≤ c := by
  classical
  have hi z (hz : z ∈ S) : Integrable ((G z).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hm z hz)
  calc
    _ = ∑ z ∈ S, μ.real (G z) := by rw [sum_congr rfl hp]; simp
    _ = ∫ ω, ∑ z ∈ S, (G z).indicator (1 : Ω → ℝ) ω ∂μ := by
      rw [integral_finsetSum S hi]; exact sum_congr rfl fun z hz => (integral_indicator_one (hm z hz)).symm
    _ ≤ ∫ _, c ∂μ := by
      apply integral_mono_of_nonneg _ (integrable_const _) _
      · exact Eventually.of_forall fun ω => sum_nonneg fun z _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · apply Eventually.of_forall
        intro ω; simpa only [Set.indicator_apply, Pi.one_apply, sum_boole] using hbound ω
    _ = c := by simp

/-- Taking limits of events known only eventually at a typical root. The `s`
need not be measurable. -/
lemma prob_le_of_eventually {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Set Ω) (A : ℕ → Set Ω) (B : ℝ≥0∞)
    (event : ∀ᵐ ω ∂μ, ω ∈ s → ∀ᶠ n in atTop, ω ∈ A n)
    (bound : ∀ n > 0, μ (A n) ≤ B) : μ s ≤ B := by
  let X (N : ℕ) : Set Ω := ⋂ n ≥ N, A n
  have hm : Monotone X := fun a b hab ω hω => by
    simp only [X,Set.mem_iInter] at hω ⊢
    exact fun n hn => hω n (hab.trans hn)
  have hsub : s ≤ᵐ[μ] ⋃ N, X N := by
    filter_upwards [event] with ω hω hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hω hs)
    exact Set.mem_iUnion.mpr ⟨N,by simpa only [X,Set.mem_iInter] using hN⟩
  refine (measure_mono_ae hsub).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop hm) ?_)
  intro N
  apply le_trans (measure_mono (show X N ⊆ A (N+1) by
    simpa only [X] using (Set.iInter_subset_of_subset (N+1) (Set.iInter_subset_of_subset (by omega : N+1 ≥ N) Set.Subset.rfl))))
  exact bound _ (by omega)

/-- Two asymptotic row drifts at a typical occupied rank site cannot be parallel.
Stationarity is needed ONLY for the one-site probabilities of explicit finite
`Test`s. Birkhoff along the two successor maps supplies the two `HasDrift`s.
In the intended application every row has a nonzero forward drift since at
least one rank coordinate is monotone with every step of size at least one.
No independence of row drifts and no choice of ergodic component needed. -/
theorem no_parallel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (web : Ω → Web I J)
    (hm : ∀ K t r z, MeasurableSet {ω | (web ω).Test K t r z})
    (sta : ∀ K t r z, μ {ω | (web ω).Test K t r z} = μ {ω | (web ω).Test K t r (0,0)})
    (hdft : ∀ᵐ ω ∂μ, let W := web ω; let p : Pt := (0,0); W.Para p →
      HasDrift p (W.A p) (W.v (W.i p)) ∧ HasDrift p (W.B p) (W.w (W.j p))) :
    μ {ω | (web ω).Para (0,0)} = 0 := by
  classical
  let p : Pt := (0,0)
  let E (K : ℕ) := {ω | let W := web ω; W.Para p ∧ Capped K (W.v (W.i p)) ∧ Capped K (W.w (W.j p))}
  have main (K d : ℕ) (hd : 0 < d) : μ.real (E K) ≤ factor K / (d:ℝ) := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    let G (r : ℕ) (z : Pt) := {ω | (web ω).Test K (d*r) r z}
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (prob_le_of_eventually μ (E K) (fun r => G r p) _ ?_ ?_)
    · filter_upwards [hdft] with ω hω hE
      obtain ⟨hP,hv,hw⟩ := hE
      obtain ⟨ha,hb⟩ := hω hP
      filter_upwards [drift_test ha d hd,drift_test hb d hd] with r ha hb
      exact ⟨hP,hv,hw,fun k hk => ⟨ha k hk,hb k hk⟩⟩
    · intro r hr
      let S := box (d*r)
      have hs : 0 < S.card := by simp [S]
      have h := incidence_mean μ S (G r) (fun z _ => hm _ _ _ _) (μ.real (G r p))
        ((S.card:ℝ)*(factor K/(d:ℝ))) (fun z _ => congrArg ENNReal.toReal (sta _ _ _ z)) ?_
      · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ (G r p)) (by positivity)).2
          ((le_of_mul_le_mul_left h (by exact_mod_cast hs : (0:ℝ) < S.card)))
      · intro ω
        let T := S.filter (fun z => ω ∈ G r z)
        have hc := fraction (web ω) K d r hd hr T (filter_subset ..) (fun z h => (mem_filter.mp h).2)
        change (T.card:ℝ) ≤ _
        rw [← mul_div_assoc, le_div_iff₀ hd',mul_comm (S.card:ℝ)]; exact_mod_cast hc
  have hK (K : ℕ) : μ (E K) = 0 := by
    by_contra h
    have hpos : 0 < μ.real (E K) := ENNReal.toReal_pos h (measure_ne_top μ (E K))
    obtain ⟨d,hd⟩ := exists_nat_gt ((factor K:ℝ) / μ.real (E K))
    have hd' : (0:ℝ) < d := lt_of_le_of_lt (by positivity : 0 ≤ (factor K:ℝ)/μ.real (E K)) hd
    have m := (le_div_iff₀ hd').mp (main K d (Nat.cast_pos.mp hd'))
    linarith only [(div_lt_iff₀ hpos).mp hd,m]
  apply measure_mono_null _ (measure_iUnion_null hK)
  intro ω hp
  let v := (web ω).v ((web ω).i p); let w := (web ω).w ((web ω).j p)
  obtain ⟨K,hK⟩ := exists_nat_ge (max (max |v.1| |v.2|) (max |w.1| |w.2|))
  exact Set.mem_iUnion.mpr ⟨K, hp, ⟨le_trans (le_max_left ..) ((le_max_left ..).trans hK),
    le_trans (le_max_right ..) ((le_max_left ..).trans hK)⟩,
    le_trans (le_max_left ..) ((le_max_right ..).trans hK),le_trans (le_max_right ..) ((le_max_right ..).trans hK)⟩

end Erdos101.Drift7

#print axioms Erdos101.Drift7.no_parallel
#print axioms Erdos101.Drift7.finite_count
