import Submission.Retained21

/-! From one binary kept-root mask on the original lattice and finite-slot
Palm systems, obtain the two quantitative disk/catalog tail bounds on the
same sample. No reanchoring equivariance of a chosen enumeration is needed. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange MeasureTheory
open scoped Classical ENNReal Topology
noncomputable section

abbrev Rank := ℤ × ℤ

def lattice (z : Rank) : ℂ := ⟨z.1,z.2⟩

def tile (m : ℕ) : Finset Rank := (Finset.Icc (-(m:ℤ)-1) (m:ℤ)) ×ˢ (Finset.Icc (-(m:ℤ)-1) (m:ℤ))

lemma lattice_mem_tile {m : ℕ} {z : Rank} (h : ‖lattice z‖ ≤ m) : z ∈ tile m := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm (lattice z)).trans h)
  have h2 := abs_le.mp ((Complex.abs_im_le_norm (lattice z)).trans h)
  simp only [lattice] at h1 h2
  have a : -(m:ℤ) ≤ z.1 := by exact_mod_cast h1.1
  have b : z.1 ≤ (m:ℤ) := by exact_mod_cast h1.2
  have c : -(m:ℤ) ≤ z.2 := by exact_mod_cast h2.1
  have d : z.2 ≤ (m:ℤ) := by exact_mod_cast h2.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,b⟩,Finset.mem_Icc.mpr ⟨by omega,d⟩⟩

/-- Integer Palm clock evaluated by the original forward and backward shifts. -/
def iter {Ω : Type*} (T S : Ω → Ω) : ℤ → Ω → Ω
  | .ofNat n => T^[n]
  | .negSucc n => S^[n+1]

@[simp] lemma iter_nat {Ω : Type*} (T S : Ω → Ω) (n : ℕ) : iter T S n = T^[n] := rfl

@[simp] lemma iter_neg_nat {Ω : Type*} (T S : Ω → Ω) (n : ℕ) : iter T S (-(n:ℤ)) = S^[n] := by cases n <;> rfl

/-- Underlying measurable data at a single root. The name of a true row, and
its ambient field, are not coordinates of this structure. `keep` is the one
global root test remaining after Palm rate-pruning. -/
structure Probe (I Ω : Type*) [MeasurableSpace Ω] where
  keep : Set Ω
  keep_meas : MeasurableSet keep
  T : I → Ω → Ω
  S : I → Ω → Ω
  T_meas (i) : Measurable (T i)
  S_meas (i) : Measurable (S i)
  disp : I → ℤ → Ω → ℂ
  disp_meas (i t) : Measurable (disp i t)
  drift : I → Ω → ℂ
  drift_meas (i) : Measurable (drift i)
  rate : I → Ω → ℝ
  rate_meas (i) : Measurable (rate i)

namespace Probe
variable {I Ω : Type*} [MeasurableSpace Ω] (P : Probe I Ω)

def hit (i : I) (t : ℤ) (x : Ω) : Prop := iter (P.T i) (P.S i) t x ∈ P.keep

def bad (ε : ℝ) (N : ℕ) : Set Ω := RootTest P.keep P.hit P.disp (fun i x => P.drift i x / (P.rate i x:ℂ)) ε N

lemma hit_meas (i : I) (t : ℤ) : MeasurableSet {x | P.hit i t x} := by
  cases t with
  | ofNat n => exact ((P.T_meas i).iterate n) P.keep_meas
  | negSucc n => exact ((P.S_meas i).iterate (n+1)) P.keep_meas

lemma bad_meas [Countable I] (ε : ℝ) (N : ℕ) : MeasurableSet (P.bad ε N) :=
  measurable_rootTest _ _ _ _ ε N P.keep_meas P.hit_meas P.disp_meas
    (fun i => (P.drift_meas i).div (Complex.continuous_ofReal.measurable.comp (P.rate_meas i)))

def Approx (x : Ω) : Prop := x ∈ P.keep → ∀ i, 0 < P.rate i x ∧
  Sublinear (fun t => |(count {s | P.hit i s x} t:ℝ) - P.rate i x*t|) ∧
  Sublinear (fun t => ‖P.disp i t x-(t:ℂ)*P.drift i x‖)

/-- A.e. pointwise shrinking of the error sets only uses Birkhoff at the
root; no preassembled good spatial/leaf sample is invoked at this step. -/
lemma vanish [Finite I] {x : Ω} (h : P.Approx x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, x ∉ P.bad ε N := by
  by_cases hx : x ∈ P.keep
  · have hi (i : I) : ∀ᶠ N : ℕ in atTop, ∀ t : ℤ, P.hit i t x →
        ‖P.disp i t x-(count {s | P.hit i s x} t:ℂ)*(P.drift i x/(P.rate i x:ℂ))‖ ≤
          ε * max (N:ℝ) (|(count {s | P.hit i s x} t:ℝ)|/4) := by
      obtain ⟨hr,hc,hz⟩ := h hx i
      let H : Set ℤ := {s | P.hit i s x}
      have h0 : 0 ∈ H := hx
      obtain ⟨V⟩ := enum_of_positive hr h0 hc
      have hz' : Sublinear (fun t => ‖P.disp i t x - ((0:ℂ)+(t:ℂ)*P.drift i x)‖) := by simpa using hz
      have hc' := change_drift V hr hc (fun t => P.disp i t x) 0 (P.drift i x) hz'
      obtain ⟨B,hB⟩ := hc' (ε/8) (by positivity)
      filter_upwards [eventually_ge_atTop ⌈2*B/ε⌉₊] with N hN t ht
      have hn := (Nat.le_ceil (2*B/ε)).trans (Nat.cast_le.mpr hN)
      have hb := (div_le_iff₀ hε).mp hn
      obtain ⟨k,hk⟩ := V.range_eq.symm.subset (show t ∈ H from ht)
      subst t
      change ‖_-(count H _:ℂ)*_‖ ≤ ε * max (N:ℝ) (|(count H _:ℝ)|/4)
      rw [V.count_visit k]
      have h := hB k; simp only [zero_add] at h
      nlinarith only [h,hb,mul_le_mul_of_nonneg_left (le_max_left (N:ℝ) (|(k:ℝ)|/4)) hε.le,
        mul_le_mul_of_nonneg_left (le_max_right (N:ℝ) (|(k:ℝ)|/4)) hε.le]
    filter_upwards [Filter.eventually_all.mpr hi] with N hN hbad
    obtain ⟨_,i,t,ht,hh⟩ := hbad; exact hh.not_ge (hN i t ht)
  · exact Eventually.of_forall (fun _ hh => hx hh.1)

def load (ε : ℝ) (N : ℕ) (x : Ω) : ℝ := if x ∈ P.bad ε N then 1 else 0

lemma load_meas [Countable I] (ε : ℝ) (N : ℕ) : Measurable (P.load ε N) :=
  Measurable.ite (P.bad_meas ..) measurable_const measurable_const

lemma load_int {μ : Measure Ω} [IsFiniteMeasure μ] [Countable I] (ε : ℝ) (N : ℕ) :
    Integrable (P.load ε N) μ := by
  apply (integrable_const (1:ℝ)).mono' (P.load_meas ε N).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by simp [load]; split <;> simp)

lemma load_antitone {ε : ℝ} (hε : 0 ≤ ε) : Antitone (P.load ε) := by
  intro N n h x; unfold load; have H : P.bad ε n ⊆ P.bad ε N := rootTest_antitone _ _ _ _ hε h
  split_ifs with a b b <;> norm_num; exact b (H a)

lemma load_nonneg (ε : ℝ) (N : ℕ) : 0 ≤ P.load ε N := fun x => by simp [load]; split <;> simp

lemma load_mean [Finite I] {μ : Measure Ω} [IsFiniteMeasure μ] (h : ∀ᵐ x ∂μ, P.Approx x) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N => ∫ x, P.load ε N x ∂μ) atTop (𝓝 0) := by
  have H : Tendsto (fun N => ∫ x, P.load ε N x ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    · exact fun N => (P.load_meas ε N).aestronglyMeasurable
    · exact integrable_const 1
    · intro n; exact Eventually.of_forall (fun x => by simp [load]; split <;> simp)
    · filter_upwards [h] with x hx
      apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=0))
      filter_upwards [P.vanish hx hε] with n hn
      simp [load,hn]
  simpa using H

/-- With this convention no bad intensity is multiplied by the random number
of rows traversing a box. We only count occupied lattice sites. -/
def gridMean (shift : Rank → Ω → Ω) (f : Ω → ℝ) (n : ℕ) (x : Ω) :=
  (∑ z ∈ tile n, f (shift z x))/(4*((n:ℝ)+1)^2)

/-- The exact all-cutoff/all-radius output of the nonergodic maximal tails. -/
def Uniform (a : ℕ → ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℕ, a k r < δ

/-- All depths whose original clock lies in `[-r,r]` are counted by the
two one-sided Birkhoff sums (zero may safely be counted twice). -/
lemma count_box (T S : Ω → Ω) (U : Set Ω) (m : ℕ) (x : Ω) :
    ((box m).filter (fun t => iter T S t x ∈ U)).card ≤
    ((Finset.range (m+1)).filter (fun n => T^[n] x ∈ U)).card+
    ((Finset.range (m+1)).filter (fun n => S^[n] x ∈ U)).card := by
  let b := (Finset.range (m+1)).filter (fun n => T^[n] x ∈ U)
  let c := (Finset.range (m+1)).filter (fun n => S^[n] x ∈ U)
  have hs : (box m).filter (fun t => iter T S t x ∈ U) ⊆ b.image (fun n : ℕ => (n:ℤ)) ∪ c.image (fun n : ℕ => -(n:ℤ)) := by
    intro k hk; obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
    cases k with
    | ofNat n => change (n:ℤ) ≤ (m:ℤ) at hr; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk'⟩,rfl⟩)
    | negSucc n => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk'⟩,rfl⟩)
  exact (Finset.card_le_card hs).trans ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

lemma one_count {ε : ℝ} {V : Ω → Ω} {N m : ℕ} {x : Ω} {δ : ℝ}
    (h : birkhoffAverage ℝ V (P.load ε N) (m+1) x < δ) :
    (((Finset.range (m+1)).filter (fun n => V^[n] x ∈ P.bad ε N)).card:ℝ) < δ*((m:ℝ)+1) := by
  unfold birkhoffAverage birkhoffSum at h
  simp only [load,smul_eq_mul,Finset.sum_boole,Nat.cast_add,Nat.cast_one] at h
  rw [inv_mul_eq_div] at h
  exact (div_lt_iff₀ (by positivity)).mp h

lemma leaf_count {ε : ℝ} {i : I} {x : Ω}
    (hT : Uniform (fun k r => birkhoffAverage ℝ (P.T i) (P.load ε k) (r+1) x))
    (hS : Uniform (fun k r => birkhoffAverage ℝ (P.S i) (P.load ε k) (r+1) x)) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((box m).filter (fun t => iter (P.T i) (P.S i) t x ∈ P.bad ε N)).card:ℝ) ≤ δ*m := by
  intro δ hd; obtain ⟨K,hK⟩ := hT (δ/4) (by positivity); obtain ⟨J,hJ⟩ := hS (δ/4) (by positivity)
  refine ⟨max K J,?_⟩; filter_upwards [eventually_ge_atTop 1] with m hm
  have h1 := P.one_count (hK _ (le_max_left K J) m); have h2 := P.one_count (hJ _ (le_max_right K J) m)
  have h3 := Nat.cast_le (α:=ℝ).mpr (count_box (P.T i) (P.S i) (P.bad ε (max K J)) m x)
  push_cast at h3
  nlinarith only [h1,h2,h3,mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ m by exact_mod_cast hm) hd.le]

lemma grid_count {ε : ℝ} {shift : Rank → Ω → Ω} {x : Ω}
    (h : Uniform (fun k r => gridMean shift (P.load ε k) r x)) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
      (((tile m).filter (fun z => shift z x ∈ P.bad ε N)).card:ℝ) ≤ δ*m^2 := by
  intro δ hd; obtain ⟨N,hN⟩ := h (δ/16) (by positivity)
  refine ⟨N,?_⟩; filter_upwards [eventually_ge_atTop 1] with m hm
  have H := hN N le_rfl m; simp only [gridMean,load,Finset.sum_boole] at H
  have h1 := (div_lt_iff₀ (by positivity)).mp H
  have h2 : ((m:ℝ)+1)^2 ≤ (2*(m:ℝ))^2 := sq_le_sq' (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by linarith [show (1:ℝ) ≤ m by exact_mod_cast hm])
  nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hd.le]

/-- For a SINGLE stationary sample the actions on the spatial root and Palm
roots describe a genuine ordinal chart. `world` is identified at every event
with the shift by the true lattice position. Labels and events vary by sample;
no measurability of such a dependent family is required. -/
structure Realizes {L E : Type*} {W : Web L E} {K : Set E} (D : W.Keep K)
    (shift : Rank → Ω → Ω) (x : Ω) where
  site : E → Rank
  injective : Function.Injective site
  pos (e) : W.pos e = lattice (site e)
  slot : E → I → L
  labels (e l) : l ∈ W.rows e ↔ ∃ i, slot e i = l
  keep (e) : e ∈ K ↔ shift (site e) x ∈ P.keep
  walk (e i t) : shift (site (W.clock (slot e i) e t)) x = iter (P.T i) (P.S i) t (shift (site e) x)
  disp (e i t) : P.disp i t (shift (site e) x) = W.pos (W.clock (slot e i) e t)-W.pos e
  drift (e i) : P.drift i (shift (site e) x) = W.drift (slot e i)
  rate (e i) : P.rate i (shift (site e) x) = D.rate (slot e i)

namespace Realizes
variable {P} {L E : Type*} {W : Web L E} {K : Set E} {D : W.Keep K}
variable {shift : Rank → Ω → Ω} {x : Ω} (A : P.Realizes D shift x)

lemma ticks_eq (e : E) (i : I) : W.ticks K (A.slot e i) e = {t | P.hit i t (shift (A.site e) x)} := by
  ext t; exact (A.keep _).trans (by rw [A.walk]; rfl)

lemma test_iff (e : E) (ε : ℝ) (N : ℕ) : D.Test ε N e ↔ shift (A.site e) x ∈ P.bad ε N := by
  constructor
  · rintro ⟨he,l,hl,t,ht,hh⟩; obtain ⟨i,rfl⟩ := (A.labels e l).mp hl
    refine ⟨(A.keep e).mp he,i,t,?_,?_⟩
    · change iter _ _ _ _ ∈ _; rw [←A.walk]; exact (A.keep _).mp ht
    · simp only [←A.ticks_eq, A.disp, A.drift, A.rate,sub_sub] ; exact hh
  · rintro ⟨he,i,t,ht,hh⟩
    refine ⟨(A.keep e).mpr he,A.slot e i,(A.labels ..).mpr ⟨i,rfl⟩,t,?_,?_⟩
    · apply (A.keep _).mpr; rw [A.walk]; exact ht
    · simp only [←A.ticks_eq, A.disp, A.drift, A.rate,sub_sub] at hh; exact hh

include A in
/-- Actual disk and leaf counts in `Keep.tails`, with no unproved assertion
of stationarity for any constructed subweb. -/
theorem tails {ε : ℝ} (hε : 0 < ε)
    (hlocal : ∀ z, P.Approx (shift z x))
    (hsp : Uniform (fun k r => gridMean shift (P.load ε k) r x))
    (hT : ∀ z i, Uniform (fun k r => birkhoffAverage ℝ (P.T i) (P.load ε k) (r+1) (shift z x)))
    (hS : ∀ z i, Uniform (fun k r => birkhoffAverage ℝ (P.S i) (P.load ε k) (r+1) (shift z x))) : D.web.Tails ε := by
  apply D.tails _ hε
  · intro δ hδ; obtain ⟨N,hN⟩ := P.grid_count hsp δ hδ
    refine ⟨N,?_⟩; filter_upwards [hN] with m hm
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn A.site ?_ A.injective.injOn)) hm
    intro e he; obtain ⟨hm,hp⟩ := Finset.mem_filter.mp he
    apply Finset.mem_filter.mpr ⟨lattice_mem_tile ?_,(A.test_iff ..).mp hp⟩
    rw [← A.pos]; exact (W.mem_inside e m).mp hm
  · intro l hr; obtain ⟨e,he,hl⟩ := hr; refine ⟨e,he,hl,?_⟩
    obtain ⟨i,rfl⟩ := (A.labels e l).mp hl
    intro δ hδ; obtain ⟨N,hN⟩ := P.leaf_count (hT (A.site e) i) (hS (A.site e) i) δ hδ
    refine ⟨N,?_⟩; filter_upwards [hN] with m hm
    have hfilter : (box m).filter (fun t => D.Test ε N (W.clock (A.slot e i) e t)) =
        (box m).filter (fun t => iter (P.T i) (P.S i) t (shift (A.site e) x) ∈ P.bad ε N) := by
      ext t; simp only [Finset.mem_filter, A.test_iff, A.walk]
    rwa [hfilter]
  · intro e he l hl; obtain ⟨i,rfl⟩ := (A.labels e l).mp hl
    have H := (hlocal (A.site e) ((A.keep e).mp he) i).2.2
    simpa only [A.disp, A.drift, sub_sub] using H

end Realizes

/-- A nonergodic maximal theorem of the exact form furnished by
`SquareErgodic15.ZAction.centered_uniform_bad_tails` or
`Bilateral15.uniform_leaf`.  Factored out for import hygiene. -/
def Law (μ : Measure Ω) (avg : (Ω → ℝ) → ℕ → Ω → ℝ) : Prop :=
  ∀ f : ℕ → Ω → ℝ, (∀ k, Measurable (f k)) → (∀ k, Integrable (f k) μ) →
    (∀ k, 0 ≤ f k) → Antitone f → Tendsto (fun k => ∫ x, f k x ∂μ) atTop (𝓝 0) →
    ∀ᵐ x ∂μ, Uniform (fun k r => avg (f k) r x)

structure Profile (shift : Rank → Ω → Ω) (x : Ω) (ε : ℝ) : Prop where
  approx (z) : P.Approx (shift z x)
  grid : Uniform (fun k r => gridMean shift (P.load ε k) r x)
  forward (z i) : Uniform (fun k r => birkhoffAverage ℝ (P.T i) (P.load ε k) (r+1) (shift z x))
  backward (z i) : Uniform (fun k r => birkhoffAverage ℝ (P.S i) (P.load ε k) (r+1) (shift z x))

lemma ae_profile [Finite I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Rank → Ω → Ω} (hpres : ∀ z, MeasurePreserving (shift z) μ μ)
    (hs : Law μ (gridMean shift)) (hT : ∀ i, Law μ (fun f r => birkhoffAverage ℝ (P.T i) f (r+1)))
    (hS : ∀ i, Law μ (fun f r => birkhoffAverage ℝ (P.S i) f (r+1)))
    (h : ∀ᵐ x ∂μ, P.Approx x) {ε : ℝ} (hε : 0 < ε) : ∀ᵐ x ∂μ, P.Profile shift x ε := by
  have transfer {p : Ω → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, ∀ z, p (shift z x) :=
    ae_all_iff.mpr (fun z => (hpres z).quasiMeasurePreserving.ae hp)
  have uniform {a} (H : Law μ a) := H (P.load ε) (P.load_meas ε) (P.load_int ε) (P.load_nonneg ε)
    (P.load_antitone hε.le) (P.load_mean h hε)
  have ht' := transfer (ae_all_iff.mpr (fun i => uniform (hT i)))
  have hp' := transfer (ae_all_iff.mpr (fun i => uniform (hS i)))
  filter_upwards [transfer h,uniform hs,ht',hp'] with x hx hs' ht' hp'; exact ⟨hx,hs',ht',hp'⟩

lemma load_tolerance {α β : ℝ} (h : α ≤ β) (n : ℕ) : P.load β n ≤ P.load α n := by
  have he : P.bad β n ⊆ P.bad α n := by
    rintro x ⟨hx,i,t,ht,hh⟩
    exact ⟨hx,i,t,ht,(mul_le_mul_of_nonneg_right h ((Nat.cast_nonneg n).trans (le_max_left _ _))).trans_lt hh⟩
  intro x; unfold load; split_ifs with a b b <;> norm_num; exact b (he a)

lemma Uniform.mono {a b : ℕ → ℕ → ℝ} (h : Uniform a) (hle : b ≤ a) : Uniform b := by
  intro δ hd; obtain ⟨N,hN⟩ := h δ hd; exact ⟨N,fun k hk r => (hle k r).trans_lt (hN k hk r)⟩

lemma Profile.mono {shift : Rank → Ω → Ω} {x : Ω} {α β : ℝ} (h : P.Profile shift x α) (hle : α ≤ β) :
    P.Profile shift x β := by
  have ha (V : Ω → Ω) (x : Ω) (n r : ℕ) : birkhoffAverage ℝ V (P.load β n) (r+1) x ≤
      birkhoffAverage ℝ V (P.load α n) (r+1) x := by
    unfold birkhoffAverage birkhoffSum; simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => P.load_tolerance hle n (V^[j] x))) (by positivity)
  refine ⟨h.approx, h.grid.mono (fun n r => ?_), fun z i => (h.forward z i).mono (ha _ _),
    fun z i => (h.backward z i).mono (ha _ _)⟩
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ => P.load_tolerance hle n (shift z x))) (by positivity)

/-- One conull set works for ALL real tolerances, despite a sample-specific
`Params.ε`, and all true lattice roots/slots in each chart. There is no
measurability assumption on any uncountable quantifier over charts. -/
theorem ae_all [Finite I] {μ : Measure Ω} [IsFiniteMeasure μ]
    {shift : Rank → Ω → Ω} (hpres : ∀ z, MeasurePreserving (shift z) μ μ)
    (hs : Law μ (gridMean shift)) (hT : ∀ i, Law μ (fun f r => birkhoffAverage ℝ (P.T i) f (r+1)))
    (hS : ∀ i, Law μ (fun f r => birkhoffAverage ℝ (P.S i) f (r+1)))
    (h : ∀ᵐ x ∂μ, P.Approx x) : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → P.Profile shift x ε := by
  have H (n : ℕ) := P.ae_profile hpres hs hT hS h (by positivity : 0 < 1/((n:ℝ)+1))
  filter_upwards [ae_all_iff.mpr H] with x hx
  intro ε hε; obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  exact (hx n).mono P hn.le

lemma Realizes.kept_tails {P : Probe I Ω} {L E : Type*} {W : Web L E} {K : Set E} {D : W.Keep K}
    {shift : Rank → Ω → Ω} {x : Ω} (A : P.Realizes D shift x) {ε : ℝ} (hε : 0 < ε)
    (H : P.Profile shift x ε) : D.web.Tails ε := A.tails hε H.approx H.grid H.forward H.backward

/-- The raw Palm pointer on a cold root is the identity. Therefore a
measure-preserving reanchor on the unnormalized hot restriction also preserves
the original lattice law, as needed by the single-measure `ae_all`. -/
lemma preserves_full {μ : Measure Ω} {U : Set Ω} (hU : MeasurableSet U) {T : Ω → Ω}
    (h : MeasurePreserving T (μ.restrict U) (μ.restrict U)) (hid : ∀ x ∉ U, T x=x) : MeasurePreserving T μ μ := by
  have hi : MeasurePreserving T (μ.restrict Uᶜ) (μ.restrict Uᶜ) :=
    (MeasurePreserving.id _).congr h.measurable ((ae_restrict_iff' hU.compl).mpr (Eventually.of_forall (fun x hx => (hid x hx).symm)))
  refine ⟨h.measurable,?_⟩; rw [← Measure.restrict_add_restrict_compl hU (μ:=μ), Measure.map_add _ _ h.measurable, h.map_eq, hi.map_eq]

end Probe
end
end Erdos101.Seed.Ordinal
