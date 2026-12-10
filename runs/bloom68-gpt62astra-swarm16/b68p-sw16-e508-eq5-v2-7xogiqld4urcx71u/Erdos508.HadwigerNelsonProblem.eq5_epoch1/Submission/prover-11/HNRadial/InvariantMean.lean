import FormalConjecturesUtil

/-! # Positive normalized translation-invariant averaging on discrete abelian groups

Finite products of Cesàro averages along listed elements give a Reiter net, which
has an ultralimit. Boundedness below refers to pointwise bounded real functions;
no continuity, measurability or topology on the group is required.
-/

noncomputable section
namespace EuclideanMean
open Filter Topology
variable {G : Type*}

def Bound (f : G → ℝ) : Prop := ∃ B, ∀ x, |f x| ≤ B

lemma Bound.const (c : ℝ) : Bound (fun _ : G => c) := ⟨_,fun _ => le_rfl⟩

lemma Bound.add {f g : G → ℝ} (hf : Bound f) (hg : Bound g) :
    Bound (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a+b, fun x => (abs_add_le ..).trans (add_le_add (ha x) (hb x))⟩

lemma Bound.mul {f : G → ℝ} (c : ℝ) (hf : Bound f) : Bound (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨|c| * a,fun x => by simpa only [abs_mul] using (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg c))⟩

lemma Bound.comp {H : Type*} {f : G → ℝ} (hf : Bound f) (g : H → G) : Bound (f ∘ g) :=
  let ⟨a,ha⟩ := hf; ⟨a,fun x => ha (g x)⟩

variable [AddCommGroup G]

private def shift (t : G) (f : G → ℝ) : G → ℝ := fun x => f (x + t)

private def av (t : G) (n : ℕ) (f : G → ℝ) : G → ℝ :=
  fun x => (∑ j ∈ Finset.range (n+1), f (x+j • t)) / ((n:ℝ)+1)

private lemma av_shift (s t : G) (n : ℕ) (f : G → ℝ) :
    av s n (shift t f) = shift t (av s n f) := by
  funext x
  simp [av, shift, add_right_comm]

private lemma av_bound (t : G) (n : ℕ) (f : G → ℝ) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    ∀ x, |av t n f x| ≤ B := by
  intro x
  dsimp [av]
  rw [abs_div, abs_of_pos (show (0:ℝ)<n+1 by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), |f (x+j • t)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ ∈ Finset.range (n+1), B := Finset.sum_le_sum fun _ _ => hb _
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private lemma av_const (t : G) (n : ℕ) (c : ℝ) :
    av t n (fun _ => c) = fun _ => c := by
  funext x
  simp [av, nsmul_eq_mul, div_eq_iff (show (n:ℝ)+1≠0 by positivity),mul_comm]

private lemma av_add (s : G) (n : ℕ) (f g : G → ℝ) :
    av s n (fun x => f x+g x) = fun x => av s n f x+av s n g x := by
  funext x; simp [av, Finset.sum_add_distrib,add_div]

private lemma av_mul (t : G) (n : ℕ) (c : ℝ) (f : G → ℝ) :
    av t n (fun x => c*f x) = fun x => c*(av t n f x) := by
  funext x; simp [av, ← Finset.mul_sum,mul_div_assoc]

private lemma av_sub (s : G) (n : ℕ) (f g : G → ℝ) :
    av s n (fun x => f x-g x) = fun x => av s n f x-av s n g x := by
  funext x; simp [av, Finset.sum_sub_distrib,sub_div]

private lemma av_nonneg (s : G) (n : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ av s n f x := fun x => by
      exact div_nonneg (Finset.sum_nonneg fun i _ => hf _) (by positivity)

private lemma av_error (t : G) (n : ℕ) (f : G → ℝ) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    ∀ x, |av t n (shift t f) x - av t n f x| ≤ (2*B)/((n:ℝ)+1) := by
  intro x
  simp only [av, shift, ← sub_div, ← Finset.sum_sub_distrib]
  have e : ∀ j : ℕ, x + j•t + t = x + (j+1)•t := fun j => by rw [add_nsmul]; simp [add_assoc]
  simp_rw [e]
  rw [Finset.sum_range_sub (fun k => f (x + k • t)) (n+1)]
  rw [abs_div, abs_of_pos (by positivity : 0< (n:ℝ)+1)]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (by linarith [hb (x + (n+1) • t), hb (x + 0 • t)])) (by positivity)

private def avs (l : List G) (n : ℕ) (f : G → ℝ) : G → ℝ := l.foldr (fun s => av s n) f

private lemma avs_bound (l : List G) (n : ℕ) (f : G → ℝ) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    ∀ x, |avs l n f x| ≤ B := by
  induction l with
  | nil => exact hb
  | cons y l ih => exact av_bound y n _ _ ih

private lemma avs_const (l : List G) (n : ℕ) (c : ℝ) :
    avs l n (fun _ => c) = fun _ => c := by
  induction l with
  | nil => rfl
  | cons s l ih => change av s n (avs l n (fun _ => c)) = _; rw [ih, av_const]

private lemma avs_add (l : List G) (n : ℕ) (f g : G → ℝ) :
    avs l n (fun x => f x+g x) = fun x => avs l n f x+avs l n g x := by
  induction l with
  | nil => rfl
  | cons s l ih => exact (congrArg (av s n) ih).trans (av_add ..)

private lemma avs_mul (l : List G) (n : ℕ) (c : ℝ) (f : G → ℝ) :
    avs l n (fun x => c*f x) = fun x => c*(avs l n f x) := by
  induction l with
  | nil => rfl
  | cons s l ih => exact (congrArg (av s n) ih).trans (av_mul ..)

private lemma avs_nonneg (l : List G) (n : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ avs l n f x := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact av_nonneg s n _ ih

private lemma avs_shift (l : List G) (n : ℕ) (t : G) (f : G → ℝ) :
    avs l n (shift t f) = shift t (avs l n f) := by
  induction l with
  | nil => rfl
  | cons s l ih => exact (congrArg (av s n) ih).trans (av_shift ..)

private lemma avs_error (l : List G) (t : G) (ht : t ∈ l) (n : ℕ) (f : G → ℝ) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    ∀ x, |avs l n (shift t f) x - avs l n f x| ≤ (2*B)/((n:ℝ)+1) := by
  induction l with
  | nil => simp at ht
  | cons s l ih =>
    rcases List.mem_cons.mp ht with rfl | H
    · change ∀ x, |av t n (avs l n (shift t f)) x - av t n (avs l n f) x| ≤ _
      rw [avs_shift]
      exact av_error t n (avs l n f) B (avs_bound l n f B hb)
    · have hh := av_bound s n (fun x => avs l n (shift t f) x - avs l n f x) _ (ih H)
      rw [av_sub] at hh
      exact hh

private abbrev Idx (G : Type*) := Finset G × ℕ
private def sample (f : G → ℝ) (p : Idx G) := avs p.1.toList p.2 f 0
private def U (G : Type*) [AddCommGroup G] : Ultrafilter (Idx G) := by
  classical
  exact Ultrafilter.of atTop

/-- An averaging functional. Its properties below require boundedness; the value
on an unbounded argument is unspecified. -/
def avg (f : G → ℝ) : ℝ := limUnder (U G : Filter (Idx G)) (sample f)

private lemma tendsto_avg (f : G → ℝ) (hf : Bound f) :
    Tendsto (sample f) (U G : Filter (Idx G)) (𝓝 (avg f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨B,hb⟩ := hf
  have hu : Set.Icc (-B) B ∈ Ultrafilter.map (sample f) (U G) := by
    rw [Ultrafilter.mem_map, ← Ultrafilter.mem_coe]
    exact Filter.Eventually.of_forall fun p => abs_le.mp (avs_bound p.1.toList p.2 f B hb 0)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hu
  exact ⟨x, by rwa [Ultrafilter.coe_map] at hx⟩

@[simp] lemma avg_const (c : ℝ) : avg (fun _ : G => c) = c := by
  apply tendsto_nhds_unique (tendsto_avg _ (Bound.const c))
  change Tendsto (fun p : Idx G => avs p.1.toList p.2 (fun _ => c) 0) _ _
  simp only [avs_const]; exact tendsto_const_nhds

lemma avg_add {f g : G → ℝ} (hf : Bound f) (hg : Bound g) :
    avg (fun x => f x+g x) = avg f+avg g := by
  apply tendsto_nhds_unique (tendsto_avg _ (hf.add hg))
  change Tendsto (fun p : Idx G => avs p.1.toList p.2 (fun x => f x + g x) 0) _ _
  simpa only [sample, avs_add] using (tendsto_avg f hf).add (tendsto_avg g hg)

lemma avg_mul (c : ℝ) {f : G → ℝ} (hf : Bound f) :
    avg (fun x => c*f x) = c*avg f := by
  apply tendsto_nhds_unique (tendsto_avg _ (hf.mul c))
  change Tendsto (fun p : Idx G => avs p.1.toList p.2 (fun x => c * f x) 0) _ _
  simpa only [sample, avs_mul] using (tendsto_avg f hf).const_mul c

lemma avg_nonneg {f : G → ℝ} (hf : Bound f) (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  ge_of_tendsto (tendsto_avg f hf) (Filter.Eventually.of_forall fun p =>
    avs_nonneg p.1.toList p.2 f h 0)

lemma abs_avg_le {f : G → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |avg f| ≤ B :=
  le_of_tendsto ((continuous_abs.tendsto _).comp (tendsto_avg f ⟨B,hb⟩))
    (Filter.Eventually.of_forall fun p => avs_bound p.1.toList p.2 f B hb 0)

lemma avg_shift (t : G) {f : G → ℝ} (hb : Bound f) :
    avg (fun x => f (x+t)) = avg f := by
  classical
  have Hu : (U G : Filter (Idx G)) ≤ atTop := Ultrafilter.of_le _
  have H := tendsto_avg (shift t f) (hb.comp fun x => x+t)
  obtain ⟨B, hb⟩ := hb
  have z : Tendsto (fun p : Idx G => 2*B/((p.2:ℝ)+1)) (U G : Filter (Idx G)) (𝓝 0) := by
    apply Tendsto.mono_left _ Hu
    have h : Tendsto (fun p : Idx G => p.2) atTop atTop := by
      rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h |>.const_mul (2*B) using 1 <;> simp [div_eq_mul_inv]
  have he : Tendsto (fun p : Idx G => (sample (shift t f) p - sample f p)) (U G : Filter (Idx G)) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Filter.Eventually.of_forall fun p => abs_nonneg _) ?_ z
    apply Filter.Eventually.filter_mono Hu
    filter_upwards [eventually_ge_atTop (({t},0) : Idx G)] with p hp
    have htp : t ∈ p.1 := hp.1 (Finset.mem_singleton_self t)
    exact avs_error p.1.toList t (Finset.mem_toList.mpr htp) p.2 f B hb 0
  exact sub_eq_zero.mp <| tendsto_nhds_unique (H.sub (tendsto_avg f ⟨B,hb⟩)) he

/-- Euclidean motions are specified by their angle and their translation. -/
def rho (a : ℝ) := Complex.exp (a * Complex.I)

def act (a : ℝ) (t x : ℂ) := t+rho a*x

lemma rho_add (a b : ℝ) : rho (a+b) = rho a * rho b := by
  simp [rho, add_mul, Complex.exp_add]

lemma act_act (a b : ℝ) (s t x : ℂ) : act a s (act b t x) = act (a+b) (act a s t) x := by
  simp only [act,rho_add]; ring

lemma act_dist (a : ℝ) (s x y : ℂ) : dist (act a s x) (act a s y) = dist x y := by
  simp [act, dist_eq_norm, ← mul_sub, rho]

/-- Mean invariant under right composition by any orientation-preserving Euclidean motion. -/
def motions (F : ℝ → ℂ → ℝ) : ℝ := avg fun a => avg (F a)

def MBound (F : ℝ → ℂ → ℝ) : Prop := ∃ B, ∀ a x, |F a x| ≤ B

private lemma MBound.slice {F} (h : MBound F) (a) : Bound (F a) :=
  let ⟨B,hB⟩ := h; ⟨B,hB a⟩

private lemma MBound.averaged {F} (h : MBound F) : Bound (fun a => avg (F a)) :=
  let ⟨B,hB⟩ := h; ⟨B,fun a => abs_avg_le (hB a)⟩

@[simp] lemma motions_const (c : ℝ) : motions (fun _ _ => c) = c := by simp [motions]

lemma motions_add {F H} (hF : MBound F) (hH : MBound H) :
    motions (fun a t => F a t + H a t) = motions F + motions H := by
  simp_rw [motions, avg_add (hF.slice _) (hH.slice _)]
  exact avg_add hF.averaged hH.averaged

lemma motions_mul (c : ℝ) {F} (hF : MBound F) :
    motions (fun a t => c*F a t) = c*motions F := by
  simp_rw [motions, avg_mul c (hF.slice _)]
  exact avg_mul c hF.averaged

lemma motions_nonneg {F} (hF : MBound F) (h : ∀ a t, 0 ≤ F a t) : 0 ≤ motions F :=
  avg_nonneg hF.averaged (fun a => avg_nonneg (hF.slice a) (h a))

lemma motions_right {F} (hF : MBound F) (b : ℝ) (y : ℂ) :
    motions (fun a s => F (a+b) (act a s y)) = motions F := by
  have hh (a : ℝ) : avg (fun s => F (a+b) (act a s y)) = avg (F (a+b)) :=
    avg_shift (rho a*y) (hF.slice (a+b))
  exact (congrArg avg (funext hh)).trans (avg_shift b (f := fun a : ℝ => avg (F a)) hF.averaged)

/-- Indicator of equality between colors after the same motion. -/
def equalAt {n : ℕ} (c : ℂ → Fin n) (x y : ℂ) (a : ℝ) (s : ℂ) : ℝ :=
  if c (act a s x) = c (act a s y) then 1 else 0

lemma equalAt_bd {n : ℕ} (c : ℂ → Fin n) (x y : ℂ) : MBound (equalAt c x y) :=
  ⟨1,fun a s => by unfold equalAt; split <;> simp⟩

/-- Motion-averaged probability of equal colors, for arbitrary colorings without regularity. -/
def equalProb {n : ℕ} (c : ℂ → Fin n) (x y : ℂ) : ℝ := motions (equalAt c x y)

lemma equalProb_inv {n : ℕ} (c : ℂ → Fin n) (b : ℝ) (t x y : ℂ) :
    equalProb c (act b t x) (act b t y) = equalProb c x y := by
  have hh : equalAt c (act b t x) (act b t y) = (fun a s => equalAt c x y (a+b) (act a s t)) := by
    funext a s; simp only [equalAt,act_act]
  exact (congrArg motions hh).trans (motions_right (equalAt_bd c x y) b t)

@[simp] lemma equalProb_self {n : ℕ} (c : ℂ → Fin n) (x : ℂ) : equalProb c x x = 1 := by
  have hh : equalAt c x x = fun _ _ => 1 := by funext a s; simp [equalAt]
  exact (congrArg motions hh).trans (motions_const _)

lemma equalProb_unit {n : ℕ} {c : ℂ → Fin n}
    (proper : ∀ x y, dist x y = 1 → c x ≠ c y) {x y : ℂ} (h : dist x y = 1) :
    equalProb c x y = 0 := by
  have eh (a : ℝ) (s : ℂ) : c (act a s x) ≠ c (act a s y) := proper _ _ ((act_dist a s x y).trans h)
  have hh : equalAt c x y = fun _ _ => 0 := by funext a s; simp [equalAt,eh]
  exact (congrArg motions hh).trans (motions_const _)

open SimpleGraph in
lemma proper_from_colorable {n : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable n) :
    ∃ c : ℂ → Fin n, ∀ x y : ℂ, Dist.dist x y = 1 → c x ≠ c y := by
  obtain ⟨c⟩ := h
  let e := Complex.orthonormalBasisOneI.repr
  exact ⟨fun x => c ⟨e x,Set.mem_univ _⟩, fun x y hxy => c.valid ((e.dist_map x y).trans hxy)⟩

#print axioms avg_shift
#print axioms motions_right
#print axioms equalProb_unit
end EuclideanMean
