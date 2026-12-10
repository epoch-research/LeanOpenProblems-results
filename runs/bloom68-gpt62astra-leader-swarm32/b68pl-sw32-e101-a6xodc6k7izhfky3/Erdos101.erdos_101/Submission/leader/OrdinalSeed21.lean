import Submission.Seed21

/-! Discrete annular reconstruction for a planar ordinal chart. Only marked-node
    successor clocks are used here; no suspended arclength or crossing of the
    inter-node polygonal links is assumed. -/
namespace Erdos101.Seed.Ordinal

noncomputable section
open Filter
open scoped Classical

/-- Signed exterior area of two planar vectors (in Euclidean complex coordinates). -/
def wedge (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

def dot (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

/-- In squared coordinates: the affine line through `p` with (nonzero)
  direction `v` enters the radius-`r` origin disk. -/
def Hits (p v : ℂ) (r : ℝ) : Prop := wedge p v ^ 2 ≤ ‖v‖^2 * r^2

private lemma n2 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma dot_sq_add_wedge_sq (a b : ℂ) : dot a b ^ 2 + wedge a b ^ 2 = ‖a‖ ^ 2 * ‖b‖^2 := by
  rw [n2, n2]; unfold dot wedge; ring

/-- Among any two separated drift directions through a point of a slightly
    enlarged disk at least one supporting line enters the smaller disk. -/
lemma one_hits {p v w : ℂ} {r d : ℝ} (hp : ‖p‖^2 ≤ (1+d)*r^2)
    (hs : 4*d*‖v‖^2*‖w‖^2 ≤ wedge v w ^ 2) : Hits p v r ∨ Hits p w r := by
  by_contra! h
  obtain ⟨hv,hw⟩ := h
  have hv' := lt_of_not_ge hv
  have hw' := lt_of_not_ge hw
  change ‖v‖^2*r^2 < wedge p v ^2 at hv'
  change ‖w‖^2*r^2 < wedge p w ^2 at hw'
  have dv : dot p v ^2 < ‖v‖^2 * (‖p‖^2-r^2) := by nlinarith only [dot_sq_add_wedge_sq p v, hv']
  have dw : dot p w ^2 < ‖w‖^2 * (‖p‖^2-r^2) := by nlinarith only [dot_sq_add_wedge_sq p w, hw']
  have nv : 0 < ‖v‖^2 := lt_of_le_of_ne (sq_nonneg _) (by intro he; rw [←he,zero_mul] at dv; exact (sq_nonneg _).not_gt dv)
  have nw : 0 < ‖w‖^2 := lt_of_le_of_ne (sq_nonneg _) (by intro he; rw [←he,zero_mul] at dw; exact (sq_nonneg _).not_gt dw)
  have hr : r^2 ≤ ‖p‖^2 := by
    have h := (mul_pos_iff_of_pos_left nv).mp ((sq_nonneg _).trans_lt dv); linarith
  have hdet : wedge v w ^2 * ‖p‖^2 ≤ 2*‖w‖^2*(dot p v)^2 + 2*‖v‖^2*(dot p w)^2 := by
    have id : wedge v w ^2 * ‖p‖^2 =
        (w.im * dot p v - v.im * dot p w)^2 + (w.re * dot p v - v.re * dot p w)^2 := by
      rw [n2]; unfold wedge dot; ring
    rw [id,n2,n2]
    nlinarith only [sq_nonneg (w.im*dot p v+v.im*dot p w), sq_nonneg (w.re*dot p v+v.re*dot p w)]
  have lt := add_lt_add (mul_lt_mul_of_pos_left dv (show 0 < 2*‖w‖^2 by positivity))
    (mul_lt_mul_of_pos_left dw (show 0 < 2*‖v‖^2 by positivity))
  nlinarith only [lt_of_le_of_lt hdet lt, mul_le_mul_of_nonneg_right hs (sq_nonneg r),
    mul_le_mul_of_nonneg_left hr (sq_nonneg (wedge v w)),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*‖v‖^2*‖w‖^2 by positivity)]

/-- Uniform separation suffices in adjacent disk radii. -/
lemma one_hits_margin {p v w : ℂ} {η R : ℝ} (hη : 0 ≤ η) (hsml : η ≤ 1/4)
    (_hR : 0 ≤ R) (hp : ‖p‖ ≤ (1+η)*R) (hs : 64*η*‖v‖^2*‖w‖^2 ≤ wedge v w ^2) :
    Hits p v ((1-η)*R) ∨ Hits p w ((1-η)*R) := by
  apply one_hits (d:=16*η) _ (by convert hs using 1; ring)
  have h1 : (1+η)^2 ≤ (1+16*η)*(1-η)^2 := by
    have hη' : 0 ≤ η^2*η := by positivity
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hsml)]
  nlinarith [sq_le_sq' (show -((1+η)*R) ≤ ‖p‖ by nlinarith [norm_nonneg p]) hp,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg R)]

/-- The nearest clock along a supporting line is bounded by the origin
    distance if the (un-normalized) speed is at least one. -/
lemma hit_clock {p v : ℂ} {r : ℝ} (hr : 0 ≤ r) (hv : 1 ≤ ‖v‖) (h : Hits p v r) :
    ∃ t : ℝ, |t| ≤ ‖p‖ ∧ ‖p+(t:ℂ)*v‖ ≤ r := by
  let t := -(p/v).re
  have nv : 0 < ‖v‖ := (by positivity : (0:ℝ) < 1).trans_le hv
  refine ⟨t, ?_, ?_⟩
  · dsimp only [t]; rw [abs_neg]
    calc |(p/v).re| ≤ ‖p/v‖ := Complex.abs_re_le_norm _
      _ = ‖p‖/‖v‖ := norm_div _ _
      _ ≤ ‖p‖ := div_le_self (norm_nonneg _) hv
  · have ht : t = -dot p v / ‖v‖^2 := by
      dsimp [t,dot]; rw [Complex.div_re, Complex.sq_norm]; ring
    have heq : ‖p+(t:ℂ)*v‖ ^2 * ‖v‖^2 = wedge p v ^2 := by
      rw [n2 (p+_), n2 v, ht, n2 v]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.add_im, Complex.mul_im, add_zero]
      have hnv : v.re^2+v.im^2 ≠ 0 := (n2 v) ▸ (ne_of_gt (sq_pos_of_pos nv))
      unfold dot wedge; field_simp; ring
    apply le_of_sq_le_sq _ hr
    exact le_of_mul_le_mul_right (a:=‖v‖^2) (by rw [heq,mul_comm]; exact h) (sq_pos_of_pos nv)

/-- A marked-node clock along an abstract row of a two-dimensional rank
  chart. Events comprise exactly the retained marks. -/
structure Web (L E : Type*) where
  pos : E → ℂ
  inside : ℝ → Finset E
  mem_inside (e R) : e ∈ inside R ↔ ‖pos e‖ ≤ R
  rows : E → Finset L
  card_rows (e) : (rows e).card = 4
  drift : L → ℂ
  clock : L → E → ℤ → E
  clock_mem {l e} (h : l ∈ rows e) (k) : l ∈ rows (clock l e k)
  clock_inj {l e} (h : l ∈ rows e) : Function.Injective (clock l e)
  clock_surj {l e f} (h : l ∈ rows e) (h' : l ∈ rows f) : ∃ k, clock l e k = f
  /-- At least one rank coordinate advances by ≥1 at each clock tick. -/
  clock_spread {l e} (h : l ∈ rows e) (k : ℤ) : |(k:ℝ)| ≤ ‖pos (clock l e k)-pos e‖
  active (l) : ∃ e, l ∈ rows e

namespace Web
variable {L E : Type*} (W : Web L E)

/-- Good node for a radius: every incident row follows its own drift uniformly
    over the relevant finite two-sided clock window. -/
def Good (ε R : ℝ) (e : E) : Prop := ∀ l ∈ W.rows e, ∀ k : ℤ, |(k:ℝ)| ≤ 4*R →
  ‖W.pos (W.clock l e k)-(W.pos e+(k:ℂ)*W.drift l)‖ ≤ ε*R

/-- All retained nodes on `l` in the given observation disk. -/
def nodes (R : ℝ) (l : L) : Finset E := by
  classical exact (W.inside R).filter (fun e => l ∈ W.rows e)

@[simp] lemma mem_nodes {l : L} {e : E} {R : ℝ} : e ∈ W.nodes R l ↔ ‖W.pos e‖ ≤ R ∧ l ∈ W.rows e := by
  classical simp [nodes, W.mem_inside]

private lemma clock_count (t u : ℝ) : u-1 ≤ ((Finset.Icc ⌈t⌉ ⌊t+u⌋).card:ℝ) := by
  rw [Int.card_Icc]
  have h := Int.self_le_toNat (⌊t+u⌋+1-⌈t⌉)
  have h' : (⌊t+u⌋:ℝ)+1-(⌈t⌉:ℝ) ≤ ((⌊t+u⌋+1-⌈t⌉).toNat:ℝ) := by exact_mod_cast h
  linarith [Int.sub_one_lt_floor (t+u), Int.ceil_lt_add_one t]

/-- Clock-to-catalog lemma: a good row following an affine supporting line
    through the inner disk has ≥σR/2 **distinct retained nodes** in B_R. -/
lemma rich_of_clock {η σ K R ε t : ℝ} {e : E} {l : L}
    (hR : 0 ≤ R) (hσ : σ ≤ 1) (hm : σ*K+ε ≤ η) (hlarge : 2 ≤ σ*R)
    (hel : l ∈ W.rows e) (hgood : W.Good ε R e) (hv : ‖W.drift l‖ ≤ K)
    (ht : |t| ≤ 2*R) (hfoot : ‖W.pos e+(t:ℂ)*W.drift l‖ ≤ (1-η)*R) :
    σ*R/2 ≤ ((W.nodes R l).card:ℝ) := by
  classical
  let s := Finset.Icc ⌈t⌉ ⌊t+σ*R⌋
  have sub (k : ℤ) (hk : k ∈ s) : W.clock l e k ∈ W.nodes R l := by
    have hkl : t ≤ (k:ℝ) := (Int.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hk).1)
    have hkr : (k:ℝ) ≤ t+σ*R := (by exact_mod_cast (Finset.mem_Icc.mp hk).2 : (k:ℝ) ≤ (⌊t+σ*R⌋:ℝ)).trans (Int.floor_le _)
    have hkb : |(k:ℝ)| ≤ 4*R := by
      have hu := mul_le_mul_of_nonneg_right hσ hR
      obtain ⟨hl,hr⟩ := abs_le.mp ht
      apply abs_le.mpr; constructor <;> linarith
    apply W.mem_nodes.mpr ⟨_, W.clock_mem hel k⟩
    have hpos : 0 ≤ (k:ℝ)-t := by linarith
    have hlen : ‖(((k:ℝ)-t:ℝ):ℂ) * W.drift l‖ ≤ σ*R*K := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      exact mul_le_mul (by linarith) hv (norm_nonneg _) (by linarith)
    have id : W.pos e + (k:ℂ)*W.drift l = W.pos e + (t:ℂ)*W.drift l + (((k:ℝ)-t:ℝ):ℂ)*W.drift l := by
      push_cast; ring
    have u := norm_add_le (W.pos (W.clock l e k)-(W.pos e + (k:ℂ)*W.drift l)) (W.pos e + (k:ℂ)*W.drift l)
    rw [sub_add_cancel] at u
    have hsum := norm_add_le (W.pos e + (t:ℂ)*W.drift l) ((((k:ℝ)-t:ℝ):ℂ)*W.drift l)
    rw [←id] at hsum
    nlinarith only [u, hsum, hgood _ hel _ hkb, hlen, hfoot, mul_le_mul_of_nonneg_right hm hR]
  have hcard : s.card ≤ (W.nodes R l).card :=
    Finset.card_le_card_of_injOn _ sub (W.clock_inj hel).injOn
  have hcast : (s.card:ℝ) ≤ _ := Nat.cast_le.mpr hcard
  have hc := clock_count t (σ*R)
  change σ*R-1 ≤ (s.card:ℝ) at hc
  linarith

/-- The frequency catalog: membership threshold σR/2. Radius monotonicity
    is neither assumed nor needed. -/
def catalog (σ R : ℝ) : Finset L := by
  classical exact ((W.inside R).biUnion W.rows).filter (fun l => σ*R/2 ≤ ((W.nodes R l).card:ℝ))

lemma mem_catalog {σ R : ℝ} {l : L} (h : 0 < σ*R) : l ∈ W.catalog σ R ↔ σ*R/2 ≤ ((W.nodes R l).card:ℝ) := by
  classical
  unfold catalog; rw [Finset.mem_filter]; constructor
  · exact And.right
  · intro hc
    have h' : 0 < (W.nodes R l).card := Nat.cast_pos.mp (lt_of_lt_of_le (by linarith) hc)
    obtain ⟨e,he⟩ := Finset.card_pos.mp h'
    obtain ⟨h₁,h₂⟩ := W.mem_nodes.mp he
    exact ⟨Finset.mem_biUnion.mpr ⟨e,(W.mem_inside _ _).mpr h₁,h₂⟩, hc⟩

/-- Upper bound on incidence multiplicity in *any* finite subset, by
    swapping the order of the sums (at most four rows per marked node). -/
lemma fourfold (A : Finset L) (B : Finset E) :
    ∑ l ∈ A, (B.filter (fun e => l ∈ W.rows e)).card ≤ 4 * B.card := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ e ∈ B, ∑ l ∈ A, (if l ∈ W.rows e then 1 else 0) ≤ ∑ _e ∈ B, 4 := by
         apply Finset.sum_le_sum; intro e he
         rw [←Finset.card_filter, ←W.card_rows e]
         exact Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
       _ = _ := by simp [mul_comm]

/-- A frequency catalog is O(R) whenever the lattice site count is O(R²). -/
lemma catalog_count {σ R : ℝ} (h : 0 < σ*R) :
    (W.catalog σ R).card * (σ*R/2) ≤ 4*(W.inside R).card := by
  classical
  calc ((W.catalog σ R).card:ℝ)*(σ*R/2) = ∑ _l ∈ W.catalog σ R, σ*R/2 := by simp
       _ ≤ ∑ l ∈ W.catalog σ R, ((W.nodes R l).card:ℝ) := Finset.sum_le_sum fun _ hl => (W.mem_catalog h).mp hl
       _ ≤ _ := by exact_mod_cast W.fourfold (W.catalog σ R) (W.inside R)

/-- Fixed separation/speed constants after Palm pruning and quantile
    restriction. Arbitrarily small uniform angular separation is allowed. -/
structure Params where
  η : ℝ
  σ : ℝ
  ε : ℝ
  K : ℝ
  ηpos : 0 < η
  ηle : η ≤ 1/4
  σpos : 0 < σ
  σle : σ ≤ 1
  εpos : 0 < ε
  room : σ*K+ε ≤ η
  min_speed (l) : 1 ≤ ‖W.drift l‖
  max_speed (l) : ‖W.drift l‖ ≤ K
  gap (e) : ∀ l ∈ W.rows e, ∀ m ∈ W.rows e, l ≠ m →
    64*η*‖W.drift l‖^2*‖W.drift m‖^2 ≤ wedge (W.drift l) (W.drift m)^2

/-- Choose annulus constants from any positive squared angular gap. -/
def Params.of_separation {θ K : ℝ} (hθ : 0 < θ) (hK : 1 ≤ K)
    (hv : ∀ l, 1 ≤ ‖W.drift l‖ ∧ ‖W.drift l‖ ≤ K)
    (hθ' : ∀ e, ∀ l ∈ W.rows e, ∀ m ∈ W.rows e, l ≠ m →
       θ*‖W.drift l‖^2*‖W.drift m‖^2 ≤ wedge (W.drift l) (W.drift m)^2) : W.Params := by
  let η := min (1/4:ℝ) (θ/64)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1/4 := min_le_left _ _
  have hη'' : η ≤ θ/64 := min_le_right _ _
  have hK' : 0 < 2*K := by linarith
  exact { η := η, σ := η/(2*K), ε := η/2, K := K, ηpos := hη, ηle := hη',
          σpos := div_pos hη hK', σle := (div_le_iff₀ hK').mpr (by linarith), εpos := by positivity,
          room := by field_simp; linarith, min_speed := fun l => (hv l).1, max_speed := fun l => (hv l).2,
          gap := fun e l hl m hm hd => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (show 64*η ≤ θ by linarith) (sq_nonneg _)) (sq_nonneg _)).trans (hθ' e l hl m hm hd) }

variable (P : W.Params)

lemma old_partners {R : ℝ} (hR : 0 ≤ R) (hlarge : 2 ≤ P.σ*R) {e : E}
    (he : ‖W.pos e‖ ≤ (1+P.η)*R) (hg : W.Good P.ε R e) (l : L) :
    ∃ a ∈ W.catalog P.σ R, ∃ b ∈ W.catalog P.σ R, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧ a ∈ W.rows e ∧ b ∈ W.rows e := by
  classical
  let A := W.catalog P.σ R
  let S := W.rows e
  have capture (a : L) (ha : a ∈ S) (hit : Hits (W.pos e) (W.drift a) ((1-P.η)*R)) : a ∈ A := by
    have hrad : 0 ≤ (1-P.η)*R := mul_nonneg (by linarith [P.ηle]) hR
    obtain ⟨t,ht,hf⟩ := hit_clock hrad (P.min_speed a) hit
    apply (W.mem_catalog (show 0 < P.σ*R by linarith)).mpr
    exact W.rich_of_clock hR P.σle P.room hlarge ha hg (P.max_speed a)
      (ht.trans (he.trans (mul_le_mul_of_nonneg_right (by linarith [P.ηle]) hR))) hf
  have miss : (S \ A).card ≤ 1 := by
    apply Finset.card_le_one.mpr; intro a ha b hb
    obtain ⟨ha,ha'⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hb,hb'⟩ := Finset.mem_sdiff.mp hb
    by_contra hd
    rcases one_hits_margin P.ηpos.le P.ηle hR he (P.gap e a ha b hb hd) with h|h
    · exact ha' (capture a ha h)
    · exact hb' (capture b hb h)
  have h4 : S.card = 4 := W.card_rows _
  have hi : 2 < (S ∩ A).card := by have _ := Finset.card_sdiff_add_card_inter S A; omega
  have hi' : 1 < ((S ∩ A).erase l).card := by
    by_cases hl : l ∈ S ∩ A
    · rw [Finset.card_erase_of_mem hl]; omega
    · rw [Finset.erase_eq_of_notMem hl]; omega
  obtain ⟨a,ha,b,hb,hd⟩ := Finset.one_lt_card.mp hi'
  obtain ⟨hal,ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbl,hb⟩ := Finset.mem_erase.mp hb
  exact ⟨a,(Finset.mem_inter.mp ha).2,b,(Finset.mem_inter.mp hb).2,hal,hbl,hd,
    (Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp hb).1⟩

/-- Uniform-node failures inside the enlarged disk. -/
def bad (R : ℝ) : Finset E := by classical exact (W.inside ((1+P.η)*R)).filter (fun e => ¬ W.Good P.ε R e)

def spoiled (R : ℝ) (l : L) : Finset E := by classical exact (W.bad P R).filter (fun e => l ∈ W.rows e)

def exception (R : ℝ) : Finset L := by
  classical exact (W.catalog P.σ ((1+P.η)*R)).filter (fun l => P.σ*R/4 < ((W.spoiled P R l).card:ℝ))

def window (R : ℝ) (l : L) : Finset E := by
  classical exact W.nodes ((1+P.η)*R) l \ W.bad P R

@[simp] lemma mem_bad {R : ℝ} {e : E} : e ∈ W.bad P R ↔ ‖W.pos e‖ ≤ (1+P.η)*R ∧ ¬ W.Good P.ε R e := by
  classical simp [bad, W.mem_inside]
@[simp] lemma mem_spoiled {R : ℝ} {l : L} {e : E} : e ∈ W.spoiled P R l ↔ e ∈ W.bad P R ∧ l ∈ W.rows e := by
  classical simp [spoiled]
@[simp] lemma mem_exception {R : ℝ} {l : L} : l ∈ W.exception P R ↔ l ∈ W.catalog P.σ ((1+P.η)*R) ∧ P.σ*R/4 < ((W.spoiled P R l).card:ℝ) := by
  classical simp [exception]
@[simp] lemma mem_window {R : ℝ} {l : L} {e : E} : e ∈ W.window P R l ↔ ‖W.pos e‖ ≤ (1+P.η)*R ∧ l ∈ W.rows e ∧ W.Good P.ε R e := by
  classical simp [window]; tauto

/-- A small global bad-site density removes only a small number of row IDs. -/
lemma small_exception {R : ℝ} (hR : 0 < R) (hbad : ((W.bad P R).card:ℝ) ≤ P.σ^2*R^2/128) :
    (W.exception P R).card ≤ ⌊P.σ*((1+P.η)*R)/8⌋₊ := by
  classical
  have hq : 0 < P.σ*R/4 := by positivity [P.σpos]
  have hle : (W.exception P R).card*(P.σ*R/4) ≤ 4*(W.bad P R).card := by
    calc ((W.exception P R).card:ℝ)*(P.σ*R/4) = ∑ _l ∈ W.exception P R, P.σ*R/4 := by simp
         _ ≤ ∑ l ∈ W.exception P R, ((W.spoiled P R l).card:ℝ) :=
           Finset.sum_le_sum fun l hl => ((W.mem_exception P).mp hl).2.le
         _ ≤ _ := by exact_mod_cast W.fourfold (W.exception P R) (W.bad P R)
  have hc : ((W.exception P R).card:ℝ) ≤ P.σ*R/8 := by
    apply le_of_mul_le_mul_right (a:=P.σ*R/4) _ hq; nlinarith only [hle,hbad]
  exact Nat.le_floor (hc.trans (by nlinarith only [mul_nonneg (mul_pos P.σpos P.ηpos).le hR.le]))

lemma rich_window {R : ℝ} (hR : 0 < R) (hm : 16 ≤ P.σ*R) {l : L}
    (hl : l ∈ W.catalog P.σ ((1+P.η)*R)) (he : l ∉ W.exception P R) :
    ⌊P.σ*R/8⌋₊+2 ≤ (W.window P R l).card := by
  classical
  have hsum : (W.window P R l).card + (W.spoiled P R l).card = (W.nodes ((1+P.η)*R) l).card := by
    have hi : W.spoiled P R l = W.nodes ((1+P.η)*R) l ∩ W.bad P R := by ext e; simp; tauto
    rw [hi,window,Finset.card_sdiff_add_card_inter]
  have hpos := P.σpos
  have hpos' := P.ηpos
  have h₁ := (W.mem_catalog (show 0 < P.σ*((1+P.η)*R) by positivity)).mp hl
  have h₂ : ((W.spoiled P R l).card:ℝ) ≤ P.σ*R/4 := le_of_not_gt (fun h => he ((W.mem_exception P).mpr ⟨hl,h⟩))
  have h₃ := Nat.floor_le (show 0 ≤ P.σ*R/8 by linarith)
  have heq : ((W.window P R l).card:ℝ) + ((W.spoiled P R l).card:ℝ) = ((W.nodes ((1+P.η)*R) l).card:ℝ) := by exact_mod_cast hsum
  have h₄ := mul_nonneg (mul_pos hpos hpos').le hR.le
  exact_mod_cast (show (⌊P.σ*R/8⌋₊:ℝ)+2 ≤ (W.window P R l).card by nlinarith only [heq,h₁,h₂,h₃,h₄,hm])

/-- The monotone depth-`N` failure predicate of the pointwise drift theorem. -/
def DeepBad (ε : ℝ) (N : ℕ) (e : E) : Prop := ∃ R : ℝ, N ≤ R ∧ ¬ W.Good ε R e

/-- Pointwise clock Birkhoff and spatial/leaf Birkhoff for decreasing indicators.
    All means may be *conditional*: ergodicity is not required in this interface.
    The spatial centers are integer-radius observation disks. -/
structure Tails (ε : ℝ) : Prop where
  affine (e) : ∀ l ∈ W.rows e, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, ∀ k : ℤ,
    ‖W.pos (W.clock l e k)-(W.pos e+(k:ℂ)*W.drift l)‖ ≤ B+δ*|(k:ℝ)|
  spatial : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
    (((W.inside m).filter (W.DeepBad ε N)).card:ℝ) ≤ δ*m^2
  leaf (l) : ∃ e, l ∈ W.rows e ∧ ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ᶠ m : ℕ in atTop,
    (((Finset.Icc (-(m:ℤ)) (m:ℤ)).filter (fun k => W.DeepBad ε N (W.clock l e k))).card:ℝ) ≤ δ*m

lemma good_eventually (T : W.Tails P.ε) (e : E) : ∀ᶠ R : ℝ in atTop, W.Good P.ε R e := by
  apply (Finset.eventually_all (W.rows e)).mpr; intro l hl
  obtain ⟨B,hB⟩ := T.affine e l hl (P.ε/8) (div_pos P.εpos (by norm_num))
  filter_upwards [eventually_ge_atTop (2*B/P.ε)] with R hR k hk
  have hBr := (div_le_iff₀ P.εpos).mp hR
  have hmul := mul_le_mul_of_nonneg_left hk (show 0 ≤ P.ε/8 by positivity [P.εpos])
  nlinarith only [hB k,hmul,hBr]

lemma eventually_not_deepBad (T : W.Tails P.ε) (e : E) : ∀ᶠ N : ℕ in atTop, ¬ W.DeepBad P.ε N e := by
  obtain ⟨B,hB⟩ := (W.good_eventually P T e).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop ⌈B⌉₊] with N hN
  rintro ⟨R,hR,hfail⟩
  exact hfail (hB _ ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hN).trans hR)))

private lemma ceil_mul_top {a : ℝ} (ha : 1 ≤ a) : Tendsto (fun R : ℝ => ⌈a*R⌉₊) atTop atTop := by
  apply tendsto_atTop.mpr; intro m
  filter_upwards [eventually_ge_atTop (m:ℝ)] with R hR
  have hR' : 0 ≤ R := (Nat.cast_nonneg _).trans hR
  have hmul := mul_le_mul_of_nonneg_right ha hR'
  have hu : (m:ℝ) ≤ (⌈a*R⌉₊:ℝ) := hR.trans ((by simpa using hmul : R ≤ a*R).trans (Nat.le_ceil _))
  exact_mod_cast hu

lemma global_bad (T : W.Tails P.ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ((W.bad P R).card:ℝ) ≤ δ*R^2 := by
  obtain ⟨N,hN⟩ := T.spatial (δ/9) (by positivity)
  filter_upwards [(ceil_mul_top (a:=2) (by norm_num)).eventually hN,
    eventually_ge_atTop (N:ℝ), eventually_ge_atTop (1:ℝ)] with R hM hR hpos
  let M := ⌈2*R⌉₊
  change (((W.inside M).filter _).card:ℝ) ≤ (δ/9)*(M:ℝ)^2 at hM
  have hm : (1+P.η)*R ≤ M := (mul_le_mul_of_nonneg_right (by linarith [P.ηle] : 1+P.η ≤ 2) (by linarith)).trans (Nat.le_ceil _)
  have hu : (M:ℝ) ≤ 3*R := by have h := Nat.ceil_lt_add_one (show 0 ≤ 2*R by linarith); dsimp [M]; linarith
  have hs : W.bad P R ⊆ (W.inside M).filter (W.DeepBad P.ε N) := by
    intro e he; obtain ⟨hr,hf⟩ := (W.mem_bad P).mp he
    exact Finset.mem_filter.mpr ⟨(W.mem_inside _ _).mpr (hr.trans hm),R,hR,hf⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (hM.trans ?_)
  have hu' := sq_le_sq' ((by nlinarith [Nat.cast_nonneg (α:=ℝ) M]) : -(3*R) ≤ (M:ℝ)) hu
  nlinarith only [mul_le_mul_of_nonneg_left hu' (le_of_lt hδ)]

lemma local_bad (T : W.Tails P.ε) (l : L) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ((W.spoiled P R l).card:ℝ) ≤ δ*R := by
  obtain ⟨e,hl,hleaf⟩ := T.leaf l
  obtain ⟨N,hN⟩ := hleaf (δ/4) (by positivity)
  filter_upwards [(ceil_mul_top (a:=3) (by norm_num)).eventually hN, eventually_ge_atTop (N:ℝ),
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop ‖W.pos e‖] with R hM hR hpos he
  let M := ⌈3*R⌉₊
  let S := (Finset.Icc (-(M:ℤ)) (M:ℤ)).filter (fun k => W.DeepBad P.ε N (W.clock l e k))
  change (S.card:ℝ) ≤ (δ/4)*M at hM
  have hu : (M:ℝ) ≤ 4*R := by have h := Nat.ceil_lt_add_one (show 0 ≤ 3*R by linarith); dsimp [M]; linarith
  have hc : (W.spoiled P R l).card ≤ S.card := by
    apply Finset.card_le_card_of_surjOn (W.clock l e); intro f hf
    obtain ⟨hf,hf'⟩ := (W.mem_spoiled P).mp hf
    obtain ⟨hf₁,hf₂⟩ := (W.mem_bad P).mp hf
    obtain ⟨k,hk⟩ := W.clock_surj hl hf'
    have hk' := W.clock_spread hl k
    rw [hk] at hk'
    have hk'' : |(k:ℝ)| ≤ 3*R := by
      nlinarith only [hk', norm_sub_le (W.pos f) (W.pos e), he,hf₁,hpos,
        mul_le_mul_of_nonneg_right P.ηle (show 0 ≤ R by linarith)]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hk''.trans (Nat.le_ceil _))
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,R,hR,hk ▸ hf₂⟩,hk⟩
    · exact_mod_cast h₁
    · exact_mod_cast h₂
  refine (Nat.cast_le.mpr hc).trans (hM.trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hu hδ.le]

lemma eventually_catalog (T : W.Tails P.ε) (l : L) : ∀ᶠ R : ℝ in atTop, l ∈ W.catalog P.σ R := by
  obtain ⟨e,hl⟩ := W.active l
  filter_upwards [W.good_eventually P T e,eventually_ge_atTop (2/P.σ),
    eventually_ge_atTop (2*‖W.pos e‖)] with R hgood hR he
  have hm := (div_le_iff₀ P.σpos).mp hR
  have hpos : 0 ≤ R := by nlinarith only [he,norm_nonneg (W.pos e)]
  apply (W.mem_catalog (show 0 < P.σ*R by linarith)).mpr
  apply W.rich_of_clock hpos P.σle P.room (by linarith only [hm]) hl hgood (P.max_speed l) (t:=0)
  · simp; positivity
  · simp; nlinarith only [mul_le_mul_of_nonneg_right P.ηle hpos,he,hpos]

/-- Annular finite-generation telescope produced **without any hypotheses on
    the polygonal arcs** between retained marks. Pair uniqueness of true
    incidence is used only in `Telescope.propagate`, after this construction. -/
theorem has_telescope (T : W.Tails P.ε) : Nonempty (Telescope (fun l e => l ∈ W.rows e)) := by
  classical
  let q := 1+P.η
  have hq : 1 < q := by dsimp [q]; linarith [P.ηpos]
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hq
  have hcrit := (hpow.eventually (W.global_bad P T (δ:=P.σ^2/128) (by positivity [P.σpos]))).and
    (hpow.eventually_ge_atTop (16/P.σ))
  obtain ⟨j0,h0⟩ := hcrit.exists_forall_of_atTop
  let r := fun j : ℕ => q^(j+j0)
  have hr (j) : 0 < r j := pow_pos (by linarith) _
  have hstep (j) : r (j+1) = q*r j := by simp [r,Nat.add_right_comm,pow_succ,mul_comm]
  have hbig (j) : 16 ≤ P.σ*r j := by
    have h := (div_le_iff₀ P.σpos).mp ((h0 (j+j0) (by omega)).2); simpa [r,mul_comm] using h
  have hrt : Tendsto r atTop atTop := hpow.comp (tendsto_add_atTop_nat j0)
  refine ⟨{ catalog := fun j => W.catalog P.σ (r j),
            exception := fun j => W.exception P (r j), budget := fun j => ⌊P.σ*r j/8⌋₊,
            window := fun j l => W.window P (r j) l,
            small := ?_, rich := ?_, on_line := ?_, old_pair := ?_, covers := ?_ }⟩
  · intro j; rw [hstep]
    exact W.small_exception P (hr j) (by have h := (h0 (j+j0) (by omega)).1; dsimp [r]; linarith only [h])
  · intro j l hmem he; rw [hstep] at hmem; exact W.rich_window P (hr j) (hbig j) hmem he
  · intro j l e he; exact ((W.mem_window P).mp he).2.1
  · intro j l e he
    obtain ⟨hnear,_,hgood⟩ := (W.mem_window P).mp he
    exact W.old_partners P (hr j).le (by linarith [hbig j]) hnear hgood l
  · intro l
    have ha := (hrt.comp (tendsto_add_atTop_nat 1)).eventually (W.eventually_catalog P T l)
    have hb := hrt.eventually (W.local_bad P T l (δ:=P.σ/4) (by positivity [P.σpos]))
    obtain ⟨j,hj₁,hj₂⟩ := (ha.and hb).exists
    exact ⟨j,hj₁,fun he => (not_lt_of_ge (by linarith only [hj₂] : ((W.spoiled P (r j) l).card:ℝ) ≤ P.σ*r j/4)) (((W.mem_exception P).mp he).2)⟩

theorem seed_field {K : Type*} [Field K] (C : Chart (fun l e => l ∈ W.rows e) K) (T : W.Tails P.ε) :
    ∃ A : Finset K, ∀ l, C.Over (Subfield.closure (A : Set K)) l := by
  obtain ⟨tel⟩ := W.has_telescope P T
  obtain ⟨A,_,hA⟩ := C.seed_field tel
  exact ⟨A,hA⟩

end Web
end
end Erdos101.Seed.Ordinal
