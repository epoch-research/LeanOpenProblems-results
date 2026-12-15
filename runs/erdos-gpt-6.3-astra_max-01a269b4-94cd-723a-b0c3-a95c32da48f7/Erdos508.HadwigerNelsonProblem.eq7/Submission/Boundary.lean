import FormalConjecturesUtil

/-! # Sequential testing on a compact set by its extreme points

A version of the Rainwater–Simons argument. Functions can be convex and need not be
linear. No metrizability or separability of the compact set is required. -/

namespace Erdos508.Boundary
open Set Filter Topology
noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable {K : Set E}

/-- The segment inequality; only demanded when all three points belong to `K`. -/
def Seg (K : Set E) (f : E → ℝ) :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a+b = 1 →
    a • x + b • y ∈ K → f (a • x + b • y) ≤ a * f x + b * f y

lemma extremal_max [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (hK : IsCompact K) (ne : K.Nonempty) {f : E → ℝ}
    (hc : ContinuousOn f K) (hs : Seg K f) :
    ∃ x ∈ extremePoints ℝ K, ∀ y ∈ K, f y ≤ f x := by
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn ne hc
  let T := {x ∈ K | f z ≤ f x}
  have ht : IsExtreme ℝ K T := by
    refine ⟨fun x h => h.1, ?_⟩
    rintro x hx y hy w hw ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨hx, ?_⟩
    by_contra! lt
    have e := hs x hx y hy a b ha hb hab hw.1
    linarith [hw.2, mul_lt_mul_of_pos_left lt ha,
      mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hmax y hy) hb.le,
      congrArg (· * f z) hab]
  have c : IsCompact T := hK.of_isClosed_subset
    (hK.isClosed.isClosed_le continuousOn_const hc) ht.1
  obtain ⟨x,hx⟩ := c.extremePoints_nonempty ⟨z,hz,le_rfl⟩
  exact ⟨x,ht.extremePoints_subset_extremePoints hx,
    fun y hy => le_trans (isMaxOn_iff.mp hmax y hy) hx.1.2⟩

variable {p : E} {δ B : ℝ} {N : E → ℕ}

def w (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma wpos (n : ℕ) : 0 < w n := by unfold w; positivity
lemma wstep (n : ℕ) : w (n+1) = w n / 2 := by unfold w; rw [pow_succ]; ring

/-- An admissible weighted summand. -/
structure Good (K : Set E) (p : E) (δ B : ℝ) (N : E → ℕ) (n : ℕ) (g : E → ℝ) : Prop where
  cont : ContinuousOn g K
  seg : Seg K g
  bd : ∀ x ∈ K, ‖g x‖ ≤ w n * B
  high : w n * δ ≤ g p
  low : ∀ x ∈ extremePoints ℝ K, N x ≤ n → g x ≤ w n * δ / 4

lemma mix {n : ℕ} {f g : E → ℝ}
    (a : Good K p δ B N n f) (b : Good K p δ B N (n+1) g) :
    Good K p δ B N n (fun x => (2/3:ℝ) * (f x + g x)) := by
  refine ⟨continuousOn_const.mul (a.cont.add b.cont),?_,?_,?_,?_⟩
  · intro x hx y hy r s hr hs h h'
    linarith [a.seg x hx y hy r s hr hs h h',b.seg x hx y hy r s hr hs h h']
  · intro x hx
    have e := b.bd x hx
    rw [wstep] at e
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2/3)]
    linarith [a.bd x hx,norm_add_le (f x) (g x)]
  · have e := b.high
    rw [wstep] at e
    linarith [a.high]
  · intro x hx h
    have e := b.low x hx (Nat.le_succ_of_le h)
    rw [wstep] at e
    linarith [a.low x hx h]

def supK (K : Set E) (f : E → ℝ) := sSup (f '' K)

omit [AddCommGroup E] [Module ℝ E] in
lemma le_supK (hK : IsCompact K) {f : E → ℝ} (hc : ContinuousOn f K) {x} (hx : x ∈ K) :
    f x ≤ supK K f := le_csSup (hK.bddAbove_image hc) ⟨x,hx,rfl⟩

omit [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] in
lemma supK_le (ne : K.Nonempty) {f : E → ℝ} {c : ℝ} (h : ∀ x ∈ K, f x ≤ c) :
    supK K f ≤ c := by
  apply csSup_le (ne.image f)
  rintro _ ⟨x,hx,rfl⟩
  exact h x hx

/-- Choose a nearly minimizing summand against a given partial sum `s`. -/
lemma select (hK : IsCompact K) (hp : p ∈ K) (hd : 0 < δ)
    (avail : ∀ n, ∃ g, Good K p δ B N n g) (n : ℕ) (s : E → ℝ)
    (hc : ContinuousOn s K) :
    ∃ g, Good K p δ B N n g ∧ ∀ f, Good K p δ B N n f →
      supK K (s + g) ≤ supK K (s + f) + (w n)^2 * δ / 12 := by
  let A := {v | ∃ g, Good K p δ B N n g ∧ supK K (s + g) = v}
  have low : BddBelow A := by
    refine ⟨s p + w n * δ, ?_⟩
    rintro _ ⟨g,hg,rfl⟩
    exact le_trans (add_le_add_right hg.high _) (le_supK hK (hc.add hg.cont) hp)
  have ne : A.Nonempty := by
    obtain ⟨g,hg⟩ := avail n
    exact ⟨_,g,hg,rfl⟩
  have b : sInf A < sInf A + (w n)^2 * δ / 12 := by
    have := wpos n
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨v,⟨g,hg,eq⟩,e⟩ := exists_lt_of_csInf_lt ne b
  refine ⟨g,hg,fun f hf => ?_⟩
  have e' := csInf_le low (show supK K (s + f) ∈ A from ⟨f,hf,rfl⟩)
  linarith

lemma build (hK : IsCompact K) (hp : p ∈ K) (hd : 0 < δ)
    (avail : ∀ n, ∃ g, Good K p δ B N n g) :
    ∃ (s g : ℕ → E → ℝ), s 0 = 0 ∧ (∀ n, s (n+1) = s n + g n) ∧
      (∀ n, Good K p δ B N n (g n)) ∧ (∀ n, ContinuousOn (s n) K) ∧
      ∀ n, w n * δ / 2 < supK K (s (n+1)) - supK K (s n) := by
  choose! a ha ax using select hK hp hd avail
  let s : ℕ → E → ℝ := Nat.rec 0 fun n r => r + a n r
  let g : ℕ → E → ℝ := fun n => a n (s n)
  have step (n : ℕ) : s (n+1) = s n + g n := rfl
  have cs (n) : ContinuousOn (s n) K := by
    induction n with
    | zero => exact continuousOn_const
    | succ n ih => exact ih.add (ha n _ ih).cont
  have hg (n) : Good K p δ B N n (g n) := ha n _ (cs n)
  refine ⟨s,g,rfl,step,hg,cs,fun n => ?_⟩
  let m (k : ℕ) := supK K (s k)
  have est (k) : (w k + w k ^ 2) * δ / 2 ≤ m (k+1) - m k := by
    induction k with
    | zero =>
      have h := (hg 0).high
      have u : s (0+1) p ≤ m (0+1) := le_supK hK (cs (0+1)) hp
      have l : m 0 ≤ 0 := supK_le ⟨p,hp⟩ fun _ _ => le_rfl
      rw [step 0,Pi.add_apply, show s 0 p = 0 from rfl] at u
      simp only [w,pow_zero,one_pow] at h ⊢
      rw [show (1 + 1) * δ / 2 = 1 * δ by ring]
      rw [zero_add] at u
      exact le_sub_iff_add_le.mpr ((add_le_add (h.trans u) l).trans (add_zero _).le)
    | succ k ih =>
      let y := fun x => (2/3:ℝ) * (g k x + g (k+1) x)
      have hy : m (k+1) ≤ supK K (s k + y) + w k ^ 2 * δ / 12 :=
        ax k _ (cs k) _ (mix (hg k) (hg (k+1)))
      have hu : supK K (s k + y) ≤ (m k + 2 * m (k+1+1)) / 3 := by
        apply supK_le ⟨p,hp⟩
        intro x hx
        have h1 : s k x ≤ m k := le_supK hK (cs k) hx
        have h2 : s (k+1+1) x ≤ m (k+1+1) := le_supK hK (cs (k+1+1)) hx
        rw [step (k+1),step k,Pi.add_apply,Pi.add_apply] at h2
        rw [Pi.add_apply]
        unfold y
        linarith
      rw [wstep k]
      linarith
  have a := wpos n
  change _ < m (n+1) - m n
  linarith [est n,show 0 < w n ^ 2 * δ by positivity]

variable [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

lemma impossible (hK : IsCompact K) (hp : p ∈ K) (hd : 0 < δ)
    (avail : ∀ n, ∃ g, Good K p δ B N n g) : False := by
  obtain ⟨s,g,hz,hs,hg,hc,hm⟩ := build hK hp hd avail
  let f (x : E) := ∑' n, g n x
  have lim : TendstoUniformlyOn s f atTop K := by
    refine (tendstoUniformlyOn_tsum_nat
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right B)
        (fun n => (hg n).bd)).congr (Eventually.of_forall fun n x _ => ?_)
    induction n with
    | zero => simp [hz]
    | succ n ih => simp only [hs n,Pi.add_apply,Finset.sum_range_succ]; exact congrArg (· + _) ih
  have sf : Seg K f := by
    intro x hx y hy a b ha hb e h
    refine le_of_tendsto_of_tendsto (lim.tendsto_at h)
      (((lim.tendsto_at hx).const_mul a).add ((lim.tendsto_at hy).const_mul b))
      (Eventually.of_forall fun n => ?_)
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      simp only [hs n,Pi.add_apply]
      linarith [(hg n).seg x hx y hy a b ha hb e h]
  have cf : ContinuousOn f K := lim.continuousOn (Eventually.of_forall hc).frequently
  obtain ⟨x,hx,max⟩ := extremal_max hK ⟨p,hp⟩ cf sf
  let d (n : ℕ) := supK K (s n) - s n x
  have inc (n) (hn : N x ≤ n) : d n < d (n+1) := by
    have low := (hg n).low x hx hn
    have := wpos n
    have h := hm n
    unfold d
    rw [hs n,Pi.add_apply]
    rw [hs n] at h
    linarith [mul_pos this hd]
  let m := N x + 1
  have dm : 0 < d m := lt_of_le_of_lt
    (sub_nonneg.mpr (le_supK hK (hc _) hx.1)) (inc _ le_rfl)
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop m).and
    (Metric.tendstoUniformlyOn_iff.mp lim (d m / 3) (by positivity))).exists
  have dn : d m ≤ d n := by
    clear hn'
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact ih.trans (inc n (le_trans (Nat.le_succ _) h)).le
  have up : supK K (s n) ≤ f x + d m / 3 := by
    apply supK_le ⟨p,hp⟩
    intro y hy
    have h := hn' y hy
    rw [Real.dist_eq,abs_lt] at h
    linarith [max y hy]
  have h := hn' x hx.1
  rw [Real.dist_eq,abs_lt] at h
  change d m ≤ supK K (s n) - s n x at dn
  linarith

/-- A bounded nonnegative sequence of convex functions on a compact set tends to
zero whenever it does so on all extreme points. -/
theorem tendsto_zero (hK : IsCompact K) (hp : p ∈ K)
    (f : ℕ → E → ℝ) (cont : ∀ n, ContinuousOn (f n) K)
    (seg : ∀ n, Seg K (f n)) (bd : ∀ n, ∀ x ∈ K, f n x ∈ Icc 0 B)
    (ext : ∀ x ∈ extremePoints ℝ K, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => f n p) atTop (𝓝 0) := by
  by_contra h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨d,hd,fail⟩ := h
  have ev (x) (hx : x ∈ extremePoints ℝ K) :
      ∃ m, ∀ k ≥ m, f k x < d/4 := eventually_atTop.mp
        ((ext x hx).eventually (gt_mem_nhds (by positivity)))
  choose! N hn using ev
  apply impossible (N := N) (B := B) hK hp hd
  intro n
  obtain ⟨k,hk,high⟩ := ((eventually_ge_atTop n).and_frequently fail).exists
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (bd k p hp).1] at high
  refine ⟨fun x => w n * f k x, continuousOn_const.mul (cont k),?_,?_,?_,?_⟩
  · intro x hx y hy a b ha hb e v
    linarith [mul_le_mul_of_nonneg_left (seg k x hx y hy a b ha hb e v) (wpos n).le]
  · intro x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wpos n).le (bd k x hx).1)]
    exact mul_le_mul_of_nonneg_left (bd k x hx).2 (wpos n).le
  · exact mul_le_mul_of_nonneg_left high (wpos n).le
  · intro x hx hxn
    linarith [mul_lt_mul_of_pos_left (hn x hx k (hxn.trans hk)) (wpos n)]

end
end Erdos508.Boundary
