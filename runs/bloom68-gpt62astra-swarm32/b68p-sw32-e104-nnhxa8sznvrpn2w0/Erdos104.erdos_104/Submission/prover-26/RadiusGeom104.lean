import Submission.ShadowClock104
import Submission.ShellCharge104

/-! Deterministic geometry for stationary rank paths: from an approximately closest
point and a crossing of two regular paths with transverse linear drifts, one obtains a
uniformly closer point of the second path. Coordinates are in the *rank plane*. -/
namespace Erdos104.RadiusGeom

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def dot (x y : Plane) : ℝ := x 0 * y 0 + x 1 * y 1
noncomputable def wedge (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

lemma norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x

lemma dot_sq_add_wedge_sq (x y : Plane) :
    dot x y ^ 2 + wedge x y ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_sq, norm_sq]
  unfold dot wedge; ring

lemma abs_dot_le (x u : Plane) (hu : ‖u‖ = 1) : |dot x u| ≤ ‖x‖ := by
  have h := dot_sq_add_wedge_sq x u
  rw [hu] at h
  nlinarith [sq_abs (dot x u), sq_nonneg (wedge x u), norm_nonneg x, abs_nonneg (dot x u)]

lemma abs_wedge_le (x u : Plane) (hu : ‖u‖ = 1) : |wedge x u| ≤ ‖x‖ := by
  have h := dot_sq_add_wedge_sq x u
  rw [hu] at h
  nlinarith [sq_abs (wedge x u), sq_nonneg (dot x u), norm_nonneg x, abs_nonneg (wedge x u)]

noncomputable def foot (x u : Plane) : Plane := x + (-dot x u) • u

lemma norm_foot (x u : Plane) (hu : ‖u‖ = 1) : ‖foot x u‖ = |wedge x u| := by
  have h := (norm_sq u).symm
  rw [hu, one_pow] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [norm_sq, sq_abs]
  dsimp [foot, dot, wedge, PiLp.smul_apply, PiLp.add_apply]
  linear_combination ((x 0*u 0+x 1*u 1)^2 - ((x 0)^2+(x 1)^2)) * h

lemma wedge_split (x u v : Plane) (hu : ‖u‖ = 1) :
    wedge x v = dot x u * wedge u v + wedge x u * dot u v := by
  have h := norm_sq u
  rw [hu, one_pow] at h
  unfold dot wedge
  linear_combination (x 0 * v 1 - x 1 * v 0) * h

lemma abs_wedge_le_of_angle {x u v : Plane} {a : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : |dot u v| ≤ a) : |wedge x v| ≤ |dot x u| + ‖x‖ * a := by
  calc
    |wedge x v| ≤ |dot x u| * |wedge u v| + |wedge x u| * |dot u v| := by
        rw [wedge_split x u v hu, ← abs_mul, ← abs_mul]; exact abs_add_le ..
    _ ≤ |dot x u| * 1 + ‖x‖ * a := add_le_add
      (mul_le_mul_of_nonneg_left (hu ▸ abs_wedge_le u v hv) (abs_nonneg _))
      (mul_le_mul (abs_wedge_le x u hu) huv (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

lemma abs_wedge_translate_le (x q v : Plane) (hv : ‖v‖ = 1) :
    |wedge q v| ≤ ‖q - x‖ + |wedge x v| := by
  have h : wedge q v = wedge (q-x) v + wedge x v := by unfold wedge; simp; ring
  rw [h]
  exact (abs_add_le ..).trans (add_le_add (abs_wedge_le (q-x) v hv) le_rfl)

/-- Geometry of a shell, in relative error units. -/
structure Budget (a : ℝ) where
  γ : ℝ
  β : ℝ
  τ : ℝ
  θ : ℝ
  γpos : 0 < γ
  γle : γ ≤ 1/2
  βpos : 0 ≤ β
  τpos : 0 < τ
  τle : τ ≤ 1
  θpos : 0 < θ
  θlt : θ < 1
  pyth : (1+γ)^2 ≤ (1-γ)^2 + β^2
  gap : β + (1+γ)*a + τ + γ ≤ θ

noncomputable def budget {a : ℝ} (ha : 0 ≤ a) (hlt : a < 1) : Budget a := by
  let s := (1-a)/16
  have hs : 0 < s := by dsimp [s]; linarith
  have ht : s ≤ 1/16 := by dsimp [s]; linarith
  have hss : s^2 ≤ s := by nlinarith [mul_nonneg (sub_nonneg.mpr (show s ≤ 1 by linarith)) hs.le]
  refine ⟨s^2/4,s,s,(1+a)/2,by positivity, by nlinarith,hs.le,hs,by linarith,by positivity,by linarith,by ring_nf; rfl,?_⟩
  have : s^2*a ≤ s^2 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hlt.le)]
  have h : 16*s = 1-a := by dsimp [s]; ring
  nlinarith

variable {a : ℝ}

/-- If the drift line shadows a track outside `B r` and `x` is almost at its foot,
the tangential component of `x` is at most `β r`. -/
lemma abs_dot_of_near_foot (b : Budget a) {r : ℝ} {x u : Plane}
    (hr : 0 ≤ r) (hu : ‖u‖ = 1) (hx : ‖x‖ ≤ (1+b.γ)*r)
    (hfoot : r ≤ ‖foot x u‖ + b.γ*r) : |dot x u| ≤ b.β * r := by
  rw [norm_foot _ _ hu] at hfoot
  have h1 : (1-b.γ)*r ≤ |wedge x u| := by linarith
  have h2 := sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr (show b.γ ≤ 1 by linarith [b.γle])) hr) (abs_nonneg (wedge x u)) |>.mpr h1
  have h3 := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith [b.γpos] : 0 ≤ 1+b.γ) hr) |>.mpr hx
  have h4 := mul_le_mul_of_nonneg_right b.pyth (sq_nonneg r)
  have h5 := dot_sq_add_wedge_sq x u
  rw [hu] at h5
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg b.βpos hr)).mp
  rw [sq_abs] at h2 ⊢
  nlinarith

/-- On a transverse sibling reaching `q` close to the almost-minimizing point `x`,
the shadow of its own foot is already in the strictly smaller ball `B(θr)`. -/
theorem transverse_shadow (b : Budget a) {r : ℝ} {x q u v p : Plane}
    (hr : 0 ≤ r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : |dot u v| ≤ a)
    (hx : ‖x‖ ≤ (1+b.γ)*r) (hfoot : r ≤ ‖foot x u‖ + b.γ*r)
    (hq : ‖q-x‖ ≤ b.τ*r) (hp : ‖p - foot q v‖ ≤ b.γ*r) : ‖p‖ ≤ b.θ*r := by
  have ha := (abs_nonneg _).trans huv
  have H := abs_dot_of_near_foot b hr hu hx hfoot
  have h1 := abs_wedge_le_of_angle (x:=x) hu hv huv
  have h2 := abs_wedge_translate_le x q v hv
  have h3 := norm_sub_le_norm_sub_add_norm_sub p (foot q v) (0:Plane)
  simp only [sub_zero,norm_foot _ _ hv] at h3
  nlinarith [mul_le_mul_of_nonneg_right hx ha, mul_le_mul_of_nonneg_right b.gap hr]

lemma norm_foot_le (x u : Plane) (hu : ‖u‖ = 1) : ‖foot x u‖ ≤ ‖x‖ := by
  rw [norm_foot _ _ hu]; exact abs_wedge_le x u hu

lemma dot_foot (x u : Plane) (hu : ‖u‖ = 1) : dot (foot x u) u = 0 := by
  have h := norm_sq u
  rw [hu, one_pow] at h
  dsimp [foot, dot, PiLp.smul_apply, PiLp.add_apply]
  linear_combination (x 0 * u 0 + x 1 * u 1) * h

/-- A nearly straight segment from `x` to `z` forces the line's own foot to
have radius no larger than that of `z`, up to the tracking error. -/
lemma norm_foot_le_of_shadow (x u z : Plane) (t : ℝ) (hu : ‖u‖ = 1) :
    ‖foot x u‖ ≤ ‖z‖ + ‖z - (x + t • u)‖ := by
  have h : wedge (x+t•u) u = wedge x u := by unfold wedge; simp; ring
  have H := abs_wedge_translate_le z (x+t•u) u hu
  rw [h,norm_sub_rev] at H
  rw [norm_foot _ _ hu]
  linarith [abs_wedge_le z u hu]

lemma transverse_foot (b : Budget a) {r : ℝ} {x q u v p : Plane}
    (hr : 0 ≤ r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : |dot u v| ≤ a)
    (hx : ‖foot x u‖ ≤ (1+b.γ)*r) (hq : ‖q-foot x u‖ ≤ b.τ*r)
    (hp : ‖p-foot q v‖ ≤ b.γ*r) : ‖p‖ ≤ b.θ*r := by
  have ha := (abs_nonneg _).trans huv
  have h1 := abs_wedge_le_of_angle (x:=foot x u) hu hv huv
  rw [dot_foot _ _ hu,abs_zero,zero_add] at h1
  have h2 := abs_wedge_translate_le (foot x u) q v hv
  have h3 := norm_sub_le_norm_sub_add_norm_sub p (foot q v) (0:Plane)
  simp only [sub_zero,norm_foot _ _ hv] at h3
  nlinarith [mul_le_mul_of_nonneg_right hx ha, mul_le_mul_of_nonneg_right b.gap hr,
    mul_nonneg b.βpos hr]

/-! ## Finite shell of two-sided clocks

No probabilistic assumptions here. The position on the arc clock need *not* be
injective. We only need injectivity on its original marked vertices. The radius of a
component is its minimum on its entire clock; this works also when no mark is close
to the minimizing index. Each mark has its designated sibling times, not all clocks
that happen to pass through the same position. -/

structure Clocks (C : Type*) (a : ℝ) where
  X : C → ℤ → Plane
  unit : C → Plane
  is_unit : ∀ c, ‖unit c‖ = 1
  mark : C → ℤ → Prop
  mark_inj : ∀ c, Set.InjOn (X c) {t | mark c t}
  /-- Times of surviving siblings at a retained mark. -/
  sib : C → ℤ → Finset (C × ℤ)
  sib_pos : ∀ c t, mark c t → ∀ s ∈ sib c t, X s.1 s.2 = X c t
  transverse : ∀ c t, mark c t → ∀ s ∈ sib c t, |dot (unit c) (unit s.1)| ≤ a
  /-- All retained component-time incidences at one lattice point, at most 3. -/
  place : Plane → Finset (C × ℤ)
  mem_place : ∀ c t, mark c t → (c,t) ∈ place (X c t)
  place_card : ∀ x, (place x).card ≤ 3
  /-- An actual minimizing position along the clock (balls are finite lattice sets). -/
  minIndex : C → ℤ
  is_min : ∀ c k, ‖X c (minIndex c)‖ ≤ ‖X c k‖

namespace Clocks
variable {C : Type*} (G : Clocks C a)

noncomputable def radius (c : C) : ℝ := ‖G.X c (G.minIndex c)‖

def UnitSteps : Prop := ∀ c t, ‖G.X c (t+1)-G.X c t‖ ≤ 1

lemma step_sum (hstep : G.UnitSteps) (c : C) (t : ℤ) (n : ℕ) : ‖G.X c (t + n)-G.X c t‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := norm_sub_le_norm_sub_add_norm_sub (G.X c (t+n+1)) (G.X c (t+n)) (G.X c t)
    rw [Nat.cast_succ, ← add_assoc, Nat.cast_succ]
    linarith [hstep c (t+n)]

/-- Single-time, two-sided signed clocks satisfying the linear tracking and
frequency estimates at one fixed scale; `w0` is a lower bound on the drift. -/
def Regular (c : C) (k : ℤ) (w0 η e L : ℝ) : Prop :=
  ∃ d freq, w0 ≤ d ∧ d ≤ 1 ∧ η ≤ freq ∧
    ShadowClock104.Tracks (G.X c) k (G.unit c) d e L ∧
    ShadowClock104.SignedFrequency (G.mark c) k freq e L

/-- Each candidate mark lies in the specified large ball, and all sibling component
radii are strictly earlier by the fixed factor `θ`. -/
def Precedes (b : Budget a) (R : ℝ) (c : C) (t : ℤ) : Prop :=
  G.mark c t ∧ ‖G.X c t‖ ≤ 4*R ∧ ∀ s ∈ G.sib c t, G.radius s.1 ≤ b.θ*G.radius c

/-- Dimensionless inequalities used by the clock + transverse-projection argument.
The three error inequalities are made true at every large `R` with fixed small `e`
and fixed start radius `L`. -/
structure Scale (b : Budget a) (w0 η e L R : ℝ) (K : ℕ) : Prop where
  wpos : 0 < w0
  ηpos : 0 ≤ η
  ηle : η ≤ 1
  epos : 0 ≤ e
  large : 1 ≤ R
  start : L ≤ R
  many : 2*(K:ℝ) ≤ (η/2)*((b.τ/2)*R)
  len_le : (K:ℝ) ≤ R
  largeWindow : 2 ≤ (b.τ/2)*R
  /-- Tracking to the foot of a sibling line and back to the original minimizer. -/
  projected : e*(4*R/w0 + 1 + L)+1 ≤ b.γ*R
  minClose : e*(R+L) ≤ b.γ*R
  rich : e*(4/w0+4) ≤ η*(b.τ/2)/4

/-- From a regular time `k` within the first `K` ticks after the minimizer we can
list at least `2K` distinct *actual* candidate times. A candidate fails the radial test
only when some designated sibling at its position is itself irregular. -/
theorem candidates (hstep : G.UnitSteps) (b : Budget a) {w0 η e L R : ℝ} {K : ℕ}
    (sc : Scale b w0 η e L R K) {c : C} (hlow : R ≤ G.radius c) (hhigh : G.radius c ≤ 2*R)
    {n : ℕ} (hn : n ≤ K) (hk : G.Regular c (G.minIndex c+n) w0 η e L) :
    ∃ T : Finset ℤ, 2*K ≤ T.card ∧ ∀ t ∈ T, G.mark c t ∧ ‖G.X c t‖ ≤ 4*R ∧
      ((∀ s ∈ G.sib c t, G.Regular s.1 s.2 w0 η e L) → G.Precedes b R c t) := by
  classical
  let k := G.minIndex c+n
  let x := G.X c k
  let u := G.unit c
  let r := G.radius c
  obtain ⟨d,fr,hwd,hd,hη,htrack,hfreq⟩ := hk
  have hR : 0 ≤ R := by linarith [sc.large]
  have hnr : (n:ℝ) ≤ R := (Nat.cast_le.mpr hn).trans sc.len_le
  have hxn : ‖x‖ ≤ r+n := by
    have H := norm_sub_le_norm_sub_add_norm_sub x (G.X c (G.minIndex c)) (0:Plane)
    simp only [sub_zero] at H
    have H' : ‖x-G.X c (G.minIndex c)‖ ≤ n := G.step_sum hstep c (G.minIndex c) n
    change ‖x‖ ≤ ‖G.X c (G.minIndex c)‖ + (n:ℝ)
    linarith
  have hx : ‖x‖ ≤ 3*R := by linarith
  have hu : ‖u‖ = 1 := G.is_unit c
  have htu : |-dot x u| ≤ 4*R := by rw [abs_neg]; linarith [abs_dot_le x u hu]
  obtain ⟨_,_,_,T,hT,hTm⟩ := ShadowClock104.exists_shadow_and_many_marks htrack hfreq hu sc.wpos hwd hd
    htu sc.epos sc.ηpos sc.ηle hη sc.large sc.start (show b.τ/2 ≤ 1 by linarith [b.τle]) sc.largeWindow sc.rich
  have hfoot : ‖foot x u‖ ≤ (1+b.γ)*r := by
    have H := htrack (-(n:ℤ))
    have Heq : G.minIndex c + (n:ℤ) + -n = G.minIndex c := by abel
    simp only [Heq,Int.cast_neg,Int.cast_natCast,abs_neg,Nat.abs_cast] at H
    have H' := norm_foot_le_of_shadow x u (G.X c (G.minIndex c)) (-(n:ℝ)*d) hu
    have ht' : e*((n:ℝ)+L) ≤ b.γ*R := (mul_le_mul_of_nonneg_left (by linarith) sc.epos).trans sc.minClose
    change ‖G.X c (G.minIndex c)-(x+(-(n:ℝ)*d)•u)‖ ≤ e*((n:ℝ)+L) at H
    change ‖foot x u‖ ≤ (1+b.γ)*G.radius c
    linarith only [H',H,ht',mul_le_mul_of_nonneg_left hlow b.γpos.le,
      show ‖G.X c (G.minIndex c)‖ = G.radius c from rfl]
  refine ⟨T,?_,?_⟩
  · exact_mod_cast sc.many.trans hT
  · intro t ht
    obtain ⟨hm,_,hp,_⟩ := hTm t ht
    change ‖G.X c t-foot x u‖ ≤ b.τ/2*R+1 at hp
    have hq : ‖G.X c t-foot x u‖ ≤ b.τ*R := by linarith [sc.largeWindow]
    have hqR : ‖G.X c t‖ ≤ 4*R := by
      have H := norm_sub_le_norm_sub_add_norm_sub (G.X c t) (foot x u) (0:Plane)
      simp only [sub_zero] at H
      linarith [mul_le_mul_of_nonneg_right b.τle hR,norm_foot_le x u hu]
    refine ⟨hm,hqR,fun H => ⟨hm,hqR,?_⟩⟩
    intro s hs
    have hv := G.is_unit s.1
    obtain ⟨ds,_,hwd',hd',_,hsTr,_⟩ := H s hs
    have hloc := G.sib_pos c t hm s hs
    have htv : |-(dot (G.X s.1 s.2) (G.unit s.1))| ≤ 4*R := by
      rw [abs_neg,hloc]; exact (abs_dot_le _ _ hv).trans hqR
    obtain ⟨j,hj⟩ := ShadowClock104.exists_shadow hsTr hv sc.wpos hwd' hd' sc.epos htv
    change ‖G.X s.1 (s.2+j)-foot (G.X s.1 s.2) (G.unit s.1)‖ ≤ _ at hj
    rw [hloc] at hj
    apply (G.is_min s.1 (s.2+j)).trans
    apply transverse_foot b (hR.trans hlow) hu hv (G.transverse c t hm s hs) hfoot
      (hq.trans (mul_le_mul_of_nonneg_left hlow b.τpos.le))
    exact hj.trans <| sc.projected.trans (mul_le_mul_of_nonneg_left hlow b.γpos.le)

/-- Deterministic shell bound. `D` is any set of deficient components in `[R,2R]`.
`B` contains every irregular arc time in the large ball; count arc times with
multiplicity even if their spatial interpolation retraces a lattice edge.
In particular a subquadratic bad-time count gives a sublinear shell defect count
at a fixed positive ratio `K/R`. No local uniform bound on jump lengths is used. -/
theorem shell_charge (hstep : G.UnitSteps) (b : Budget a) {w0 η e L R : ℝ} {K : ℕ}
    (sc : Scale b w0 η e L R K) (D : Finset C) (B : Finset (C × ℤ))
    (hshell : ∀ c ∈ D, R ≤ G.radius c ∧ G.radius c ≤ 2*R)
    (hdef : ∀ c ∈ D, ∀ F : Finset ℤ, (∀ t ∈ F, G.Precedes b R c t) → F.card < K)
    (hbad : ∀ c k, ‖G.X c k‖ ≤ 4*R → ¬ G.Regular c k w0 η e L → (c,k) ∈ B) :
    K * D.card ≤ 4 * B.card := by
  classical
  /- A bad token can be charged once by its own component and at most three more
  times by designated marks at the same lattice position. -/
  let Rel (c : C) (z : C × ℤ) : Prop := z.1 = c ∨ c ∈ (G.place (G.X z.1 z.2)).image Prod.fst
  apply ShellCharge104.charge_of_relation Rel
  · intro c hc
    let f := G.minIndex c
    have ⟨hR1,hR2⟩ := hshell c hc
    by_cases hg : ∃ n ∈ Finset.range K, G.Regular c (f+n) w0 η e L
    · obtain ⟨n,hn,hg⟩ := hg
      obtain ⟨T,hT,hTm⟩ := G.candidates hstep b sc hR1 hR2 (Finset.mem_range.mp hn).le hg
      let P := G.Precedes b R c
      have hfew : (T.filter P).card < K := hdef c hc _ (fun t ht => (Finset.mem_filter.mp ht).2)
      obtain ⟨A,hAT,hAc,hAf⟩ := ShellCharge104.exists_failed_witnesses hT hfew
      have hExists (t : ℤ) (ht : t ∈ A) : ∃ s ∈ G.sib c t, ¬ G.Regular s.1 s.2 w0 η e L := by
        by_contra! h
        exact hAf t ht ((hTm t (hAT ht)).2.2 h)
      let : Nonempty C := ⟨c⟩
      choose! w hw hwi using hExists
      have hloc (t : ℤ) (ht : t ∈ A) : G.X (w t).1 (w t).2 = G.X c t :=
        G.sib_pos c t (hTm t (hAT ht)).1 _ (hw t ht)
      rw [← hAc]
      apply Finset.card_le_card_of_injOn w
      · intro t ht
        have hh := hTm t (hAT ht)
        have hm : (w t) ∈ B := hbad _ _ ((hloc t ht) ▸ hh.2.1) (hwi t ht)
        refine Finset.mem_filter.mpr ⟨hm, Or.inr ?_⟩
        rw [hloc t ht]
        exact Finset.mem_image.mpr ⟨(c,t),G.mem_place c t hh.1,rfl⟩
      · intro t ht t' ht' heq
        apply G.mark_inj c (hTm t (hAT ht)).1 (hTm t' (hAT ht')).1
        rw [← hloc t ht,heq,hloc t' ht']
    · rw [← Finset.card_range K]
      apply Finset.card_le_card_of_injOn (fun n : ℕ => (c,f+(n:ℤ)))
      · intro n hn
        refine Finset.mem_filter.mpr ⟨hbad _ _ ?_ (fun h => hg ⟨n,hn,h⟩),Or.inl rfl⟩
        have hnr : (n:ℝ) ≤ R := (Nat.cast_le.mpr (Finset.mem_range.mp hn).le).trans sc.len_le
        have h := norm_sub_le_norm_sub_add_norm_sub (G.X c (f+n)) (G.X c f) (0:Plane)
        simp only [sub_zero] at h
        have hm : ‖G.X c f‖ ≤ 2*R := hR2
        linarith only [h, G.step_sum hstep c f n, hm, hnr, sc.large]
      · intro n _ n' _ heq
        simpa using congrArg Prod.snd heq
  · intro z _
    change (D.filter fun c => z.1 = c ∨ c ∈ _).card ≤ 4
    rw [Finset.filter_or]
    have hone : (D.filter fun c => z.1 = c).card ≤ 1 := by
      apply Finset.card_le_one_iff.mpr
      intro x y hx hy
      exact (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    have htwo : D.filter (fun c => c ∈ (G.place (G.X z.1 z.2)).image Prod.fst) ⊆
        (G.place (G.X z.1 z.2)).image Prod.fst := fun _ h => (Finset.mem_filter.mp h).2
    exact (Finset.card_union_le _ _).trans <| (Nat.add_le_add hone
      ((Finset.card_le_card htwo).trans (Finset.card_image_le.trans (G.place_card _)))).trans (by decide)

/-! ## Unbounded jumps: use the original mark clock, with no interpolation

Only the presence of one regular time spatially near the minimizing radius matters.
The radius is over *all* positions, while `mark c t` is a further retained subfamily.
On clocks with drift norms in `[v₀,V]` one may first divide all positions and radii
by `V`; after this change the speed parameter `d` is at most 1 even with arbitrarily
large individual jumps. -/

def NearRegular (c : C) (γ w0 η e L : ℝ) : Prop :=
  ∃ k, G.Regular c k w0 η e L ∧ ‖G.X c k‖ ≤ (1+γ)*G.radius c

lemma Regular.shadow {c : C} {k : ℤ} {w0 η e L R : ℝ} {b : Budget a} {K : ℕ}
    (hk : G.Regular c k w0 η e L) (sc : Scale b w0 η e L R K) (hx : ‖G.X c k‖ ≤ 4*R) :
    ∃ j : ℤ, ‖G.X c j-foot (G.X c k) (G.unit c)‖ ≤ b.γ*R := by
  rcases hk with ⟨d,_,hwd,hd,_,hT,_⟩
  have htu : |-dot (G.X c k) (G.unit c)| ≤ 4*R := by
    rw [abs_neg]; exact (abs_dot_le _ _ (G.is_unit c)).trans hx
  obtain ⟨j,hj⟩ := ShadowClock104.exists_shadow hT (G.is_unit c) sc.wpos hwd hd sc.epos htu
  exact ⟨k+j,hj.trans sc.projected⟩

/-- At a regular near-minimizing time on a mark clock with arbitrary jumps, without
any estimate of the *index* distance to a true minimizer, there are many distinct
candidate marks. Whenever its siblings are regular the candidate goes radially inward. -/
theorem mark_candidates (b : Budget a) {w0 η e L R : ℝ} {K : ℕ}
    (sc : Scale b w0 η e L R K) {c : C} (hlow : R ≤ G.radius c) (hhigh : G.radius c ≤ 2*R)
    (hreg : G.NearRegular c b.γ w0 η e L) :
    ∃ T : Finset ℤ, 2*K ≤ T.card ∧ ∀ t ∈ T, G.mark c t ∧ ‖G.X c t‖ ≤ 4*R ∧
      ((∀ s ∈ G.sib c t, G.Regular s.1 s.2 w0 η e L) → G.Precedes b R c t) := by
  classical
  obtain ⟨k,hk,hx⟩ := hreg
  have hr : 0 ≤ G.radius c := norm_nonneg _
  have hR : 0 ≤ R := by linarith [sc.large]
  have hxn : ‖G.X c k‖ ≤ 3*R := by
    linarith [mul_le_mul_of_nonneg_left hhigh (show 0 ≤ 1+b.γ by linarith [b.γpos]),
      mul_le_mul_of_nonneg_right b.γle hR]
  obtain ⟨i,hi⟩ := hk.shadow G sc (by linarith)
  have hfoot : G.radius c ≤ ‖foot (G.X c k) (G.unit c)‖ + b.γ*G.radius c := by
    have H := norm_sub_le_norm_sub_add_norm_sub (G.X c i) (foot (G.X c k) (G.unit c)) (0:Plane)
    simp only [sub_zero] at H
    have H' : G.radius c ≤ ‖G.X c i‖ := G.is_min c i
    linarith only [H,H',hi,mul_le_mul_of_nonneg_left hlow b.γpos.le]
  obtain ⟨d,fr,hwd,hd,hη,htrack,hfreq⟩ := hk
  obtain ⟨_,_,_,T,hT,hTm⟩ := ShadowClock104.exists_shadow_and_many_marks htrack hfreq
    (G.is_unit c) sc.wpos hwd hd (t:=0) (by simp; linarith) sc.epos sc.ηpos sc.ηle hη
    sc.large sc.start (show b.τ/2 ≤ 1 by linarith [b.τle]) sc.largeWindow sc.rich
  refine ⟨T,by exact_mod_cast sc.many.trans hT,?_⟩
  intro t ht
  obtain ⟨hm,_,hp,_⟩ := hTm t ht
  simp only [zero_smul, add_zero] at hp
  have hq : ‖G.X c t - G.X c k‖ ≤ b.τ*R := by linarith [sc.largeWindow]
  have hqR : ‖G.X c t‖ ≤ 4*R := by
    have H := norm_sub_le_norm_sub_add_norm_sub (G.X c t) (G.X c k) (0:Plane)
    simp only [sub_zero] at H
    linarith [mul_le_mul_of_nonneg_right b.τle hR]
  refine ⟨hm,hqR,fun H => ⟨hm,hqR,?_⟩⟩
  intro s hs
  have hloc := G.sib_pos c t hm s hs
  obtain ⟨j,hj⟩ := (H s hs).shadow G sc (hloc ▸ hqR)
  rw [hloc] at hj
  apply (G.is_min s.1 j).trans
  apply transverse_shadow b hr (G.is_unit c) (G.is_unit s.1) (G.transverse c t hm s hs)
    hx hfoot (hq.trans (mul_le_mul_of_nonneg_left hlow b.τpos.le))
    (hj.trans (mul_le_mul_of_nonneg_left hlow b.γpos.le))

/-- For original mark clocks, even with unbounded jumps, any near-regular but
deficient component charges `K` BAD mark tokens. At most three components can charge
the same token. Components with no near-regular time can be counted separately by
length-weighting the bad marks near the minimizing radius. -/
theorem mark_shell_charge (b : Budget a) {w0 η e L R : ℝ} {K : ℕ}
    (sc : Scale b w0 η e L R K) (D : Finset C) (B : Finset (C × ℤ))
    (hshell : ∀ c ∈ D, R ≤ G.radius c ∧ G.radius c ≤ 2*R)
    (hnear : ∀ c ∈ D, G.NearRegular c b.γ w0 η e L)
    (hdef : ∀ c ∈ D, ∀ F : Finset ℤ, (∀ t ∈ F, G.Precedes b R c t) → F.card < K)
    (hbad : ∀ c k, ‖G.X c k‖ ≤ 4*R → ¬ G.Regular c k w0 η e L → (c,k) ∈ B) :
    K * D.card ≤ 3 * B.card := by
  classical
  apply ShellCharge104.charge_of_relation (fun c z => c ∈ (G.place (G.X z.1 z.2)).image Prod.fst)
  · intro c hc
    obtain ⟨T,hT,hTm⟩ := G.mark_candidates b sc (hshell c hc).1 (hshell c hc).2 (hnear c hc)
    let P := G.Precedes b R c
    have hfew : (T.filter P).card < K := hdef c hc _ (fun t ht => (Finset.mem_filter.mp ht).2)
    obtain ⟨A,hAT,hAc,hAf⟩ := ShellCharge104.exists_failed_witnesses hT hfew
    have hExists (t : ℤ) (ht : t ∈ A) : ∃ s ∈ G.sib c t, ¬ G.Regular s.1 s.2 w0 η e L := by
      by_contra! h
      exact hAf t ht ((hTm t (hAT ht)).2.2 h)
    let : Nonempty C := ⟨c⟩
    choose! w hw hwi using hExists
    have hloc (t : ℤ) (ht : t ∈ A) : G.X (w t).1 (w t).2 = G.X c t :=
      G.sib_pos c t (hTm t (hAT ht)).1 _ (hw t ht)
    rw [← hAc]
    apply Finset.card_le_card_of_injOn w
    · intro t ht
      have hh := hTm t (hAT ht)
      have hm : (w t) ∈ B := hbad _ _ ((hloc t ht) ▸ hh.2.1) (hwi t ht)
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      rw [hloc t ht]
      exact Finset.mem_image.mpr ⟨(c,t),G.mem_place c t hh.1,rfl⟩
    · intro t ht t' ht' heq
      apply G.mark_inj c (hTm t (hAT ht)).1 (hTm t' (hAT ht')).1
      rw [← hloc t ht,heq,hloc t' ht']
  · intro z _
    have hsub : D.filter (fun c => c ∈ (G.place (G.X z.1 z.2)).image Prod.fst) ⊆
        (G.place (G.X z.1 z.2)).image Prod.fst := fun _ h => (Finset.mem_filter.mp h).2
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (G.place_card _))

open Filter
open scoped Topology Asymptotics

/-- The shell and error parameters can be chosen once; for every fixed startup
scale `L` and all sufficiently large radii, `K` is at least a fixed multiple of `R`.
This applies to arbitrary positive retained frequency and minimum speed. -/
theorem exists_scales (b : Budget a) {η w0 : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ e κ : ℝ, 0 < e ∧ 0 < κ ∧ ∀ L : ℝ, ∀ᶠ R : ℝ in atTop,
      ∃ K : ℕ, κ*R ≤ (K:ℝ) ∧ Scale b w0 η e L R K := by
  let δ := η*b.τ/8
  let A := 4/w0+4
  have hA : 0 < A := by dsimp [A]; positivity
  have hτ := b.τpos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    nlinarith [mul_le_mul hη' b.τle hτ.le zero_le_one]
  let e := min (b.γ/2) (η*(b.τ/2)/4) / A
  have he : 0 < e := by dsimp [e]; exact div_pos (lt_min (by linarith [b.γpos]) (by positivity)) hA
  have hmin : e*A = min (b.γ/2) (η*(b.τ/2)/4) := div_mul_cancel₀ _ hA.ne'
  have heq1 : e*A ≤ b.γ/2 := hmin.le.trans (min_le_left ..)
  have heq2 : e*A ≤ η*(b.τ/2)/4 := hmin.le.trans (min_le_right ..)
  refine ⟨e,δ/2,he,by positivity,?_⟩
  intro L
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop L,
    eventually_ge_atTop (2/δ),eventually_ge_atTop (4/b.τ), eventually_ge_atTop (2/b.γ)] with R hR hL hK hwin hdist
  have hR' : 0 ≤ R := by linarith
  have hDR := (div_le_iff₀ hδ).mp hK
  have hwR := (div_le_iff₀ hτ).mp hwin
  have hγR := (div_le_iff₀ b.γpos).mp hdist
  let K := ⌊δ*R⌋₊
  have hfloor : (K:ℝ) ≤ δ*R := Nat.floor_le (mul_nonneg hδ.le hR')
  have hfloor' : δ*R < (K:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨K,by linarith,⟨hw,hη.le,hη',he.le,hR,hL,?_,?_,by linarith,?_,?_,heq2⟩⟩
  · dsimp [δ] at hfloor; linarith
  · exact hfloor.trans (by simpa using mul_le_mul_of_nonneg_right hδ' hR')
  · have hsum : 4*R/w0+1+L ≤ A*R := by dsimp [A]; rw [add_mul]; linarith [show (4/w0)*R = 4*R/w0 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left hsum he.le,mul_le_mul_of_nonneg_right heq1 hR',hγR]
  · have hA' : 2 ≤ A := by dsimp [A]; linarith [show 0 ≤ 4/w0 by positivity]
    have hsum : R+L ≤ A*R := by linarith [mul_le_mul_of_nonneg_right hA' hR']
    nlinarith only [mul_le_mul_of_nonneg_left hsum he.le, mul_le_mul_of_nonneg_right heq1 hR',
      mul_nonneg b.γpos.le hR']

/-- Analytic handoff for the original-clock proof. The geometric shell and radial
threshold are uniform in the startup time `L`; the assumption states exactly the
smallness of bad mark-time counts and of paths entirely bad near the foot, with the
latter separately controlled by weighting the outgoing length. No choice of a common
`L` for all tolerances is needed. -/
theorem mark_shell_littleO (b : Budget a) {η w0 : ℝ} (hw : 0 < w0) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ e κ : ℝ, 0 < e ∧ 0 < κ ∧ ∀ (D : ℝ → Finset C),
      (∀ R c, c ∈ D R → R ≤ G.radius c ∧ G.radius c ≤ 2*R) →
      (∀ R c, c ∈ D R → ∀ F : Finset ℤ, (∀ t ∈ F, G.Precedes b R c t) → (F.card:ℝ) < κ*R) →
      (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ᶠ R : ℝ in atTop, ∃ (B : Finset (C × ℤ)) (Y : Finset C),
        (B.card:ℝ) ≤ ε*R^2 ∧ (Y.card:ℝ) ≤ ε*R ∧
        (∀ c k, ‖G.X c k‖ ≤ 4*R → ¬ G.Regular c k w0 η e L → (c,k) ∈ B) ∧
        (∀ c ∈ D R, c ∉ Y → G.NearRegular c b.γ w0 η e L)) →
      (fun R : ℝ => ((D R).card:ℝ)) =o[atTop] (fun R : ℝ => R) := by
  classical
  obtain ⟨e,κ,he,hκ,hs⟩ := exists_scales b hw hη hη'
  refine ⟨e,κ,he,hκ,?_⟩
  intro D hrad hdef hbad
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  let δ := min (ε/2) (ε*κ/6)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨L,hL⟩ := hbad δ hδ
  filter_upwards [hL,hs L,eventually_gt_atTop (0:ℝ)] with R hbadR hK hR
  obtain ⟨B,Y,hB,hY,hcnt,hreg⟩ := hbadR
  obtain ⟨K,hK,sc⟩ := hK
  have H := G.mark_shell_charge b sc (D R \ Y) B (fun c hc => hrad R c (Finset.mem_sdiff.mp hc).1)
    (fun c hc => hreg c (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2)
    (fun c hc F hF => Nat.cast_lt.mp <| (hdef R c (Finset.mem_sdiff.mp hc).1 F hF).trans_le hK) hcnt
  have H0 : (K:ℝ) * ((D R \ Y).card:ℝ) ≤ 3 * (B.card:ℝ) := by exact_mod_cast H
  have hK' := mul_le_mul_of_nonneg_right hK ((D R \ Y).card.cast_nonneg (α:=ℝ))
  have h1 : (κ*R) * ((D R \ Y).card:ℝ) ≤ (κ*R) * (ε*R/2) := by
    nlinarith only [hK',H0,hB,mul_le_mul_of_nonneg_right (show δ ≤ ε*κ/6 from min_le_right ..) (sq_nonneg R)]
  have h2 := (mul_le_mul_iff_right₀ (mul_pos hκ hR)).mp h1
  have h3 : (D R).card ≤ (D R \ Y).card + Y.card := calc
    _ ≤ ((D R \ Y) ∪ Y).card := Finset.card_le_card fun c hc => by
      by_cases h : c ∈ Y
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc,h⟩)
    _ ≤ _ := Finset.card_union_le ..
  have h4 : ((D R).card:ℝ) ≤ ((D R \ Y).card:ℝ) + (Y.card:ℝ) := by exact_mod_cast h3
  simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (D R).card : (0:ℝ) ≤ (D R).card),abs_of_pos hR]
  linarith only [h4,h2,hY,mul_le_mul_of_nonneg_right (show δ ≤ ε/2 from min_le_left ..) hR.le]

end Clocks
end Erdos104.RadiusGeom
