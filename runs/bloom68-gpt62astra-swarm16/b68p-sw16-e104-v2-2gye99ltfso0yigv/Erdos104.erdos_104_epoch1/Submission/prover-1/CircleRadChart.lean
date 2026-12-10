import Submission.RawRedrawDefs
import Submission.SignRadical
noncomputable section
open Filter Topology
namespace CircleRadChart
abbrev Branch := Bool × Bool
theorem card_branch : Fintype.card Branch = 4 := by decide
def coeff (b : CP) (a : RP) : ℂ := (disc b a)⁻¹ - 1 / 4
def sgn (t : Bool) : ℂ := if t then -1 else 1
def phase (t : Bool) : ℂ := if t then Complex.I else 1
def mag (z : ℂ) : ℝ := Real.sqrt (Complex.normSq z)
def rad (z : ℂ) : ℝ := (mag z + z.re) / 2
def rootRe (z : ℂ) : ℝ := Real.sqrt (rad z)
def root (z : ℂ) : ℂ := ⟨rootRe z, z.im / (2 * rootRe z)⟩
def turned (b : CP) (t : Bool) (a : RP) : ℂ := sgn t * coeff b a
def height (b : CP) (k : Branch) (a : RP) : ℂ :=
  (sgn k.2 * phase k.1) * root (turned b k.1 a)
def place (p v : CP) (h : ℂ) : CP :=
  (p.1 + v.1 / 2 - v.2 * h, p.2 + v.2 / 2 + v.1 * h)
def G (b : CP) (k : Branch) (a : RP) : CP := place (inc a) (b - inc a) (height b k a)
def Good (b : CP) (t : Bool) (a : RP) : Prop := disc b a ≠ 0 ∧ 0 < rad (turned b t a)
private lemma rad_zero : rad 0 = 0 := by simp [rad, mag]
private lemma root_sq {z : ℂ} (hp : 0 < rad z) : root z ^ 2 = z := by
  have hr : rootRe z ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hr2 : rootRe z ^ 2 = (mag z + z.re) / 2 := Real.sq_sqrt hp.le
  have hm : mag z ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [mag, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; ring
  have ha : 4 * rootRe z ^ 2 * (rootRe z ^ 2 - z.re) = z.im ^ 2 := by
    rw [hr2]; linear_combination hm
  rw [sq]
  apply Complex.ext
  · change rootRe z * rootRe z - z.im / (2 * rootRe z) * (z.im / (2 * rootRe z)) = z.re
    field_simp; nlinarith only [ha]
  · change rootRe z * (z.im / (2 * rootRe z)) + z.im / (2 * rootRe z) * rootRe z = z.im
    field_simp; ring
private lemma height_sq {b : CP} {k : Branch} {a : RP} (hp : 0 < rad (turned b k.1 a)) :
    height b k a ^ 2 = coeff b a := by
  rw [height, mul_pow, root_sq hp, turned]
  obtain ⟨t, s⟩ := k
  cases t <;> cases s <;> simp [sgn, phase, Complex.I_sq]
private lemma disc_mul {D h : ℂ} (hD : D ≠ 0) (hh : h ^ 2 = D⁻¹ - 1 / 4) :
    D * (1 / 4 + h ^ 2) = 1 := by rw [hh]; field_simp; ring
private lemma place_units {p b : CP} {h : ℂ} (hd : quad (b - p) ≠ 0)
    (hh : h ^ 2 = (quad (b - p))⁻¹ - 1 / 4) :
    quad (place p (b - p) h - p) = 1 ∧ quad (place p (b - p) h - b) = 1 := by
  have he := disc_mul hd hh
  simp only [quad, place, Prod.fst_sub, Prod.snd_sub] at he ⊢
  constructor <;> linear_combination he
theorem units_of_good {b : CP} {k : Branch} {a : RP} (ha : Good b k.1 a) :
    quad (G b k a - inc a) = 1 ∧ quad (G b k a - b) = 1 :=
  place_units ha.1 (height_sq ha.2)
private lemma decompose {u v x y : ℂ} (hD : u ^ 2 + v ^ 2 ≠ 0)
    (ha : x ^ 2 + y ^ 2 = 1) (hb : (x - u) ^ 2 + (y - v) ^ 2 = 1) :
    ∃ h : ℂ, h ^ 2 = (u ^ 2 + v ^ 2)⁻¹ - 1 / 4 ∧
      x = u / 2 - v * h ∧ y = v / 2 + u * h := by
  have hdot : u * x + v * y = (u ^ 2 + v ^ 2) / 2 := by linear_combination (ha - hb) / 2
  let h := (u * y - v * x) / (u ^ 2 + v ^ 2)
  have hx : x = u / 2 - v * h := by
    calc x = (u * (u * x + v * y) - v * (u * y - v * x)) / (u ^ 2 + v ^ 2) :=
              (eq_div_iff hD).2 (by ring)
         _ = _ := by rw [hdot]; dsimp [h]; field_simp
  have hy : y = v / 2 + u * h := by
    calc y = (v * (u * x + v * y) + u * (u * y - v * x)) / (u ^ 2 + v ^ 2) :=
              (eq_div_iff hD).2 (by ring)
         _ = _ := by rw [hdot]; dsimp [h]; field_simp
  refine ⟨h, ?_, hx, hy⟩
  have hsum : (h ^ 2 + 1 / 4) * (u ^ 2 + v ^ 2) = 1 := by
    calc _ = (u / 2 - v * h) ^ 2 + (v / 2 + u * h) ^ 2 := by ring
         _ = 1 := by rwa [← hx, ← hy]
  exact eq_sub_iff_add_eq.mpr (by simpa only [one_div] using (eq_div_iff hD).2 hsum)
private lemma height_exists {b q : CP} {a : RP} (hd : disc b a ≠ 0)
    (ha : quad (q - inc a) = 1) (hb : quad (q - b) = 1) :
    ∃ h : ℂ, h ^ 2 = coeff b a ∧ place (inc a) (b - inc a) h = q := by
  let p := inc a
  obtain ⟨h, hh, hx, hy⟩ := decompose (x := q.1 - p.1) (y := q.2 - p.2)
    (u := b.1 - p.1) (v := b.2 - p.2) hd ha (by simpa only [quad, Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using hb)
  exact ⟨h, hh, Prod.ext (by dsimp [place]; linear_combination -hx)
    (by dsimp [place]; linear_combination -hy)⟩
attribute [local fun_prop] analyticAt_fst analyticAt_snd
@[local fun_prop] private lemma analytic_ofReal (r : ℝ) : AnalyticAt ℝ ((↑) : ℝ → ℂ) r :=
  Complex.ofRealCLM.analyticAt r
@[local fun_prop] private lemma analytic_re (z : ℂ) : AnalyticAt ℝ Complex.re z :=
  Complex.reCLM.analyticAt z
@[local fun_prop] private lemma analytic_im (z : ℂ) : AnalyticAt ℝ Complex.im z :=
  Complex.imCLM.analyticAt z
@[local fun_prop] private lemma analytic_normSq (z : ℂ) : AnalyticAt ℝ Complex.normSq z := by
  change AnalyticAt ℝ (fun w : ℂ => w.re * w.re + w.im * w.im) z
  fun_prop
@[local fun_prop] private lemma analytic_sqrt {r : ℝ} (h : r ≠ 0) :
    AnalyticAt ℝ Real.sqrt r := (Real.contDiffAt_sqrt h).analyticAt
@[local fun_prop] private lemma analytic_disc (b : CP) (a : RP) : AnalyticAt ℝ (disc b) a := by
  unfold disc quad inc; dsimp; fun_prop
@[local fun_prop] private lemma analytic_turned {b : CP} {t : Bool} {a : RP} (hd : disc b a ≠ 0) :
    AnalyticAt ℝ (turned b t) a := by unfold turned coeff; fun_prop (disch := assumption)
@[local fun_prop] private lemma analytic_rad {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℝ rad z := by
  have hn := (Complex.normSq_pos.mpr hz).ne'
  unfold rad mag; fun_prop (disch := first | assumption | norm_num)
private lemma ne_zero_of_rad_pos {z : ℂ} (hp : 0 < rad z) : z ≠ 0 := by
  rintro rfl; simp only [rad_zero, lt_self_iff_false] at hp
@[local fun_prop] private lemma analytic_root {z : ℂ} (hp : 0 < rad z) : AnalyticAt ℝ root z := by
  have hz := ne_zero_of_rad_pos hp
  have hr : AnalyticAt ℝ rootRe z := (analytic_sqrt hp.ne').comp (analytic_rad hz)
  have hn : 2 * rootRe z ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hp).ne'
  unfold root; simp_rw [Complex.mk_eq_add_mul_I]; fun_prop (disch := assumption)
theorem analyticAt_G {b : CP} {k : Branch} {a : RP} (ha : Good b k.1 a) :
    AnalyticAt ℝ (G b k) a := by
  have hd := ha.1
  have hp := ha.2
  unfold G place height inc; dsimp; fun_prop (disch := first | assumption | norm_num)
theorem eventually_good {b : CP} {t : Bool} {a : RP} (ha : Good b t a) :
    ∀ᶠ p in 𝓝 a, Good b t p := by
  have hc := ((analytic_rad (ne_zero_of_rad_pos ha.2)).comp (analytic_turned ha.1)).continuousAt
  exact ((analytic_disc b a).continuousAt.eventually_ne ha.1).and
    (continuousAt_const.eventually_lt hc ha.2)
theorem eventually_units {b : CP} {k : Branch} {a : RP} (ha : Good b k.1 a) :
    ∀ᶠ p in 𝓝 a, quad (G b k p - inc p) = 1 ∧ quad (G b k p - b) = 1 :=
  (eventually_good ha).mono fun _ hp => units_of_good hp
private lemma coeff_ne_zero {b : CP} {a : RP} (hd : disc b a ≠ 0) (hd4 : disc b a ≠ 4) :
    coeff b a ≠ 0 := by
  intro he; apply hd4
  have he' := sub_eq_zero.mp he
  change (disc b a)⁻¹ = 1 / 4 at he'
  field_simp at he'; linear_combination -he'
private lemma good_exists {b : CP} {a : RP} (hd : disc b a ≠ 0) (hd4 : disc b a ≠ 4) :
    ∃ t : Bool, Good b t a := by
  have hn := coeff_ne_zero hd hd4
  have hm {w : ℂ} (hw : w ≠ 0) (hx : 0 ≤ w.re) : 0 < rad w :=
    div_pos (add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (Complex.normSq_pos.mpr hw)) hx) (by norm_num)
  by_cases h : 0 ≤ (coeff b a).re
  · exact ⟨false, hd, by simpa [turned, sgn] using hm hn h⟩
  · exact ⟨true, hd, by simpa [turned, sgn] using hm (neg_ne_zero.mpr hn)
                           (by simpa using (le_of_not_ge h) : 0 ≤ (-(coeff b a)).re)⟩
theorem exists_good_branch {b q : CP} {a : RP} (ha : quad (q - inc a) = 1)
    (hb : quad (q - b) = 1) (hd : disc b a ≠ 0) (hd4 : disc b a ≠ 4) :
    ∃ k : Branch, Good b k.1 a ∧ G b k a = q := by
  obtain ⟨t, ht⟩ := good_exists hd hd4
  obtain ⟨h, hh, hq⟩ := height_exists hd ha hb
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans (height_sq (k := (t, false)) ht.2).symm)
  rcases hs with hs | hs
  · exact ⟨(t, false), ht, by rwa [G, ← hs]⟩
  · refine ⟨(t, true), ht, ?_⟩
    have he : height b (t, true) a = h := by rw [hs]; simp [height, sgn]
    rwa [G, he]
open SignRadical MvPolynomial
abbrev Input := Fin 2 → ℝ
def unpack (x : Input) : RP := (x 0, x 1)
namespace Format
structure Wire {n : ℕ} (t : Tower (Fin 2) n) (d : ℕ) (f : Input → ℝ) where
  poly : RPoly (Vars (Fin 2) n)
  degree_le : poly.totalDegree ≤ d
  correct : ∀ x, eval (t.point x) poly = f x
namespace Wire
variable {n d e : ℕ} {t : Tower (Fin 2) n} {f g : Input → ℝ}
def const (t : Tower (Fin 2) n) (r : ℝ) : Wire t 0 (fun _ => r) :=
  ⟨C r, (totalDegree_C _).le, fun _ => eval_C ..⟩
def weaken (w : Wire t d f) (h : d ≤ e) : Wire t e f := ⟨w.poly, w.degree_le.trans h, w.correct⟩
def congr (w : Wire t d f) (h : ∀ x, f x = g x) : Wire t d g :=
  ⟨w.poly, w.degree_le, fun x => (w.correct x).trans (h x)⟩
def add (a : Wire t d f) (b : Wire t e g) : Wire t (max d e) (fun x => f x + g x) :=
  ⟨a.poly + b.poly, (totalDegree_add ..).trans (max_le_max a.degree_le b.degree_le),
   fun x => by rw [map_add, a.correct, b.correct]⟩
def sub (a : Wire t d f) (b : Wire t e g) : Wire t (max d e) (fun x => f x - g x) :=
  ⟨a.poly - b.poly, (totalDegree_sub ..).trans (max_le_max a.degree_le b.degree_le),
   fun x => by rw [map_sub, a.correct, b.correct]⟩
def neg (a : Wire t d f) : Wire t d (fun x => -f x) :=
  ⟨-a.poly, (totalDegree_neg _).le.trans a.degree_le,
   fun x => by rw [map_neg, a.correct]⟩
def mul (a : Wire t d f) (b : Wire t e g) : Wire t (d + e) (fun x => f x * g x) :=
  ⟨a.poly * b.poly, (totalDegree_mul ..).trans (Nat.add_le_add a.degree_le b.degree_le),
   fun x => by rw [map_mul, a.correct, b.correct]⟩
def scale (a : Wire t d f) (r : ℝ) : Wire t d (fun x => f x * r) := a.mul (.const t r)
def half (a : Wire t d f) : Wire t d (fun x => f x / 2) := a.scale (2 : ℝ)⁻¹
def lift (w : Wire t d f) {op : Op} {P : RPoly (Vars (Fin 2) n)} : Wire (t.snoc op P) d f :=
  ⟨rename some w.poly, (totalDegree_rename_le ..).trans w.degree_le,
   fun x => by rw [eval_rename]; exact w.correct x⟩
def adjoin (w : Wire t d f) (op : Op) : Tower (Fin 2) (n + 1) := t.snoc op w.poly
def fresh (w : Wire t d f) (op : Op) : Wire (w.adjoin op) 1 (fun x => op.value (f x)) :=
  ⟨X none, (totalDegree_X _).le, fun x => by
    rw [eval_X]; change op.value (eval (t.point x) w.poly) = _; rw [w.correct]⟩
def input : {n : ℕ} → (t : Tower (Fin 2) n) → (i : Fin 2) → Wire t 1 (fun x => x i)
  | _, .base, i => ⟨X i, (totalDegree_X _).le, fun _ => eval_X ..⟩
  | _, .snoc t _ _, i => (input t i).lift
end Wire
structure CWire {n : ℕ} (t : Tower (Fin 2) n) (d : ℕ) (f : Input → ℂ) where
  re : Wire t d (fun x => (f x).re)
  im : Wire t d (fun x => (f x).im)
namespace CWire
variable {n d e : ℕ} {t : Tower (Fin 2) n} {f g : Input → ℂ}
def const (t : Tower (Fin 2) n) (z : ℂ) : CWire t 0 (fun _ => z) :=
  ⟨.const t z.re, .const t z.im⟩
def ofReal {u : Input → ℝ} (a : Wire t d u) : CWire t d (fun x => (u x : ℂ)) :=
  ⟨a, (.const t 0 : Wire t 0 _).weaken (Nat.zero_le _)⟩
def add (a : CWire t d f) (b : CWire t e g) : CWire t (max d e) (fun x => f x + g x) :=
  ⟨a.re.add b.re, a.im.add b.im⟩
def sub (a : CWire t d f) (b : CWire t e g) : CWire t (max d e) (fun x => f x - g x) :=
  ⟨a.re.sub b.re, a.im.sub b.im⟩
def mul (a : CWire t d f) (b : CWire t e g) : CWire t (d + e) (fun x => f x * g x) :=
  ⟨((a.re.mul b.re).sub (a.im.mul b.im)).weaken (max_self _).le,
   ((a.re.mul b.im).add (a.im.mul b.re)).weaken (max_self _).le⟩
def sq (a : CWire t d f) : CWire t (d + d) (fun x => f x ^ 2) := by
  simpa only [_root_.sq] using a.mul a
def normSq (a : CWire t d f) : Wire t (d + d) (fun x => Complex.normSq (f x)) :=
  ((a.re.mul a.re).add (a.im.mul a.im)).weaken (max_self _).le
def half (a : CWire t d f) : CWire t d (fun x => f x / 2) :=
  ⟨a.re.half.congr (fun _ => (Complex.div_ofNat_re ..).symm),
   a.im.half.congr (fun _ => (Complex.div_ofNat_im ..).symm)⟩
def invWith (a : CWire t d f) (v : Wire t 1 (fun x => (Complex.normSq (f x))⁻¹)) :
    CWire t (d + 1) (fun x => (f x)⁻¹) :=
  ⟨(a.re.mul v).congr (fun x => (Complex.inv_re (f x)).symm),
   (a.im.neg.mul v).congr (fun x => (Complex.inv_im (f x)).symm)⟩
def lift (w : CWire t d f) {op : Op} {P : RPoly (Vars (Fin 2) n)} : CWire (t.snoc op P) d f :=
  ⟨w.re.lift, w.im.lift⟩
end CWire
structure Layer {n : ℕ} (t : Tower (Fin 2) n) (b : CP) (k : Branch) where
  tower : Tower (Fin 2) (n + 4)
  degree_le : tower.maxDegree ≤ 6
  carry : ∀ {d : ℕ} {f : Input → ℝ}, Wire t d f → Wire tower d f
  first : CWire tower 5 (fun x => (G b k (unpack x)).1)
  second : CWire tower 5 (fun x => (G b k (unpack x)).2)
def attach {n : ℕ} (t : Tower (Fin 2) n) (ht : t.maxDegree ≤ 6) (b : CP) (k : Branch) :
    Layer t b k := by
  let a₁ : CWire t 1 (fun x => (inc (unpack x)).1) := .ofReal (Wire.input t 0)
  let a₂ : CWire t 1 (fun x => (inc (unpack x)).2) := .ofReal (Wire.input t 1)
  let v₁ : CWire t 1 (fun x => (b - inc (unpack x)).1) := (CWire.const t b.1).sub a₁
  let v₂ : CWire t 1 (fun x => (b - inc (unpack x)).2) := (CWire.const t b.2).sub a₂
  let D : CWire t 2 (fun x => disc b (unpack x)) := v₁.sq.add v₂.sq
  let N := D.normSq
  let t₁ := N.adjoin .inv
  let Di := (D.lift (op := .inv) (P := N.poly)).invWith (N.fresh .inv)
  let g : CWire t₁ 3 (fun x => coeff b (unpack x)) := Di.sub (CWire.const t₁ (1/4))
  let z : CWire t₁ 3 (fun x => turned b k.1 (unpack x)) := (CWire.const t₁ (sgn k.1)).mul g
  let M := z.normSq
  let t₂ := M.adjoin .sqrt
  let z₂ : CWire t₂ 3 _ := z.lift
  let A : Wire t₂ 3 (fun x => rad (turned b k.1 (unpack x))) := ((M.fresh .sqrt).add z₂.re).half
  let t₃ := A.adjoin .sqrt
  let R : Wire t₃ 1 (fun x => rootRe (turned b k.1 (unpack x))) := A.fresh .sqrt
  let B := (Wire.const t₃ 2).mul R
  let t₄ := B.adjoin .inv
  let z₄ : CWire t₄ 3 _ := z₂.lift.lift
  let s : CWire t₄ 4 (fun x => root (turned b k.1 (unpack x))) :=
    ⟨R.lift.weaken (by decide), z₄.im.mul (B.fresh .inv)⟩
  let h : CWire t₄ 4 (fun x => height b k (unpack x)) :=
    (CWire.const t₄ (sgn k.2 * phase k.1)).mul s
  let carry : ∀ {d : ℕ} {f : Input → ℝ}, Wire t d f → Wire t₄ d f :=
    fun w => w.lift.lift.lift.lift
  let up : ∀ {d : ℕ} {f : Input → ℂ}, CWire t d f → CWire t₄ d f :=
    fun w => ⟨carry w.re, carry w.im⟩
  refine ⟨t₄, ?_, carry, ((up a₁).add (up v₁).half).sub ((up v₂).mul h),
    ((up a₂).add (up v₂).half).add ((up v₁).mul h)⟩
  exact max_le (max_le (max_le (max_le ht (N.degree_le.trans (by decide))) M.degree_le)
    (A.degree_le.trans (by decide))) (B.degree_le.trans (by decide))
private def cases4 {P : Fin 4 → Type*} (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun i => i.elim0))))
namespace Layer
variable {n : ℕ} {t : Tower (Fin 2) n} {b : CP} {k : Branch}
private lemma linear_eval (L : CP →ₗ[ℝ] ℝ) (p : CP) :
    p.1.re * L (1, 0) + p.1.im * L (Complex.I, 0) +
    p.2.re * L (0, 1) + p.2.im * L (0, Complex.I) = L p := by
  have he : p.1.re • ((1, 0) : CP) + p.1.im • ((Complex.I, 0) : CP) +
      p.2.re • ((0, 1) : CP) + p.2.im • ((0, Complex.I) : CP) = p := by
    apply Prod.ext <;> apply Complex.ext <;> simp
  simpa only [map_add, map_smul, smul_eq_mul] using congrArg L he
def project (l : Layer t b k) (L : CP →ₗ[ℝ] ℝ) : Wire l.tower 5 (fun x => L (G b k (unpack x))) :=
  let u := (l.first.re.scale (L (1, 0))).add (l.first.im.scale (L (Complex.I, 0)))
  let v := u.add (l.second.re.scale (L (0, 1)))
  (v.add (l.second.im.scale (L (0, Complex.I)))).congr (fun _ => linear_eval L _)
end Layer
def single (b : CP) (k : Branch) : Layer (.base : Tower (Fin 2) 0) b k :=
  attach .base (by decide) b k
end Format
open Format
def jointCoords (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) (x : Input) : Fin 4 → ℝ :=
  ![x 0, x 1, L₁ (G b₁ k₁ (unpack x)), L₂ (G b₂ k₂ (unpack x))]
theorem joint_tower (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) :
    ∃ (t : Tower (Fin 2) 8) (Y : Fin 4 → RPoly (Vars (Fin 2) 8)),
      t.maxDegree ≤ 6 ∧ (∀ j, (Y j).totalDegree ≤ 5) ∧
      ∀ x j, eval (t.point x) (Y j) = jointCoords b₁ b₂ k₁ k₂ L₁ L₂ x j := by
  let l₁ := single b₁ k₁
  let l₂ := attach l₁.tower l₁.degree_le b₂ k₂
  let w (j : Fin 4) : Wire l₂.tower 5 (fun x => jointCoords b₁ b₂ k₁ k₂ L₁ L₂ x j) := by
    exact cases4 (P := fun i => Wire l₂.tower 5 (fun x => jointCoords b₁ b₂ k₁ k₂ L₁ L₂ x i))
      ((Wire.input _ 0).weaken (by decide)) ((Wire.input _ 1).weaken (by decide))
      (l₂.carry (l₁.project L₁)) (l₂.project L₂) j
  exact ⟨l₂.tower, fun j => (w j).poly, l₂.degree_le, fun j => (w j).degree_le,
    fun x j => (w j).correct x⟩
theorem joint_tower_add (b₁ b₂ : CP) (k₁ k₂ : Branch) (L₁ L₂ : CP →ₗ[ℝ] ℝ) (c : Fin 4 → ℝ) :
    ∃ (t : Tower (Fin 2) 8) (Y : Fin 4 → RPoly (Vars (Fin 2) 8)),
      t.maxDegree ≤ 6 ∧ (∀ j, (Y j).totalDegree ≤ 5) ∧
      ∀ x j, eval (t.point x) (Y j) = jointCoords b₁ b₂ k₁ k₂ L₁ L₂ x j + c j := by
  obtain ⟨t, Y, ht, hY, he⟩ := joint_tower b₁ b₂ k₁ k₂ L₁ L₂
  refine ⟨t, fun j => Y j + C (c j), ht, fun j => (totalDegree_add ..).trans ?_, ?_⟩
  · exact max_le (hY j) (by simp)
  · intro x j; rw [map_add, eval_C, he]
end CircleRadChart
