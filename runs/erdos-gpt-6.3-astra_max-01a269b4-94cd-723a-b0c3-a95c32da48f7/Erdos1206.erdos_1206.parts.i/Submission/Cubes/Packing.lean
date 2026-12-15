import FormalConjecturesUtil

/-!
Binary congruences can be split into few classes within each of which the
polar form vanishes modulo the original modulus (with a loss of 2).
-/
namespace CubeCount
open Finset

lemma sq_dvd_cross {g x y : ℤ} (h : g ∣ x^2) (h' : g ∣ y^2) : g ∣ x*y := by
  apply (Int.pow_dvd_pow_iff (n:=2) (by decide)).mp
  rw [mul_pow, sq g]
  exact mul_dvd_mul h h'

lemma cancel_gcd {n y g z : ℤ} (hg : gcd n y = g) (hp : g ≠ 0)
    (hz : g ∣ z) (h : n*g ∣ z*y) : n ∣ z := by
  rcases hz with ⟨w,rfl⟩
  rw [mul_comm n, mul_assoc] at h
  have h' := dvd_mul_gcd_of_dvd_mul ((Int.mul_dvd_mul_iff_left hp).mp h)
  rwa [hg, mul_comm] at h'

variable {n g : ℕ} {A B : ℤ} {x y u v a b : ℕ}

def Bin (n : ℕ) (A B : ℤ) (x y : ℕ) := (n:ℤ) ∣ A*x^2 + B*y^2

def Level (n g : ℕ) (A B : ℤ) (x y : ℕ) := Bin n A B x y ∧ Nat.gcd n (y^2) = g

lemma Level.y_dvd (h : Level n g A B x y) : (g:ℤ) ∣ (y:ℤ)^2 := by
  rw [← h.2]; exact_mod_cast Nat.gcd_dvd_right n (y^2)

lemma Level.x_dvd (h : Level n g A B x y) (hc : IsCoprime (n:ℤ) A) :
    (g:ℤ) ∣ (x:ℤ)^2 := by
  have hg : (g:ℤ) ∣ (n:ℤ) := by rw [← h.2]; exact_mod_cast Nat.gcd_dvd_left n _
  apply (hc.of_isCoprime_of_dvd_left hg).dvd_of_dvd_mul_left
  exact (dvd_add_left (dvd_mul_of_dvd_right h.y_dvd B)).mp (hg.trans h.1)

def paint (n g a b x y : ℕ) := Int.gcd ((n:ℤ)*g) ((x:ℤ)*b - (a:ℤ)*y)

lemma pair_dvd (hn : 0 < n) (hc : IsCoprime (n:ℤ) A) (h : Level n g A B a b)
    (h₁ : Level n g A B x y) (h₂ : Level n g A B u v)
    (he : paint n g a b x y = paint n g a b u v) :
    (n:ℤ) ∣ 2 * (A*x*u + B*y*v) := by
  have split {j k : ℕ} (hj : Level n g A B j k) :
      (n:ℤ)*g ∣ (j*b - (a:ℤ)*k) * (A*(j*b+a*k:ℤ)) := by
    convert dvd_sub (mul_dvd_mul hj.1 h.y_dvd) (mul_dvd_mul h.1 hj.y_dvd) using 1
    · rfl
    ring
  have hc₁ := dvd_gcd_mul_of_dvd_mul (split h₁)
  have hc₂ := dvd_gcd_mul_of_dvd_mul (split h₂)
  rw [← Int.coe_gcd] at hc₁ hc₂
  unfold paint at he
  rw [he] at hc₁
  have d₁ := dvd_trans hc₁ (mul_dvd_mul (Int.gcd_dvd_right _ _) (dvd_refl _))
  rw [← he] at hc₂
  have d₂ := dvd_trans hc₂ (mul_dvd_mul (Int.gcd_dvd_right _ _) (dvd_refl _))
  have hxy : (g:ℤ) ∣ y*(v:ℤ) := sq_dvd_cross h₁.y_dvd h₂.y_dvd
  have hxu : (g:ℤ) ∣ x*(u:ℤ) := sq_dvd_cross (h₁.x_dvd hc) (h₂.x_dvd hc)
  apply cancel_gcd (g := (g:ℤ)) (y := (b:ℤ)^2)
  · rw [← Int.coe_gcd, ← Nat.cast_pow, Int.gcd_natCast_natCast, h.2]
  · rw [← h.2]; exact_mod_cast (Nat.gcd_pos_of_pos_left _ hn).ne'
  · rw [mul_assoc A, mul_assoc B]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hxu A)
      (dvd_mul_of_dvd_right hxy B)) _
  · convert dvd_add (dvd_add d₁ d₂) (dvd_mul_of_dvd_right (mul_dvd_mul h.1 hxy) 2) using 1
    · rfl
    ring

def colors (n : ℕ) := n.divisors ×ˢ (n^2).divisors

lemma color_bin (hn : 0 < n) (hc : IsCoprime (n:ℤ) A) (B : ℤ) :
    ∃ f : ℕ → ℕ → ℕ × ℕ, (∀ x y, f x y ∈ colors n) ∧
      ∀ {x y u v : ℕ}, Bin n A B x y → Bin n A B u v → f x y = f u v →
        (n:ℤ) ∣ 2 * (A*x*u+B*y*v) := by
  classical
  have ex (g : ℕ) : ∃ a b : ℕ, (∃ u v, Level n g A B u v) → Level n g A B a b := by
    by_cases h : ∃ u v, Level n g A B u v
    · obtain ⟨a,b,h⟩ := h; exact ⟨a,b,fun _ ↦ h⟩
    · exact ⟨0,0,fun e ↦ (h e).elim⟩
  choose a b h using ex
  let l (y : ℕ) := Nat.gcd n (y^2)
  refine ⟨(fun x y ↦ (l y, paint n (l y) (a (l y)) (b (l y)) x y)),?_,?_⟩
  · intro x y
    have hd : l y ∣ n := Nat.gcd_dvd_left ..
    apply mem_product.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩, Nat.mem_divisors.mpr ⟨?_,by positivity⟩⟩
    rw [sq]
    apply dvd_trans _ (mul_dvd_mul (dvd_refl n) hd)
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul]
    exact Int.gcd_dvd_left ..
  · intro x y u v hxy huv eq
    have h₁ : Level n (l y) A B x y := ⟨hxy,rfl⟩
    obtain ⟨e,ep⟩ := Prod.mk.inj eq
    exact pair_dvd hn hc (h _ ⟨x,y,h₁⟩) h₁ ⟨huv,e.symm⟩ (by rw [e]; exact e ▸ ep)

end CubeCount

/- Polar separation on the conic cut out by one reduced matching ratio. -/

namespace CubeCount
open Finset

structure Ray where
  X : ℕ
  Y : ℕ
  G : ℕ
  deriving DecidableEq

def Ray.scale (d : ℕ) (P : Ray) : Ray := ⟨d*P.X,d*P.Y,d*P.G⟩

def Ray.content (P : Ray) := Nat.gcd P.Y (Nat.gcd P.X P.G)

lemma content_scale (d : ℕ) (P : Ray) :
    (P.scale d).content = d * P.content := by simp [Ray.scale,Ray.content,Nat.gcd_mul_left]

lemma Ray.ext' {P Q : Ray} (hx : P.X = Q.X) (hy : P.Y = Q.Y) (hg : P.G = Q.G) : P = Q := by
  cases P; cases Q; simp_all

variable {N r s : ℕ} {P Q : Ray}

lemma Ray.unique (hp : 0 < P.Y) (he : P.content = Q.content)
    (hx : P.X * Q.Y = Q.X * P.Y) (hg : P.G * Q.Y = Q.G * P.Y) : P = Q := by
  have cp : 0 < P.content := Nat.gcd_pos_of_pos_left _ hp
  have e : P.scale Q.Y = Q.scale P.Y := Ray.ext' (by simpa [Ray.scale,mul_comm] using hx)
    (mul_comm ..) (by simpa [Ray.scale,mul_comm] using hg)
  have a := congrArg Ray.content e
  rw [content_scale,content_scale,← he,mul_left_inj' cp.ne'] at a
  rw [a] at hx hg
  exact Ray.ext' (mul_right_cancel₀ hp.ne' hx) a.symm (mul_right_cancel₀ hp.ne' hg)

def form (r s : ℕ) (P : Ray) : Prop :=
  3*r*P.X^2 + (r^3-s^3)*P.G^2 = 3*s*P.Y^2

def Valid (N r s : ℕ) (P : Ray) : Prop :=
  form r s P ∧ 0 < P.Y ∧ P.Y ≤ 2*N ∧ P.content ≤ 2

open scoped Classical
noncomputable def rays (N r s : ℕ) : Finset Ray := by
  classical
  exact (((range (2*N+1)) ×ˢ (range (2*N+1)) ×ˢ (range (2*N+1))).image
    (fun z ↦ Ray.mk z.1 z.2.1 z.2.2)).filter (Valid N r s)

lemma rays_intro (h : Valid N r s P) (hx : P.X ≤ 2*N) (hg : P.G ≤ 2*N) : P ∈ rays N r s := by
  refine mem_filter.mpr ⟨mem_image.mpr ⟨(P.X,P.Y,P.G),?_,rfl⟩,h⟩
  simpa [Nat.lt_succ_iff] using And.intro hx (And.intro h.2.2.1 hg)

lemma rays_valid (h : P ∈ rays N r s) : Valid N r s P := (mem_filter.mp h).2

/-- In the nonnegative quadrant, this polar defect is strictly positive between distinct rays. -/
def polar (r s : ℕ) (P Q : Ray) : ℤ :=
  3*(s:ℤ)*P.Y*Q.Y - 3*(r:ℤ)*P.X*Q.X - (↑(r^3-s^3:ℕ):ℤ)*P.G*Q.G

def palette (r s : ℕ) := colors r ×ˢ colors s ×ˢ colors (r^3-s^3)

lemma polar_palette (hs : 0 < s) (hr : s < r) (hc : r.Coprime s) :
    ∃ f : Ray → (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ), (∀ P, f P ∈ palette r s) ∧
      ∀ {P Q}, form r s P → form r s Q → f P = f Q →
        (↑(r*s*(r^3-s^3):ℕ):ℤ) ∣ 6 * polar r s P Q := by
  let m : ℕ := r^3-s^3
  have hp : 0 < r := hs.trans hr
  have hlt : s^3 < r^3 := Nat.pow_lt_pow_left hr (by decide)
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  have h₁ : r.Coprime m := ((Nat.coprime_self_sub_right hlt.le).mpr
    ((hc.pow_left 3).pow_right 3)).of_dvd_left (dvd_pow_self _ (by decide))
  have h₂ : s.Coprime m := by
    have c : (s^3).Coprime m := by
      unfold m Nat.Coprime; rw [Nat.gcd_sub_self_right hlt.le]
      exact (hc.symm.pow_left 3).pow_right 3
    exact c.of_dvd_left (dvd_pow_self _ (by decide))
  obtain ⟨u,hu,eu⟩ := color_bin hp h₁.isCoprime (-(3*(s:ℤ)))
  obtain ⟨v,hv,ev⟩ := color_bin hs h₂.isCoprime (3*(r:ℤ))
  obtain ⟨w,hw,ew⟩ := color_bin hm h₁.symm.isCoprime (-(s:ℤ))
  refine ⟨fun P ↦ (u P.G P.Y,v P.G P.X,w (3*P.X) (3*P.Y)),
    fun _ ↦ mem_product.mpr ⟨hu ..,mem_product.mpr ⟨hv ..,hw ..⟩⟩,?_⟩
  have F {P : Ray} (h : form r s P) :
      3*(r:ℤ)*P.X^2 + m*P.G^2 = 3*(s:ℤ)*P.Y^2 := by
    exact_mod_cast h
  have A {P : Ray} (h : form r s P) : Bin r m (-(3*(s:ℤ))) P.G P.Y := by
    exact ⟨-(3*(P.X:ℤ)^2), by linear_combination F h⟩
  have B {P : Ray} (h : form r s P) : Bin s m (3*(r:ℤ)) P.G P.X := by
    exact ⟨3*(P.Y:ℤ)^2, by linear_combination F h⟩
  have C {P : Ray} (h : form r s P) : Bin m r (-(s:ℤ)) (3*P.X) (3*P.Y) := by
    exact ⟨-(3*(P.G:ℤ)^2), by push_cast; linear_combination 3 * F h⟩
  intro P Q e f h
  obtain ⟨a,b,c⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  rw [Nat.cast_mul,Nat.cast_mul]
  rw [← Nat.cast_mul]
  apply (h₁.mul_left h₂).isCoprime.mul_dvd
  · rw [Nat.cast_mul]; apply hc.isCoprime.mul_dvd
    · obtain ⟨z,hz⟩ := eu (A e) (A f) a
      refine ⟨-(18*(P.X:ℤ)*Q.X)-3*z,?_⟩
      unfold polar; unfold m at hz
      linear_combination -3 * hz
    · obtain ⟨z,hz⟩ := ev (B e) (B f) b
      refine ⟨18*(P.Y:ℤ)*Q.Y-3*z,?_⟩
      unfold polar; unfold m at hz
      linear_combination -3 * hz
  · obtain ⟨z,hz⟩ := ew (C e) (C f) c
    refine ⟨-z-6*(P.G:ℤ)*Q.G,?_⟩
    push_cast at hz
    unfold polar; unfold m at hz
    linear_combination -hz

end CubeCount

/- The section in one quadrant is a decreasing arc. Use the difference of
the two coordinates as a packing parameter. -/

namespace CubeCount
open Finset Real
noncomputable section

structure Arc where
  x : ℝ
  y : ℝ
  px : 0 ≤ x
  py : 0 ≤ y
  unit : x^2 + y^2 = 1

def Arc.posn (a : Arc) := 1 + a.x - a.y

def Arc.dd (a b : Arc) := (a.x - b.x)^2 + (a.y-b.y)^2

lemma Arc.posn_mem (a : Arc) : 0 ≤ a.posn ∧ a.posn ≤ 2 := by
  unfold Arc.posn
  constructor <;> nlinarith [a.px,a.py,a.unit]

lemma Arc.dd_le (a b : Arc) : a.dd b ≤ (a.posn - b.posn)^2 := by
  have h : (a.x - b.x) * (a.y-b.y) ≤ 0 := by
    by_contra! e
    rcases mul_pos_iff.mp e with ⟨h,k⟩|⟨h,k⟩ <;>
      nlinarith [a.px,a.py,b.px,b.py,a.unit,b.unit]
  unfold dd posn; linarith

variable {N r s : ℕ} {P Q : Ray}

def rayPt (_hr : s < r) (hs : 0 < s) (h : Valid N r s P) : Arc :=
  have hy := h.2.1
  have he : 3*(r:ℝ)*P.X^2 + (↑(r^3-s^3:ℕ):ℝ)*P.G^2 = 3*(s:ℝ)*P.Y^2 := by
    exact_mod_cast h.1
  { x := √(3*(r:ℝ)) * P.X / (√(3*(s:ℝ)) * P.Y)
    y := √(↑(r^3-s^3:ℕ):ℝ) * P.G / (√(3*(s:ℝ)) * P.Y)
    px := by positivity
    py := by positivity
    unit := by
      simp only [div_pow, mul_pow, sq_sqrt (show 0 ≤ 3*(r:ℝ) by positivity),
        sq_sqrt (show 0 ≤ 3*(s:ℝ) by positivity),sq_sqrt (Nat.cast_nonneg _)]
      field_simp
      exact he }

lemma polar_real (hr : s < r) (hs : 0 < s) (h : Valid N r s P) (k : Valid N r s Q) :
    2 * (polar r s P Q:ℝ) = 3*s*P.Y*Q.Y * (rayPt hr hs h).dd (rayPt hr hs k) := by
  have hd (a b : Arc) : a.dd b = 2*(1-a.x*b.x-a.y*b.y) := by
    unfold Arc.dd; linear_combination a.unit + b.unit
  have hp := h.2.1
  have hq := k.2.1
  rw [hd]
  unfold polar
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,rayPt]
  field_simp
  rw [sq_sqrt (show 0 ≤ 3*(r:ℝ) by positivity),
    sq_sqrt (show 0 ≤ 3*(s:ℝ) by positivity),sq_sqrt (Nat.cast_nonneg (α := ℝ) (r^3-s^3))]
  ring

lemma polar_pos (hr : s < r) (hs : 0 < s) (h : Valid N r s P) (k : Valid N r s Q)
    (he : P.content = Q.content) (ne : P ≠ Q) : 0 < polar r s P Q := by
  have hp := h.2.1
  have hq := k.2.1
  have hd : 0 < (rayPt hr hs h).dd (rayPt hr hs k) := by
    let a := rayPt hr hs h
    let b := rayPt hr hs k
    by_contra! hn
    have h₁ : (a.x-b.x)^2+(a.y-b.y)^2 ≤ 0 := hn
    have hx : a.x = b.x := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a.y-b.y)]))
    have hy : a.y = b.y := sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (a.x-b.x)]))
    have hpr : 0 < r := hs.trans hr
    have hps : 0 < r^3-s^3 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hr (by decide))
    simp only [a,b,rayPt] at hx hy
    field_simp at hx hy
    apply ne; apply Ray.unique hp he
    · rw [mul_comm Q.X]; exact_mod_cast hx
    · rw [mul_comm P.G, mul_comm Q.G]; exact_mod_cast hy
  have hq' := polar_real hr hs h k
  have hp' : 0 < (polar r s P Q:ℝ) := pos_of_mul_pos_right (hq'.symm ▸ by positivity :
    0 < 2 * (polar r s P Q:ℝ)) (by norm_num)
  exact_mod_cast hp'

def factor (N r s : ℕ) : ℝ := (6*N) / ((r:ℝ) * ↑(r-s:ℕ))

lemma factor_bound (hr : s < r) (hs : 0 < s) :
    36 * (N:ℝ)^2 ≤ r * (↑(r^3-s^3:ℕ):ℝ) * (factor N r s)^2 := by
  have hp : 0 < r := hs.trans hr
  have ht : 0 < r-s := Nat.sub_pos_of_lt hr
  have h : (r:ℝ) * (↑(r-s:ℕ):ℝ)^2 ≤ (↑(r^3-s^3:ℕ):ℝ) := by
    rw [Nat.cast_sub hr.le,Nat.cast_sub (Nat.pow_le_pow_left hr.le 3)]
    push_cast
    have a : (s:ℝ) ≤ r := by exact_mod_cast hr.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr a)
      (show 0 ≤ (s:ℝ)*(2*r+s) by positivity)]
  unfold factor
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (N:ℝ))]

lemma separation (hr : s < r) (hs : 0 < s) (h : Valid N r s P) (k : Valid N r s Q)
    (he : P.content = Q.content) (ne : P ≠ Q)
    (hd : (↑(r*s*(r^3-s^3):ℕ):ℤ) ∣ 6 * polar r s P Q) :
    1 ≤ ((rayPt hr hs h).posn * factor N r s - (rayPt hr hs k).posn * factor N r s)^2 := by
  have ep := polar_pos hr hs h k he ne
  have ee := Int.le_of_dvd (show 0 < 6 * polar r s P Q by positivity) hd
  have e : (r:ℝ)*s*↑(r^3-s^3:ℕ) ≤ 6*(polar r s P Q:ℝ) := by exact_mod_cast ee
  have pp : 0 < P.Y := h.2.1
  have qq : 0 < Q.Y := k.2.1
  have nn : 0 < N := by have := h.2.2.1; omega
  have pu : (P.Y:ℝ) ≤ 2*N := by exact_mod_cast h.2.2.1
  have qu : (Q.Y:ℝ) ≤ 2*N := by exact_mod_cast k.2.2.1
  rw [← sub_mul,mul_pow]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 36*s*N^2 by positivity)
  calc
    _ ≤ (r:ℝ)*s*↑(r^3-s^3:ℕ)*(factor N r s)^2 := by
      have hh := mul_le_mul_of_nonneg_left (factor_bound (N:=N) hr hs) (show 0 ≤ (s:ℝ) by positivity)
      linarith
    _ ≤ 6*(polar r s P Q:ℝ)*(factor N r s)^2 := mul_le_mul_of_nonneg_right e (sq_nonneg _)
    _ = 3*(3*s*P.Y*Q.Y * (rayPt hr hs h).dd (rayPt hr hs k))*(factor N r s)^2 := by
      rw [← polar_real hr hs h k]; ring
    _ ≤ 3*(3*s*(2*(N:ℝ))*(2*(N:ℝ)) * ((rayPt hr hs h).posn-(rayPt hr hs k).posn)^2)*
         (factor N r s)^2 := by
      have hi : 0 ≤ (rayPt hr hs h).dd (rayPt hr hs k) := by unfold Arc.dd; positivity
      gcongr; exact Arc.dd_le ..
    _ = _ := by ring

lemma floor_sep {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ (a-b)^2) :
    ⌊a⌋₊ ≠ ⌊b⌋₊ := by
  intro he
  have h₁ := Nat.floor_le ha
  have h₂ := Nat.lt_floor_add_one a
  rw [he] at h₁ h₂
  have h₃ : a-b < 1 := by linarith [Nat.floor_le hb]
  have h₄ : b-a < 1 := by linarith [Nat.lt_floor_add_one b]
  nlinarith [mul_pos (sub_pos.mpr h₃) (sub_pos.mpr h₄)]

lemma rays_bound (hr : s < r) (hs : 0 < s) (hc : r.Coprime s) :
    (#(rays N r s):ℝ) ≤ 3*(2 * factor N r s + 1) * #(palette r s) := by
  classical
  obtain ⟨f,hf,hd⟩ := polar_palette hs hr hc
  let K := factor N r s
  have hk : 0 ≤ K := by unfold K factor; positivity
  let T := (range 3) ×ˢ (range (⌊2*K⌋₊+1)) ×ˢ palette r s
  let F (P : ↥(rays N r s)) :=
    (P.val.content, ⌊(rayPt hr hs (rays_valid P.property)).posn * K⌋₊, f P.val)
  have H : ∀ p, F p ∈ T := by
    intro p
    have hv := rays_valid p.property
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv.2.2.2),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_right (rayPt hr hs hv).posn_mem.2 hk))), hf _⟩⟩
  have hi : Function.Injective (fun p ↦ (⟨F p,H p⟩ : ↥T)) := by
    intro p q e
    have ee : F p = F q := congrArg Subtype.val e
    obtain ⟨e₁,e₂,e₃⟩ := (Prod.mk.inj ee).imp_right Prod.mk.inj
    apply Subtype.ext; by_contra ne
    have hp := rays_valid p.property
    have hq := rays_valid q.property
    exact floor_sep (mul_nonneg (rayPt hr hs hp).posn_mem.1 hk)
      (mul_nonneg (rayPt hr hs hq).posn_mem.1 hk)
      (separation hr hs hp hq e₁ ne (hd hp.1 hq.1 e₃)) e₂
  have hcard := Fintype.card_le_of_injective _ hi
  simp only [T,Fintype.card_coe,card_product,card_range] at hcard
  have h' : (#(rays N r s):ℝ) ≤ 3*((⌊2*K⌋₊+1)* (#(palette r s):ℝ)) := by exact_mod_cast hcard
  refine h'.trans ?_
  rw [← mul_assoc]
  gcongr
  exact Nat.floor_le (by positivity)
end
end CubeCount

/- For a primitive positive solution, one of the three pairings has
reduced pair sums with numerator cubed at most seven times the squared height. -/
namespace CubeCount
open Finset

def face (x y z w : ℕ) : Finset ℕ := {x,y,z,w}

def Prim (F : Finset ℕ) : Prop := ∀ a, (∀ x ∈ F, a ∣ x) → a ∣ 1

def Edge (N x y z w : ℕ) : Prop :=
  0 < x ∧ x < y ∧ y ≤ z ∧ z < w ∧ w ≤ N ∧ x^3+w^3=y^3+z^3

def Side (A X a b : ℕ) : Prop := 2*a = A+X ∧ 2*b = Nat.dist A X

def readPair (A X : ℕ) : Finset ℕ := {(A+X)/2, Nat.dist A X / 2}

def readRay (r s : ℕ) (P : Ray) := readPair (r*P.G) P.X ∪ readPair (s*P.G) P.Y

variable {N x y z w A B X Y a b c d : ℕ}

lemma Side.read (h : Side A X a b) : readPair A X = {a,b} := by
  unfold readPair; rw [← h.1,← h.2]; simp

lemma Side.sum (h : b ≤ a) : Side (a+b) (a-b) a b := by
  unfold Side; rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega)]; omega

lemma Side.diff (h : b ≤ a) : Side (a-b) (a+b) a b := by
  unfold Side; rw [Nat.dist_eq_sub_of_le (by omega)]; omega

lemma Side.dvd {g : ℕ} (h : Side A X a b) (hA : g ∣ A) (hX : g ∣ X) :
    g ∣ 2*a ∧ g ∣ 2*b := by
  rw [h.1, h.2]
  refine ⟨dvd_add hA hX,?_⟩
  rcases le_total A X with k|k
  · rw [Nat.dist_eq_sub_of_le k]; exact Nat.dvd_sub hX hA
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le k]; exact Nat.dvd_sub hA hX

lemma Prim.two (h : Prim (face a b c d)) {g : ℕ} (_hg : 0 < g)
    (ha : g ∣ 2*a) (hb : g ∣ 2*b) (hc : g ∣ 2*c) (hd : g ∣ 2*d) : g ≤ 2 := by
  have e : Nat.gcd a (Nat.gcd b (Nat.gcd c d)) = 1 := by
    apply Nat.eq_one_of_dvd_one; apply h; simp [face]
    exact Nat.dvd_gcd_iff.mp (dvd_refl _) |>.imp_right fun h' ↦
      (Nat.dvd_gcd_iff.mp h').imp_right Nat.dvd_gcd_iff.mp
  have h₂ := Nat.dvd_gcd ha (Nat.dvd_gcd hb (Nat.dvd_gcd hc hd))
  rw [Nat.gcd_mul_left,Nat.gcd_mul_left,Nat.gcd_mul_left,e,mul_one] at h₂
  exact Nat.le_of_dvd (by decide) h₂

def ratio (A B : ℕ) := A / Nat.gcd A B

def Match (N A B : ℕ) (F : Finset ℕ) : Prop :=
  ∃ X Y a b c d : ℕ, F = face a b c d ∧ Side A X a b ∧ Side B Y c d ∧
    A * (3*X^2 + A^2) = B * (3*Y^2+B^2) ∧ 0 < B ∧ B < A ∧
    X ≤ 2*N ∧ 0 < Y ∧ Y ≤ 2*N ∧ A ≤ 2*N

def Covered (N r : ℕ) (F : Finset ℕ) :=
  ∃ s : ℕ, 0 < s ∧ s < r ∧ r.Coprime s ∧ ∃ P ∈ rays N r s, readRay r s P = F

lemma Match.cover {F : Finset ℕ} (h : Match N A B F) (hp : Prim F) : Covered N (ratio A B) F := by
  obtain ⟨X,Y,a,b,c,d,rfl,ha,hb,e,hB,hAB,hX,hy,hY,hA⟩ := h
  let g := Nat.gcd A B
  let r := ratio A B
  let s := B/g
  let P := Ray.mk X Y g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hB
  have eg : r*g = A := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have eg' : s*g = B := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have hs : 0 < s := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right ..)) hg
  have hr : s < r := by exact Nat.lt_of_mul_lt_mul_right (show s*g < r*g by rw [eg,eg']; exact hAB)
  refine ⟨s,hs,hr,Nat.coprime_div_gcd_div_gcd hg,P,?_,?_⟩
  · have co : form r s P := by
      change 3*r*X^2+(r^3-s^3)*g^2 = 3*s*Y^2
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [← eg,← eg'] at e
      zify [Nat.pow_le_pow_left hr.le 3] at e ⊢
      linear_combination e
    have hpos : 0 < P.content := Nat.gcd_pos_of_pos_left _ hy
    have hu : P.content ∣ g := (Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_right ..)
    obtain ⟨h1,h2⟩ := ha.dvd (hu.trans (Nat.gcd_dvd_left ..))
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
    obtain ⟨h3,h4⟩ := hb.dvd (hu.trans (Nat.gcd_dvd_right ..)) (Nat.gcd_dvd_left ..)
    exact rays_intro ⟨co,hy,hY,hp.two hpos h1 h2 h3 h4⟩ hX
      ((Nat.le_of_dvd (hB.trans hAB) (Nat.gcd_dvd_left ..)).trans hA)
  · change readPair (r*g) X ∪ readPair (s*g) Y = _
    rw [eg,eg',ha.read,hb.read]; ext; simp [face]; tauto

lemma Edge.outer (h : Edge N x y z w) : x+w < y+z := by
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  by_contra! he
  have l : y-x ≤ w-z := by omega
  have dl : x^3+(y-x)*(y^2+y*x+x^2) = y^3 := by zify [hxy.le]; ring
  have dr : z^3+(w-z)*(w^2+w*z+z^2) = w^3 := by zify [hzw.le]; ring
  have m : y^2+y*x+x^2 < w^2+w*z+z^2 := by gcongr <;> omega
  have l' := Nat.mul_lt_mul_of_le_of_lt l m (show 0 < w-z by omega)
  omega

lemma sum_id (u v : ℕ) (h : v ≤ u) :
    (u+v)*(3*(u-v)^2+(u+v)^2) = 4*(u^3+v^3) := by zify [h]; ring

lemma diff_id (u v : ℕ) (h : v ≤ u) :
    (u-v)*(3*(u+v)^2+(u-v)^2) + 4*v^3 = 4*u^3 := by zify [h]; ring

lemma Edge.matches (h : Edge N x y z w) :
    Match N (y+z) (x+w) (face x y z w) ∧ Match N (y-x) (w-z) (face x y z w) ∧
    Match N (z-x) (w-y) (face x y z w) := by
  have ho := h.outer
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  refine ⟨⟨z-y,w-x,z,y,w,x,?_,?_,?_,?_,by omega,ho,by omega,by omega,by omega,by omega⟩,
    ⟨y+x,w+z,y,x,w,z,?_,Side.diff hxy.le,Side.diff hzw.le,?_,by omega,by omega,
      by omega,by omega,by omega,by omega⟩,
    ⟨z+x,w+y,z,x,w,y,?_,Side.diff (by omega),Side.diff (by omega),?_,by omega,by omega,
      by omega,by omega,by omega,by omega⟩⟩
  · ext; simp only [face,mem_insert,mem_singleton]; tauto
  · rw [add_comm y]; exact Side.sum hyz
  · rw [add_comm x]; exact Side.sum (by omega)
  · rw [add_comm y,add_comm x,sum_id _ _ hyz,sum_id _ _ (by omega),add_comm (z^3),← e,add_comm (x^3)]
  · ext; simp only [face,mem_insert,mem_singleton]; tauto
  · have := diff_id y x hxy.le; have := diff_id w z hzw.le; omega
  · ext; simp only [face,mem_insert,mem_singleton]; tauto
  · have := diff_id z x (by omega); have := diff_id w y (by omega); omega

lemma ratio_mul {T : ℕ} (h : A-B = T) (hp : 0 < T) : ratio A B * T.gcd A = A := by
  by_cases e : B ≤ A
  · rw [← h, Nat.gcd_self_sub_left e,Nat.gcd_comm B]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  · omega

lemma Edge.small_product (h : Edge N x y z w) :
    ratio (y+z) (x+w) * ratio (y-x) (w-z) * ratio (z-x) (w-y) ≤ 7*N^2 := by
  have ho := h.outer
  obtain ⟨hx,hxy,hyz,hzw,hw,e⟩ := h
  let T := (y+z)-(x+w)
  let U := y+z-x
  have hp : 0 < T := by unfold T; omega
  have hU : U ≤ 2*N := by unfold U; omega
  let J := U^2+U*w+w^2
  have hJ : J ≤ 7*N^2 := by
    unfold J
    calc
      _ ≤ (2*N)^2+(2*N)*N+N^2 := by gcongr
      _ = _ := by ring
  generalize hA : y+z = A
  generalize hB : y-x = C
  generalize hC : z-x = E
  have hid : 3*(A*C*E) = T*J := by
    rw [← hB,← hC,← hA]
    unfold T J U
    zify [show x ≤ z by omega,hxy.le,show x ≤ y+z by omega,ho.le] at e ⊢
    linear_combination e
  have ht : T ∣ 3*(A*C*E) := by rw [hid]; exact dvd_mul_right ..
  let G := (T.gcd A)*(T.gcd C)*(T.gcd E)
  have hg : T ∣ 3*G := by
    rw [show 3 * G = T.gcd A * (3 * (T.gcd C * T.gcd E)) by unfold G; ring,
      Nat.dvd_gcd_mul_iff_dvd_mul, show A * (3 * (T.gcd C * T.gcd E)) =
      T.gcd C * (A*3*T.gcd E) by ring, Nat.dvd_gcd_mul_iff_dvd_mul,
      ← mul_assoc C, Nat.dvd_mul_gcd_iff_dvd_mul]
    convert ht using 1; first | rfl | ring
  have hu : 0 < A := by omega
  have hv : 0 < C := by omega
  have hw' : 0 < E := by omega
  have gs : 0 < G := by unfold G; positivity
  apply le_of_mul_le_mul_right _ (show 0 < 3*G by positivity)
  calc
    _ = 3*(A*C*E) := by
      rw [show ratio A (x+w) * ratio C (w-z) * ratio E (w-y) * (3*G) =
        3*((ratio A (x+w)*T.gcd A)*(ratio C (w-z)*T.gcd C)*(ratio E (w-y)*T.gcd E)) by
          unfold G; ring]
      rw [ratio_mul (show A-(x+w) = T by unfold T; omega) hp,
          ratio_mul (show C-(w-z) = T by unfold T; omega) hp,
          ratio_mul (show E-(w-y) = T by unfold T; omega) hp]
    _ = J*T := hid.trans (mul_comm ..)
    _ ≤ _ := Nat.mul_le_mul hJ (Nat.le_of_dvd (by positivity) hg)

lemma Edge.cover (h : Edge N x y z w) (hp : Prim (face x y z w)) :
    ∃ r : ℕ, 0 < r ∧ r^3 ≤ 7*N^2 ∧ Covered N r (face x y z w) := by
  let A := ratio (y+z) (x+w)
  let C := ratio (y-x) (w-z)
  let E := ratio (z-x) (w-y)
  let r := min (min A C) E
  have hA : r ≤ A := (min_le_left ..).trans (min_le_left ..)
  have hC : r ≤ C := (min_le_left ..).trans (min_le_right ..)
  have hE : r ≤ E := min_le_right ..
  obtain ⟨e₁,e₂,e₃⟩ := h.matches
  have H : Covered N r (face x y z w) := by
    rcases min_choice (min A C) E with a | a
    · rcases min_choice A C with b | b
      · rw [show r = A from a.trans b]; exact e₁.cover hp
      · rw [show r = C from a.trans b]; exact e₂.cover hp
    · rw [show r = E from a]; exact e₃.cover hp
  refine ⟨r,?_,?_,H⟩
  · obtain ⟨s,hs,hr,_⟩ := H; exact hs.trans hr
  · calc r^3 = r*r*r := by ring
         _ ≤ A*C*E := Nat.mul_le_mul (Nat.mul_le_mul hA hC) hE
         _ ≤ _ := h.small_product

end CubeCount
