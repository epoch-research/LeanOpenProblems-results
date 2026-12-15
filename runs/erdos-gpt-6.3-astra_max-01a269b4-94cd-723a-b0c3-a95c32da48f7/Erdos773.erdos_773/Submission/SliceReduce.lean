import Submission.WaveData

/-! # Passage from a hot lattice rotation to a single smooth slice -/

noncomputable section
open Filter Finset
namespace E773.LS
namespace SliceAux

variable {p : ZZ} {r k n m : ℕ}

/-! ### A unimodular basis adapted to the first projection -/

/-- Reduce the first Bézout coefficient modulo the second primitive coordinate. -/
lemma short_bezout {u v : ℤ} (hv : v ≠ 0) (hc : IsCoprime u v) :
    ∃ A B : ℤ, u*A + v*B = 1 ∧ |A| ≤ |v| ∧ |B| ≤ 1 + |u| := by
  obtain ⟨s,t,hst⟩ := hc
  let A := s % v
  let B := t + u * (s / v)
  have he : u*A + v*B = 1 := by
    dsimp [A,B]
    rw [Int.emod_def]
    linear_combination hst
  have ha : |A| ≤ |v| := by
    rw [abs_of_nonneg (Int.emod_nonneg s hv), ← Int.natCast_natAbs]
    exact (Int.emod_lt s hv).le
  refine ⟨A,B,he,ha,?_⟩
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hv)
  calc
    |v| * |B| = |1-u*A| := by rw [← abs_mul, show v*B = 1-u*A by linear_combination he]
    _ ≤ |(1:ℤ)| + |u*A| := abs_sub _ _
    _ ≤ |v| + |u| * |v| := by
      rw [abs_one, abs_mul]
      exact add_le_add (Int.one_le_abs hv) (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    _ = _ := by ring

structure Frame (p : ZZ) (r k : ℕ) where
  l : ℕ
  u : ℤ
  v : ℤ
  A : ℤ
  B : ℤ
  hr : 0 < r
  hp : p ∈ shell r
  hl : 0 < l
  hk : l ≤ k
  hc : p.1 = u * (l:ℤ)
  hd : p.2 = v * (l:ℤ)
  bez : u*A + v*B = 1
  hu : |u| ≤ 3*(r:ℤ)
  hv : |v| ≤ 3*(r:ℤ)
  hA : |A| ≤ 3*(r:ℤ)
  hB : |B| ≤ 3*(r:ℤ)

lemma coords_le (hp : p ∈ shell r) : |p.1| ≤ 2*(r:ℤ) ∧ |p.2| ≤ 2*(r:ℤ) := by
  obtain ⟨hc,hd⟩ := mem_box.mp (shell_subset_box _ hp)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using And.intro (mem_bs_abs.mp hc) (mem_bs_abs.mp hd)

lemma frame_exists (hr : 0 < r) (hp : Good r k p) : Nonempty (Frame p r k) := by
  have hd₀ : p.2 ≠ 0 := by
    intro hd
    have h := hp.2.2.2
    simp [pyW, hd] at h
    exact hr.ne' h
  have hl := Int.gcd_pos_of_ne_zero_right p.1 hd₀
  obtain ⟨u,v,hcop,hc,hd⟩ := Int.exists_gcd_one hl
  obtain ⟨A,B,hbez,hA,hB⟩ := short_bezout
    (left_ne_zero_of_mul (show v * (p.1.gcd p.2 : ℤ) ≠ 0 by rwa [← hd]))
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop)
  have aux (x : ℤ) : |x| ≤ |x * (p.1.gcd p.2 : ℤ)| := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast hl)
  obtain ⟨h1,h2⟩ := coords_le hp.1
  have hu := (aux u).trans (hc ▸ h1 : |u * (p.1.gcd p.2 : ℤ)| ≤ 2*(r:ℤ))
  have hv := (aux v).trans (hd ▸ h2 : |v * (p.1.gcd p.2 : ℤ)| ≤ 2*(r:ℤ))
  exact ⟨⟨_,u,v,A,B,hr,hp.1,hl,hp.2.1,hc,hd,hbez,by omega,by omega,by omega,by omega⟩⟩

namespace Frame
variable (w : Frame p r k)

def toAB (z : ZZ) : ZZ := (w.A*z.1 + w.v*z.2, w.B*z.1 - w.u*z.2)
def toJT (a : ZZ) : ZZ := (w.u*a.1 + w.v*a.2, w.B*a.1 - w.A*a.2)

lemma left_inv (z : ZZ) : w.toJT (w.toAB z) = z := by
  ext <;> simp only [toJT,toAB]
  · linear_combination z.1 * w.bez
  · linear_combination z.2 * w.bez

lemma right_inv (a : ZZ) : w.toAB (w.toJT a) = a := by
  ext <;> simp only [toAB,toJT]
  · linear_combination a.1 * w.bez
  · linear_combination a.2 * w.bez

lemma p1 (z : ZZ) : P1 p (w.toAB z) = (w.l:ℤ)*z.1 := by
  simp only [P1,toAB,w.hc,w.hd]
  linear_combination w.l * z.1 * w.bez

/-- The new coordinates of every contributing point lie in the row and column windows. -/
lemma in_rect (hn : n = r^2*m) {a : ZZ} (ha : a ∈ box (20*(r*m))) (hx : P1 p a ∈ bs n) :
    w.toJT a ∈ bs n ×ˢ bs (1000*n) := by
  refine mem_product.mpr ⟨mem_bs_abs.mpr ?_, mem_bs_abs.mpr ?_⟩
  · have h := mem_bs_abs.mp hx
    rw [← w.right_inv a, w.p1, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at h
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast w.hl : 1 ≤ (w.l:ℤ))) h
  · obtain ⟨ha₁,ha₂⟩ := mem_box.mp ha
    have mulBound {b x : ℤ} (hb : |b| ≤ 3*(r:ℤ)) (hx : x ∈ bs (20*(r*m))) :
        |b*x| ≤ 3*(r:ℤ)*(↑(20*(r*m)) : ℤ) := by
      rw [abs_mul]
      exact mul_le_mul hb (mem_bs_abs.mp hx) (abs_nonneg _) (by positivity)
    change |w.B*a.1-w.A*a.2| ≤ _
    refine (abs_sub _ _).trans ((add_le_add (mulBound w.hB ha₁) (mulBound w.hA ha₂)).trans ?_)
    rw [hn]
    push_cast
    linarith only [show (0:ℤ) ≤ (r:ℤ)^2*m by positivity]

end Frame

lemma sq_lower (hp : r ≤ max p.1.natAbs p.2.natAbs) : (r:ℤ)^2 ≤ pyU p := by
  have aux {x : ℤ} (hx : r ≤ x.natAbs) : (r:ℤ)^2 ≤ x^2 := by
    rw [sq_le_sq, abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs]
    exact_mod_cast hx
  rcases le_max_iff.mp hp with hc|hd
  · exact (aux hc).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (aux hd).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The second and third projections already restrict the original point to the box. -/
lemma in_box (hr : 0 < r) (hn : n = r^2*m) (hp : p ∈ shell r) {a : ZZ}
    (hy : P2 p a ∈ bs n) (hz : P3 p a ∈ bs n) : a ∈ box (20*(r*m)) := by
  have aux {x : ℤ} (hx : x ∈ bs n) : x^2 ≤ (n:ℤ)^2 :=
    sq_le_sq.mpr ((mem_bs_abs.mp hx).trans (le_abs_self _))
  have h : pyU a ≤ (↑(2*(r*m)) : ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℤ)^2 by positivity)
    calc
      _ ≤ pyU p * pyU a := mul_le_mul_of_nonneg_right (sq_lower (mem_shell.mp hp).1)
        (by unfold pyU; positivity)
      _ = P2 p a ^ 2 + P3 p a ^ 2 := (P1_sq_add_P4_sq p a).symm.trans (Pyth p a)
      _ ≤ (n:ℤ)^2 + (n:ℤ)^2 := add_le_add (aux hy) (aux hz)
      _ ≤ (2*(n:ℤ))^2 := by linarith only [sq_nonneg (n:ℤ)]
      _ = _ := by rw [hn]; push_cast; ring
  refine mem_box_max.mpr (le_trans (b := 2*(r*m)) ?_ (by omega))
  exact_mod_cast le_of_sq_le_sq ((sq_lower (p:=a) le_rfl).trans h) (by positivity)

/-- Reindex just the nonzero terms. In particular there are no boundary terms. -/
lemma Frame.reindex (w : Frame p r k) (hn : n = r^2*m) {v f g h : Fn}
    (hv : Supported n v) (hf : Supported n f) (hg : Supported n g) :
    raw (20*(r*m)) p v f g h =
      ∑ z ∈ bs n ×ˢ bs (1000*n), term4 v f g h p (w.toAB z) := by
  unfold raw
  symm
  refine sum_bij_ne_zero (fun z _ _ => w.toAB z) ?_ ?_ ?_ (fun _ _ _ => rfl)
  · intro z _ hz
    refine in_box w.hr hn w.hp ?_ ?_
    · by_contra h'; simp [term4, hf _ h'] at hz
    · by_contra h'; simp [term4, hg _ h'] at hz
  · intro z _ _ z' _ _ hzz
    exact Function.LeftInverse.injective w.left_inv hzz
  · intro a ha hne
    have hx : P1 p a ∈ bs n := by
      by_contra h'; simp [term4, hv _ h'] at hne
    exact ⟨w.toJT a, w.in_rect hn ha hx, by rw [w.right_inv]; exact hne, w.right_inv a⟩

/-! ### Linear projections and separation of the phases -/

variable {f g h : Wave} {F G H : ℝ}

def lin (a : ZZ) (x y : ℝ) : ℝ := a.1*x + a.2*y

def Frame.coeff (w : Frame p r k) (P : ZZ → ZZ → ℤ) : ZZ :=
  (P p (w.A,w.B), P p (w.v,-w.u))

lemma Frame.projections (w : Frame p r k) (j t : ℤ) :
    (P2 p (w.toAB (j,t)) : ℝ) = lin (w.coeff P2) j t ∧
    (P3 p (w.toAB (j,t)) : ℝ) = lin (w.coeff P3) j t ∧
    (P4 p (w.toAB (j,t)) : ℝ) = lin (w.coeff P4) j t := by
  simp only [lin, coeff, toAB, P2, P3, P4]
  push_cast
  constructor
  · ring
  constructor <;> ring

lemma lin_div (a : ZZ) (x y n : ℝ) : lin a x y / n = lin a (x/n) (y/n) := by
  rw [lin, add_div, mul_div_assoc, mul_div_assoc, lin]

/-- Separate the pure row phase from the quadratic and mixed terms in the column. -/
def make (l : ℕ) (a b c : ZZ) (f g h : Wave) : Slice where
  d := l
  ρ := h.a*(c.1:ℝ)^2 - f.a*(a.1:ℝ)^2 - g.a*(b.1:ℝ)^2
  σ := h.b*c.1 - f.b*a.1 - g.b*b.1
  lam := h.a*(c.2:ℝ)^2 - f.a*(a.2:ℝ)^2 - g.a*(b.2:ℝ)^2
  μ := 2*(h.a*c.1*c.2 - f.a*a.1*a.2 - g.a*b.1*b.2)
  ν := h.b*c.2 - f.b*a.2 - g.b*b.2
  env x y := star (f.env (lin a x y)) * star (g.env (lin b x y)) * h.env (lin c x y)

lemma phase_eq (l : ℕ) (a b c : ZZ) (f g h : Wave) (j t : ℝ) :
    let s := make l a b c f g h
    s.ρ*j^2 + s.σ*j + (s.lam*t^2 + (s.μ*j+s.ν)*t) =
       (h.a * lin c j t ^ 2 + h.b * lin c j t) -
       (f.a * lin a j t ^ 2 + f.b * lin a j t) -
       (g.a * lin b j t ^ 2 + g.b * lin b j t) := by
  dsimp [make,lin]
  ring

lemma phase_product {x y z u w : ℝ} (hu : u+w = z-x-y) (v F G H : ℂ) :
    v * star (e x * F) * star (e y * G) * (e z * H) =
      v * e u * (e w * (star F * star G * H)) := by
  rw [star_mul', star_mul']
  calc
    _ = v * (e z * star (e x) * star (e y)) * (star F * star G * H) := by ring
    _ = _ := by rw [← e_sub, ← e_sub, ← hu, e_add]; ring

def Frame.slice (w : Frame p r k) (f g h : Wave) :=
  make w.l (w.coeff P2) (w.coeff P3) (w.coeff P4) f g h

lemma Frame.term_eq (w : Frame p r k) (n : ℕ) (v : Fn) (f g h : Wave) (j t : ℤ) :
    let s := w.slice f g h
    term4 v (f.fn n) (g.fn n) (h.fn n) p (w.toAB (j,t)) =
      v ((s.d:ℤ)*j) * e (s.ρ * (j:ℝ)^2 + s.σ * j) *
        (e (s.lam * (t:ℝ)^2 + (s.μ * j + s.ν) * t) * s.env ((j:ℝ)/n) ((t:ℝ)/n)) := by
  obtain ⟨ha,hb,hc⟩ := w.projections j t
  simp only [term4, Wave.fn, w.p1, ha, hb, hc, lin_div]
  exact phase_product (phase_eq _ _ _ _ f g h j t) _ _ _ _

lemma wave_support (hf : f.Ok r 40 F) (hn : 0 < n) : Supported n (f.fn n) := by
  intro x hx
  have hx' : (n:ℤ) < |x| := lt_of_not_ge (mt mem_bs_abs.mpr hx)
  have h : 1 < |(x:ℝ) / n| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)), one_lt_div (by positivity)]
    exact_mod_cast hx'
  rw [Wave.fn, hf.2.2.2 _ h, mul_zero]

lemma Frame.raw_eq (w : Frame p r k) (hn : n = r^2*m) (hn₀ : 0 < n)
    {v : Fn} (hv : Supported n v) (hf : f.Ok r 40 F) (hg : g.Ok r 40 G) (h : Wave) :
    raw (20*(r*m)) p v (f.fn n) (g.fn n) (h.fn n) = (w.slice f g h).trans n v := by
  rw [w.reindex hn hv (wave_support hf hn₀) (wave_support hg hn₀), sum_product, Slice.trans]
  refine sum_congr rfl fun j _ => ?_
  rw [Slice.row, mul_sum]
  exact sum_congr rfl fun t _ => w.term_eq n v f g h j t

/-! ### Quantitative bounds for the envelope -/

def Small (r : ℕ) (a : ZZ) : Prop :=
  |a.1| ≤ 12*(r:ℤ)^2 ∧ |a.2| ≤ 12*(r:ℤ)^2

lemma projections_small (hp : p ∈ shell r) {a : ZZ} (ha : |a.1| ≤ 3*(r:ℤ))
    (hb : |a.2| ≤ 3*(r:ℤ)) : |P2 p a| ≤ 12*(r:ℤ)^2 ∧
    |P3 p a| ≤ 12*(r:ℤ)^2 ∧ |P4 p a| ≤ 12*(r:ℤ)^2 := by
  obtain ⟨hc,hd⟩ := coords_le hp
  have aux {x y : ℤ} (hx : |x| ≤ 3*(r:ℤ)) (hy : |y| ≤ 3*(r:ℤ)) :
      |p.1*x| + |p.2*y| ≤ 12*(r:ℤ)^2 := by
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hc hx (abs_nonneg _) (by positivity))
      (mul_le_mul hd hy (abs_nonneg _) (by positivity))).trans_eq ?_
    ring
  exact ⟨(abs_sub _ _).trans (aux ha hb), (abs_add_le _ _).trans (aux hb ha),
    (abs_sub _ _).trans (aux hb ha)⟩

lemma Frame.small (w : Frame p r k) : Small r (w.coeff P2) ∧ Small r (w.coeff P3) ∧
    Small r (w.coeff P4) := by
  obtain ⟨h₂,h₃,h₄⟩ := projections_small (a:=(w.A,w.B)) w.hp w.hA w.hB
  obtain ⟨h₂',h₃',h₄'⟩ := projections_small (a:=(w.v,-w.u)) w.hp w.hv
    (by rw [abs_neg]; exact w.hu)
  exact ⟨⟨h₂,h₂'⟩,⟨h₃,h₃'⟩,⟨h₄,h₄'⟩⟩

lemma lin_lip {a : ZZ} (ha : Small r a) (x x' y y' : ℝ) :
    |lin a x y - lin a x' y'| ≤ 12*(r:ℝ)^2*(|x-x'| + |y-y'|) := by
  have h₁ : |(a.1:ℝ)| ≤ 12*(r:ℝ)^2 := by exact_mod_cast ha.1
  have h₂ : |(a.2:ℝ)| ≤ 12*(r:ℝ)^2 := by exact_mod_cast ha.2
  rw [show lin a x y - lin a x' y' = a.1*(x-x') + a.2*(y-y') by unfold lin; ring, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

lemma wave_lip {a : ZZ} (ha : Small r a) (hf : f.Ok r 40 F) (x x' y y' : ℝ) :
    ‖f.env (lin a x y) - f.env (lin a x' y')‖ ≤ F * (12*(r:ℝ)^42*(|x-x'| + |y-y'|)) := by
  have : 0 ≤ F := zero_le_one.trans hf.1
  refine (hf.2.2.1 _ _).trans ((mul_le_mul_of_nonneg_left (lin_lip ha x x' y y')
    (by positivity)).trans_eq ?_)
  ring

lemma triple_lip {u u' v v' w w' : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hu : ‖u‖ ≤ F) (hv : ‖v‖ ≤ G) (hv' : ‖v'‖ ≤ G) (hw' : ‖w'‖ ≤ H)
    (hdu : ‖u-u'‖ ≤ F*d) (hdv : ‖v-v'‖ ≤ G*d) (hdw : ‖w-w'‖ ≤ H*d) :
    ‖star u * star v * w - star u' * star v' * w'‖ ≤ 3*(F*G*H)*d := by
  have hF : 0 ≤ F := (norm_nonneg _).trans hu
  have hG : 0 ≤ G := (norm_nonneg _).trans hv
  have hH : 0 ≤ H := (norm_nonneg _).trans hw'
  rw [show star u * star v * w - star u' * star v' * w' =
    star u * star v * (w-w') + star u * star (v-v') * w' + star (u-u') * star v' * w' by
      rw [star_sub, star_sub]; ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_mul, norm_star]
  calc
    _ ≤ F*G*(H*d) + F*(G*d)*H + F*d*G*H := by gcongr
    _ = _ := by ring

lemma Frame.env_lip (w : Frame p r k) (hf : f.Ok r 40 F) (hg : g.Ok r 40 G)
    (hh : h.Ok r 40 H) (x x' y y' : ℝ) :
    ‖(w.slice f g h).env x y - (w.slice f g h).env x' y'‖ ≤
      36*(F*G*H)*(r:ℝ)^42*(|x-x'| + |y-y'|) := by
  obtain ⟨ha,hb,hc⟩ := w.small
  refine (triple_lip (by positivity) (hf.2.1 _) (hg.2.1 _) (hg.2.1 _) (hh.2.1 _)
    (wave_lip ha hf x x' y y') (wave_lip hb hg x x' y y') (wave_lip hc hh x x' y y')).trans_eq ?_
  ring

/-- The last projection has large slope in the column direction. -/
lemma Frame.slope (w : Frame p r k) : (r:ℝ)^2 ≤ w.l * |((w.coeff P4).2:ℝ)| := by
  have he : (w.l:ℤ) * (w.coeff P4).2 = -pyU p := by
    simp only [coeff,P4,pyU,w.hc,w.hd]
    ring
  have hs : (r:ℤ)^2 ≤ (w.l:ℤ) * |(w.coeff P4).2| := by
    calc
      _ ≤ pyU p := sq_lower (mem_shell.mp w.hp).1
      _ ≤ |pyU p| := le_abs_self _
      _ = |(w.l:ℤ) * (w.coeff P4).2| := by rw [he, abs_neg]
      _ = _ := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hs

/-- This support estimate holds even for real, not just lattice, row arguments. -/
lemma Frame.active (w : Frame p r k) (hn : n = r^2*m) (hn₀ : 0 < n) (hh : h.Ok r 40 H)
    (x : ℝ) (t t' : ℤ) (ht : (w.slice f g h).env x ((t:ℝ)/n) ≠ 0)
    (ht' : (w.slice f g h).env x ((t':ℝ)/n) ≠ 0) : |(t:ℝ)-t'| ≤ 2*w.l*(m:ℝ) := by
  let c := w.coeff P4
  have aux (y : ℝ) (hy : (w.slice f g h).env x y ≠ 0) : |lin c x y| ≤ 1 := by
    by_contra! hno
    exact hy (by simp only [slice,make,hh.2.2.2 _ hno,mul_zero,c])
  have hs : |lin c x ((t:ℝ)/n) - lin c x ((t':ℝ)/n)| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (aux _ ht) (aux _ ht')).trans_eq (by norm_num))
  have hpos : 0 < (n:ℝ) := by positivity
  rw [lin, lin, add_sub_add_left_eq_sub, ← mul_sub, ← sub_div, ← mul_div_assoc, abs_div,
    abs_mul, abs_of_pos hpos, div_le_iff₀ hpos] at hs
  have hr := w.hr
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2 by positivity)
  calc
    _ ≤ (w.l * |(c.2:ℝ)|) * |(t:ℝ)-t'| := mul_le_mul_of_nonneg_right w.slope (abs_nonneg _)
    _ ≤ (w.l:ℝ) * (2*n) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [hn]; push_cast; ring

lemma Frame.ok (w : Frame p r k) (hn : n = r^2*m) (hn₀ : 0 < n)
    (hf : f.Ok r 40 F) (hg : g.Ok r 40 G) (hh : h.Ok r 40 H) :
    (w.slice f g h).Ok r n m (36*(F*G*H) + 2*k) := by
  have hF : 0 ≤ F := zero_le_one.trans hf.1
  have hG : 0 ≤ G := zero_le_one.trans hg.1
  have hH : 0 ≤ H := zero_le_one.trans hh.1
  have hone : 1 ≤ F*G*H := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hf.1 hg.1) hh.1
  have he : F*G*H ≤ 36*(F*G*H) + 2*k := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hk : (w.l:ℝ) ≤ k := by exact_mod_cast w.hk
  have hK : 2*(w.l:ℝ) ≤ 36*(F*G*H) + 2*k := by linarith
  refine ⟨hone.trans he, w.hl, show (w.l:ℝ) ≤ _ by linarith [Nat.cast_nonneg (α:=ℝ) w.l],
    ?_, ?_, ?_⟩
  · intro x y
    simp only [slice, make, norm_mul, norm_star]
    refine le_trans ?_ he
    exact mul_le_mul (mul_le_mul (hf.2.1 _) (hg.2.1 _) (norm_nonneg _) hF)
      (hh.2.1 _) (norm_nonneg _) (mul_nonneg hF hG)
  · intro x x' y y'
    refine (w.env_lip hf hg hh x x' y y').trans ?_
    have hr : 1 ≤ (r:ℝ) := by exact_mod_cast w.hr
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_right₀ hr (by decide)) (by positivity) (by positivity)) (by positivity)
  · intro x t t' ht ht'
    exact (w.active hn hn₀ hh x t t' ht ht').trans (mul_le_mul_of_nonneg_right hK (by positivity))

end SliceAux

/-- One hot coefficient, in adapted coordinates, gives a large smooth slice. -/
theorem reduce_smooth [Scale] {v : Fam} {f g h : ℕ → Wave} (hv : Ltwo v)
    (hf : Smooth 40 f) (hg : Smooth 40 g) (hh : Smooth 40 h)
    (hb : Hot v (wave f) (wave g) (wave h)) : ∃ s : ℕ → Slice, Nice s ∧ Large v s := by
  obtain ⟨S,K,hK,hS,hb⟩ := hb
  have hs : ∀ᶠ i in U, ∃ p, p ∈ S i := by
    by_contra hs
    have hz : sz S = 0 := by
      to_ev
      filter_upwards [ev_not.mpr hs] with i hi
      simp [Finset.not_nonempty_iff_eq_empty.mp hi]
    apply hS.not_tiny not_tiny_qH
    rw [hz]
    exact tiny_zero
  obtain ⟨p,hp⟩ := ev_ex.mp hs
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  obtain ⟨H,hH,hh⟩ := hh
  let L i := 36*(F i*G i*H i) + 2*K i
  have hm : Mild (val L) :=
    ((mild_num 36).mul ((hF.mul hG).mul hH)).add ((mild_num 2).mul hK)
  have hslice : ∀ᶠ i in U, ∃ s : Slice, s.Ok (R i) (N i) (M i) (L i) ∧
      (N i:ℝ) * M i ≤ K i * ‖s.trans (N i) (v i)‖ := by
    filter_upwards [R_pos,N_pos,hp,hb,hv.1,hf,hg,hh] with i hr hn₀ hpi hb' hv' hf' hg' hh'
    obtain ⟨hgood,hlarge⟩ := hb' (p i) hpi
    obtain ⟨w⟩ := SliceAux.frame_exists hr hgood
    have hn : N i = R i ^ 2 * M i := N_eq i
    refine ⟨w.slice (f i) (g i) (h i), w.ok hn hn₀ hf' hg' hh', ?_⟩
    have hscale : (N i:ℝ) * M i = (spanR i:ℝ)^2 := by
      rw [hn, spanR]; push_cast; ring
    rw [hscale, ← w.raw_eq hn hn₀ hv' hf' hg' (h i)]
    exact hlarge
  let _ : Nonempty Slice := ⟨⟨0,0,0,0,0,0,fun _ _ => 0⟩⟩
  obtain ⟨s,hslice⟩ := ev_ex.mp hslice
  refine ⟨s, ⟨L,hm,hslice.mono fun _ hi => hi.1⟩, ?_⟩
  apply SLe.intro hK (mul_nonneg nH_pos.le mH_pos.le)
  to_ev
  exact hslice.mono fun _ hi => hi.2

end E773.LS
