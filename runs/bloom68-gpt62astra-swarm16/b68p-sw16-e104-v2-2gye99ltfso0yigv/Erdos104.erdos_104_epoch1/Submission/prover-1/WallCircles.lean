import Submission.WallCuts
noncomputable section
namespace WallCircles
open WallStrands QuadStrands WallCuts Finset
attribute [local instance low] Classical.propDecidable
abbrev Pt := ℝ × ℝ
def sqGap (a b : Pt) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2
def On (a q : Pt) : Prop := sqGap a q = 1
theorem on_comm {a b : Pt} : On a b ↔ On b a := by
  unfold On sqGap
  constructor <;> intro h <;> linear_combination h
def dir (h : ℝ) : Pt := ((1-h^2)/(1+h^2), (2*h)/(1+h^2))
def center (a : Pt) (h : ℝ) : Pt := a + dir h
def height (a q : Pt) : ℝ := (q.2-a.2)/(1+q.1-a.1)
def NotPole (a q : Pt) : Prop := 1+q.1-a.1 ≠ 0
theorem center_unit (a : Pt) (h : ℝ) : On a (center a h) := by
  have hne : 1+h^2 ≠ 0 := by positivity
  simp only [On, sqGap, center, Prod.fst_add, Prod.snd_add, dir]
  field_simp [hne]; ring
theorem center_notPole (a : Pt) (h : ℝ) : NotPole a (center a h) := by
  have hne : 1+h^2 ≠ 0 := by positivity
  simp only [NotPole, center, Prod.fst_add, dir]
  field_simp [hne]; ring_nf; norm_num; exact hne
theorem height_center (a : Pt) (h : ℝ) : height a (center a h) = h := by
  have hpos : 1+h^2 ≠ 0 := by positivity
  have hn := center_notPole a h
  unfold height; rw [div_eq_iff hn]
  simp only [center, Prod.fst_add, Prod.snd_add, dir]; field_simp [hpos]; ring
theorem center_height {a q : Pt} (ha : On a q) (hn : NotPole a q) : center a (height a q) = q := by
  let x := q.1-a.1; let y := q.2-a.2
  have hxy : x^2+y^2 = 1 := by dsimp [x,y]; unfold On sqGap at ha; linear_combination ha
  have he : 1+x ≠ 0 := by dsimp [x]; unfold NotPole at hn; exact (by convert hn using 1; ring)
  have h1 : 1+(y/(1+x))^2 ≠ 0 := by positivity
  have hd : height a q = y/(1+x) := by simp only [height,x,y]; ring_nf
  have hx : (dir (height a q)).1 = x := by
    rw [hd]; change (1-_) / (1+_) = x
    rw [div_eq_iff h1]; field_simp [he]; linear_combination -(x+1)*hxy
  have hy : (dir (height a q)).2 = y := by
    rw [hd]; change (2*_) / (1+_) = y
    rw [div_eq_iff h1]; field_simp [he]; linear_combination -y*hxy
  exact Prod.ext (by change a.1+_ = q.1; rw [hx]; dsimp [x]; ring)
    (by change a.2+_ = q.2; rw [hy]; dsimp [y]; ring)
theorem center_of_pole {a q : Pt} (hq : On a q) (hp : ¬NotPole a q) : q = (a.1-1, a.2) := by
  change ¬(1+q.1-a.1 ≠ 0) at hp
  have hx : q.1 = a.1-1 := by by_contra h; exact hp (by intro hh; apply h; linarith)
  have hxy := hq; change (a.1-q.1)^2+(a.2-q.2)^2=1 at hxy
  exact Prod.ext hx (by rw [hx] at hxy; nlinarith [sq_nonneg (a.2-q.2)])
private def aff (a : Pt) : ℂ := ⟨a.1,a.2⟩
private def bar (a : Pt) : ℂ := ⟨a.1,-a.2⟩
private theorem affInj : Function.Injective aff := fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
private theorem barInj : Function.Injective bar := fun _ _ h =>
  Prod.ext (congrArg Complex.re h) (neg_inj.mp (congrArg Complex.im h))
private theorem onSplit {a q : Pt} (h : On a q) : (aff q-aff a)*(bar q-bar a) = 1 := by
  apply Complex.ext <;> simp [aff,bar,Complex.mul_re,Complex.mul_im]
  · unfold On sqGap at h; linear_combination h
  · ring
theorem center_alternative {a z q r : Pt} (haz : a ≠ z) (hq : On a q) (hz : On z q)
    (hr : On a r) (hs : On z r) : q = r ∨ q = a+z-r := by
  have hh : (aff q-aff r)*(aff q+aff r-aff a-aff z)*(bar a-bar z) = 0 := by
    linear_combination (aff q-aff a)*(onSplit hz) - (aff q-aff z)*(onSplit hq)
      - (aff r-aff a)*(onSplit hs) + (aff r-aff z)*(onSplit hr)
  rcases (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (barInj.ne haz))))
    with h | h
  · exact Or.inl (affInj (sub_eq_zero.mp h))
  · refine Or.inr (affInj ?_)
    change aff q = aff a + aff z - aff r
    linear_combination h
theorem centers_cover {a z : Pt} (haz : a ≠ z) : ∃ Q : Finset Pt, Q.card ≤ 2 ∧
    ∀ q, On a q → On z q → q ∈ Q := by
  by_cases hn : ∃ r, On a r ∧ On z r
  · obtain ⟨r,hr,hz⟩ := hn
    exact ⟨{r,a+z-r}, card_le_two, fun q hq hs => by
      simpa only [mem_insert, mem_singleton] using center_alternative haz hq hs hr hz⟩
  · exact ⟨∅, by simp, fun q hq hz => (hn ⟨q,hq,hz⟩).elim⟩
namespace P
open MvPolynomial
private def dx (z : Pt) : Poly := X 0 - C z.1
private def dy (z : Pt) : Poly := X 1 - C z.2
private theorem deg_dx (z : Pt) : (dx z).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)
private theorem deg_dy (z : Pt) : (dy z).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by simp)
def d2 (z : Pt) : Poly := dx z ^ 2 + dy z ^ 2
private def pA (z : Pt) : Poly := d2 z - C 2 * dx z
private def pB (z : Pt) : Poly := C 4 * dy z
private def pC (z : Pt) : Poly := d2 z + C 2 * dx z
private def pΔ (z : Pt) : Poly := pB z ^ 2 - C 4 * pA z * pC z
def circle (q : Pt) : Poly := d2 q - 1
theorem deg_d2 (z : Pt) : (d2 z).totalDegree ≤ 2 := (totalDegree_add _ _).trans <|
  max_le ((totalDegree_pow _ _).trans (by have := deg_dx z; omega))
    ((totalDegree_pow _ _).trans (by have := deg_dy z; omega))
private theorem const_mul_le (k : ℝ) (p : Poly) : (MvPolynomial.C k * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (MvPolynomial.C k) p
private theorem deg_A (z : Pt) : (pA z).totalDegree ≤ 2 := (totalDegree_sub _ _).trans <|
  max_le (deg_d2 z) (by have := const_mul_le 2 (dx z); have := deg_dx z; omega)
private theorem deg_B (z : Pt) : (pB z).totalDegree ≤ 2 :=
  (const_mul_le ..).trans ((deg_dy z).trans (by decide))
private theorem deg_C (z : Pt) : (pC z).totalDegree ≤ 2 := (totalDegree_add _ _).trans <|
  max_le (deg_d2 z) (by have := const_mul_le 2 (dx z); have := deg_dx z; omega)
private theorem deg_Δ (z : Pt) : (pΔ z).totalDegree ≤ 4 := (totalDegree_sub _ _).trans <|
  max_le ((totalDegree_pow _ _).trans (by have := deg_B z; omega)) ((totalDegree_mul ..).trans
    (Nat.add_le_add ((const_mul_le ..).trans (deg_A z)) (deg_C z)))
theorem deg_circle (z : Pt) : (circle z).totalDegree ≤ 2 := (totalDegree_sub _ _).trans <|
  max_le (deg_d2 z) (by simp)
@[simp] theorem read_circle_iff (a q : Pt) : read (circle q) a = 0 ↔ On a q := by
  simp [WallCuts.read,circle,d2,dx,dy,On,sqGap,sub_eq_zero]
end P
def A (z a : Pt) := sqGap a z - 2*(a.1-z.1)
def B (z a : Pt) := 4*(a.2-z.2)
def C (z a : Pt) := sqGap a z + 2*(a.1-z.1)
private theorem read_A (a z : Pt) : read (P.pA z) a = A z a := by
  simp [P.pA,WallCuts.read,P.d2,P.dx,P.dy,A,sqGap]
private theorem read_Δ (a z : Pt) : read (P.pΔ z) a = B z a ^ 2 - 4*A z a*C z a := by
  simp [P.pΔ,P.pA,P.pB,P.pC,WallCuts.read,P.d2,P.dx,P.dy,A,B,C,sqGap]
private theorem eval_quad (a z : Pt) (h : ℝ) : A z a*h^2 + B z a*h + C z a =
    (sqGap z (center a h)-1)*(1+h^2) := by
  dsimp [A,B,C,sqGap,center,dir]
  have hd : 1+h^2 ≠ 0 := by positivity
  field_simp [hd]; ring
private theorem notall_iff (a z : Pt) : ¬(A z a=0 ∧ B z a=0 ∧ C z a=0) ↔ a ≠ z := by
  have h (ha : A z a = 0) (hb : B z a = 0) (hc : C z a = 0) : a = z := by
    unfold A B C at *; exact Prod.ext (by linarith) (by linarith)
  exact ⟨fun H he => H (by subst z; simp [A,B,C,sqGap]), fun H hh => H (h hh.1 hh.2.1 hh.2.2)⟩
theorem root_iff (c : Chart) (z : Pt) (t h : ℝ) :
    IsRootAt (A z ∘ c.γ) (B z ∘ c.γ) (C z ∘ c.γ) t h ↔ c.γ t ≠ z ∧ On z (center (c.γ t) h) := by
  have hd : 1+h^2 ≠ 0 := by positivity
  simp only [IsRootAt,Function.comp_apply, notall_iff, eval_quad, mul_eq_zero, hd, or_false,
    sub_eq_zero, On]
theorem exists_raw (c : Chart) (D : ℕ) (hc : Controlled c D) (z : Pt) :
    ∃ F : Family c (A z ∘ c.γ) (B z ∘ c.γ) (C z ∘ c.γ), F.branches.card ≤ 8*cutBound D 4 + 2 := by
  apply exists_family_of_two_cuts
  · apply Continuous.comp_continuousOn _ c.continuousOn; unfold A sqGap; fun_prop
  · apply Continuous.comp_continuousOn _ c.continuousOn; unfold B; fun_prop
  · apply Continuous.comp_continuousOn _ c.continuousOn; unfold C sqGap; fun_prop
  · simpa only [read_A, Function.comp_def] using hc (P.pA z) 4 ((P.deg_A z).trans (by decide))
  · change ZeroOrCuts c.I _ (fun t => B z (c.γ t)^2 - 4*A z (c.γ t)*C z (c.γ t))
    simpa only [read_Δ] using hc (P.pΔ z) 4 (P.deg_Δ z)
end WallCircles
