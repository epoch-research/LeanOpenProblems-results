import Submission.Scratch28.SlopeChart

/-! Quantitative boundary-cross-ratio reduction for real ordered slope quartets. -/
noncomputable section
open Finset
namespace E101Boundary

private theorem two_orientations {ι : Type*} (S : Finset ι) (v : ι → ℝ) :
    S.card^2 ≤ 2*∑ x ∈ S, ∑ y ∈ S, if v y ≤ v x then (1:ℕ) else 0 := by
  classical
  let p := fun x y => if v y ≤ v x then (1:ℕ) else 0
  change S.card ^ 2 ≤ 2 * ∑ x ∈ S, ∑ y ∈ S, p x y
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, (1 : ℕ) := by simp [sq]
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (p x y + p y x) := by
      gcongr with x hx y hy
      rcases le_total (v y) (v x) with h|h <;> simp [p, h]
    _ = (∑ x ∈ S, ∑ y ∈ S, p x y) + (∑ x ∈ S, ∑ y ∈ S, p y x) := by simp_rw [sum_add_distrib]
    _ = _ := by rw [sum_comm (f := fun x y => p y x)]; omega

/-- Interval pairs counted with a bounded number of entries per row and column. There is one
common threshold, namely an upper endpoint of one of the intervals, meeting a quadratic
fraction. Endpoint pairs are required to be distinct but the full families can be arbitrary. -/
theorem exists_threshold {ι : Type*} (S : Finset ι) (hn : S.Nonempty) (l r : ι → ℝ)
    (h : Set.InjOn (fun e => (l e,r e)) (S : Set ι)) (hlt : ∀ e ∈ S, l e < r e) :
    ∃ z ∈ S.image r, ∃ U ⊆ S,
      S.card^2 ≤ 2*(S.image l).card*(S.image r).card*U.card ∧
      ∀ e ∈ U, l e < z ∧ z ≤ r e := by
  classical
  let F := fun a => S.filter (l · = a)
  let T := fun z => S.filter (fun x => l x < z ∧ z ≤ r x)
  obtain ⟨z,hz,hmax⟩ := (S.image r).exists_max_image (fun c => (T c).card) (hn.image r)
  refine ⟨z,hz,T z,filter_subset ..,?_,fun e he => (mem_filter.mp he).2⟩
  have hrow (a) : Set.InjOn r ↑(F a) := fun e he f hf hef =>
    h (mem_filter.mp he).1 (mem_filter.mp hf).1
      (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) hef)
  let K := fun (e : ι) (z : ℝ) => if l e < z ∧ z ≤ r e then (1:ℕ) else 0
  have row_bound (a) : (F a).card^2 ≤ 2 * ∑ e ∈ F a, ∑ c ∈ S.image r, K e c := by
    apply (two_orientations (F a) r).trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro e he
    calc
      _ = ∑ f ∈ F a, K e (r f) := by
        apply sum_congr rfl
        intro f hf
        have hle : l e = l f := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
        simp only [K, hle, hlt f (mem_filter.mp hf).1, true_and]
      _ = ∑ c ∈ (F a).image r, K e c := (sum_image (hrow a)).symm
      _ ≤ _ := sum_le_sum_of_subset (image_subset_image (filter_subset ..))
  have hsum : S.card = ∑ a ∈ S.image l, (F a).card := card_eq_sum_card_fiberwise (fun _ hx => mem_image_of_mem l hx)
  have hsquare : S.card^2 ≤ (S.image l).card * ∑ a ∈ S.image l, (F a).card^2 := by
    rw [hsum]; exact sq_sum_le_card_mul_sum_sq
  have hbound : (∑ a ∈ S.image l, (F a).card^2) ≤ 2*((S.image r).card * (T z).card) := calc
    _ ≤ _ := sum_le_sum fun a _ => row_bound a
    _ = 2*∑ e ∈ S, ∑ c ∈ S.image r, K e c := by
      rw [←mul_sum, ←sum_fiberwise_of_maps_to (fun _ he => mem_image_of_mem l he)
        (fun e => ∑ c ∈ S.image r, K e c)]
    _ = 2*∑ c ∈ S.image r, (T c).card := by
      rw [sum_comm]
      simp [T,K]
    _ ≤ 2*((S.image r).card * (T z).card) := by
      apply Nat.mul_le_mul_left
      simpa using (sum_le_sum hmax : _ ≤ ∑ _ ∈ S.image r, (T z).card)
  exact hsquare.trans ((Nat.mul_le_mul_left _ hbound).trans_eq (by ring))

private theorem choose_color {ι A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → A) :
    ∃ c : A, ∃ t ⊆ s, t.Nonempty ∧ s.card ≤ Fintype.card A * t.card ∧ ∀ e ∈ t, f e=c := by
  classical
  let T := fun c => s.filter (f · = c)
  obtain ⟨c,_,hm⟩ := (univ : Finset A).exists_max_image (fun c => (T c).card) univ_nonempty
  have h : s.card ≤ Fintype.card A * (T c).card := calc
    _ = ∑ a : A, (T a).card := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : A, (T c).card := sum_le_sum hm
    _ = _ := by simp
  refine ⟨c,T c,filter_subset ..,?_,h,fun _ he => (mem_filter.mp he).2⟩
  by_contra! h0
  simp [h0] at h
  exact hs.ne_empty h

private def bigger (x : Fin 2 → ℝ) : Fin 2 := if x 0 ≤ x 1 then 1 else 0
private def smaller (x : Fin 2 → ℝ) : Fin 2 := if x 0 ≤ x 1 then 0 else 1
private lemma le_bigger (x : Fin 2 → ℝ) (i) : x i ≤ x (bigger x) := by
  fin_cases i
  · change x 0 ≤ _; unfold bigger; split <;> solve_by_elim [le_rfl, le_of_not_ge]
  · change x 1 ≤ _; unfold bigger; split <;> solve_by_elim [le_rfl, le_of_not_ge]
private lemma smaller_le (x : Fin 2 → ℝ) (i) : x (smaller x) ≤ x i := by
  fin_cases i
  · change _ ≤ x 0; unfold smaller; split <;> solve_by_elim [le_rfl, le_of_not_ge]
  · change _ ≤ x 1; unfold smaller; split <;> solve_by_elim [le_rfl, le_of_not_ge]

/-- With two radii much smaller than two other radii *at each event*, there is one global
zoom radius separating the two pairs with aperture `ε` on a quadratic-size subfamily. -/
theorem exists_two_by_two_zoom {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (A B : Fin 2 → ι → ℝ)
    (hf : ∀ e ∈ s, ∀ i, 0 < B i e)
    (hsmall : ∀ e ∈ s, ∀ i j, A i e ≤ ε^4 * B j e)
    (hinj : ∀ i j, Set.InjOn (fun e => (A i e,B j e)) ↑s)
    {N : ℕ} (ha : ∀ i, (s.image (A i)).card ≤ N) (hb : ∀ i, (s.image (B i)).card ≤ N) :
    ∃ R > 0, ∃ T ⊆ s, s.card^2 ≤ 64*N^2*T.card ∧
      ∀ e ∈ T, (∀ i, A i e ≤ ε*R) ∧ (∀ j, R ≤ ε*B j e) := by
  classical
  let cde := fun e => (bigger (A · e), smaller (B · e))
  obtain ⟨⟨i,j⟩,U,hUs,hU,hsize,hcode⟩ := choose_color s hs cde
  have hsize' : s.card ≤ 4 * U.card := by simpa using hsize
  have hle {e} (he : e ∈ U) (k) : A k e ≤ A i e := by
    have h : bigger (A · e) = i := congrArg Prod.fst (hcode e he)
    simpa only [h] using le_bigger (A · e) k
  have hge {e} (he : e ∈ U) (k) : B j e ≤ B k e := by
    have h : smaller (B · e) = j := congrArg Prod.snd (hcode e he)
    simpa only [h] using smaller_le (B · e) k
  have h4 : ε^4 < 1 := pow_lt_one₀ hε.le hε1 (by decide)
  obtain ⟨z,hz,V,hVU,hs2,hv⟩ := exists_threshold U hU (A i) (B j) ((hinj i j).mono hUs) (fun e he =>
    (hsmall e (hUs he) i j).trans_lt (by simpa using mul_lt_mul_of_pos_right h4 (hf e (hUs he) j)))
  obtain ⟨e₀,he₀,rfl⟩ := mem_image.mp hz
  let z := B j e₀
  have hz : 0 < z := hf e₀ (hUs he₀) j
  have hbig : s.card^2 ≤ 32*N^2*V.card := calc
    _ ≤ (4*U.card)^2 := Nat.pow_le_pow_left hsize' _
    _ = 16*U.card^2 := by ring
    _ ≤ 16*(2*(U.image (A i)).card*(U.image (B j)).card*V.card) := by gcongr
    _ ≤ 16*(2*N*N*V.card) := by
      gcongr <;> exact (card_le_card (image_subset_image hUs)).trans (by first | apply ha | apply hb)
    _ = _ := by ring
  let P := fun e => A i e ≤ ε^2*z
  let X := V.filter P
  let Y := V.filter (fun e => ¬P e)
  have hadd : X.card + Y.card = V.card := card_filter_add_card_filter_not ..
  have hadd' (t : Finset ι) (h : V.card ≤ 2*t.card) : s.card^2 ≤ 64*N^2*t.card :=
    hbig.trans ((Nat.mul_le_mul_left _ h).trans_eq (by ring))
  by_cases h : Y.card ≤ X.card
  · refine ⟨ε*z,mul_pos hε hz,X,((filter_subset ..).trans hVU).trans hUs,hadd' X (by omega),?_⟩
    intro e he
    obtain ⟨hev,hh⟩ := mem_filter.mp he
    have h1 : A i e ≤ ε^2*z := hh
    obtain ⟨_,h2⟩ := hv e hev
    exact ⟨fun k => (hle (hVU hev) k).trans (h1.trans_eq (by ring)),fun k =>
      mul_le_mul_of_nonneg_left (h2.trans (hge (hVU hev) k)) hε.le⟩
  · refine ⟨z/ε,div_pos hz hε,Y,((filter_subset ..).trans hVU).trans hUs,hadd' Y (by omega),?_⟩
    intro e he
    obtain ⟨hev,hh⟩ := mem_filter.mp he
    have h1 : ε^2*z < A i e := lt_of_not_ge hh
    obtain ⟨h2,_⟩ := hv e hev
    have h3 := hsmall e (hUs (hVU hev)) i j
    have h4 : z ≤ ε^2*B j e := by
      apply le_of_mul_le_mul_left (a := ε^2) _ (sq_pos_of_pos hε)
      nlinarith only [h1,h3]
    constructor
    · intro k; rw [mul_div_cancel₀ z hε.ne']; exact (hle (hVU hev) k).trans h2.le
    · intro k; rw [div_le_iff₀ hε]
      exact h4.trans ((mul_le_mul_of_nonneg_left (hge (hVU hev) k) (sq_nonneg ε)).trans_eq (by ring))

open E101SlopeChart

/-- Tolerance in the unordered ordered-shape test. Here h is the relative gap, eventually ε⁴. -/
def boundaryTolerance (h : ℝ) : ℝ := (h/(1+h))^2

lemma boundaryTolerance_pos {h : ℝ} (hh : 0 < h) : 0 < boundaryTolerance h := by
  unfold boundaryTolerance; positivity

lemma close_pair_or_middle {a b c d h : ℝ} (hh : 0 < h)
    (hab : a<b) (hbc : b<c) (hcd : c<d)
    (sh : shape a b c d ≤ boundaryTolerance h ∨ 1-shape a b c d ≤ boundaryTolerance h) :
    b-a ≤ h*(c-b) ∨ d-c ≤ h*(c-b) ∨ (c-b ≤ h*(b-a) ∧ c-b ≤ h*(d-c)) := by
  let g := b-a; let k := c-b; let l := d-c; let p := h/(1+h)
  change g ≤ h*k ∨ l ≤ h*k ∨ (k ≤ h*g ∧ k ≤ h*l)
  have hg : 0 < g := sub_pos.mpr hab
  have hk : 0 < k := sub_pos.mpr hbc
  have hl : 0 < l := sub_pos.mpr hcd
  have hp : 0 < p := div_pos hh (by linarith)
  have hp' : p ≤ 1 := (div_le_iff₀ (by linarith : 0<1+h)).mpr (by linarith)
  have hs : shape a b c d = (g/(g+k))*(l/(k+l)) := by
    unfold shape; rw [div_mul_div_comm]; congr 2 <;> simp [g,k,l]
  simp only [hs,boundaryTolerance] at sh
  rcases sh with h0|h1
  · by_contra! hnot
    obtain ⟨h₁,h₂,_⟩ := hnot
    have hA : p < g/(g+k) := (div_lt_div_iff₀ (by linarith : 0<1+h) (by linarith)).mpr (by nlinarith)
    have hB : p < l/(k+l) := (div_lt_div_iff₀ (by linarith : 0<1+h) (by linarith)).mpr (by nlinarith)
    exact (not_lt_of_ge h0) <| by simpa only [sq, p] using mul_lt_mul'' hA hB hp.le hp.le
  · have hu : 1-(g/(g+k))*(l/(k+l)) ≤ p := le_trans h1 (by change p^2≤p; nlinarith only [mul_le_mul_of_nonneg_left hp' hp.le])
    have ha : g/(g+k) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hb : l/(k+l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hap : 0 ≤ g/(g+k) := by positivity
    have hbp : 0 ≤ l/(k+l) := by positivity
    have h1' : 1-g/(g+k) ≤ p := by nlinarith only [hu,mul_le_mul_of_nonneg_left hb hap]
    have h2' : 1-l/(k+l) ≤ p := by nlinarith only [hu,mul_le_mul_of_nonneg_right ha hbp]
    have hid (x y : ℝ) (hxy : 0 < x+y) : 1 - x/(x+y) = y/(x+y) := by field_simp; ring
    rw [hid g k (by linarith), div_le_div_iff₀ (by linarith : 0<g+k) (by linarith : 0<1+h)] at h1'
    rw [add_comm k l, hid l k (by linarith), div_le_div_iff₀ (by linarith : 0<l+k) (by linarith : 0<1+h)] at h2'
    exact Or.inr (Or.inr ⟨by nlinarith only [h1'],by nlinarith only [h2']⟩)

/-- The near pair is one of the three adjacent slot pairs. -/
inductive Split
| left | middle | right
  deriving DecidableEq

instance : Fintype Split := ⟨{.left,.middle,.right}, by intro p; cases p <;> decide⟩

instance : Nonempty Split := ⟨.left⟩

def Split.near : Split → Fin 2 → Fin 4
| .left => ![0,1]
| .middle => ![1,2]
| .right => ![2,3]

def Split.far : Split → Fin 2 → Fin 4
| .left => ![2,3]
| .middle => ![0,3]
| .right => ![0,1]

def Split.probe (p : Split) (t u v : ℝ) : ℝ := match p with
| .left => t | .middle => u | .right => v

lemma Split.disjoint (p : Split) (i j : Fin 2) : p.near i ≠ p.far j := by cases p <;> fin_cases i <;> fin_cases j <;> decide
lemma Split.near_inj (p : Split) : Function.Injective p.near := by cases p <;> decide
lemma Split.far_inj (p : Split) : Function.Injective p.far := by cases p <;> decide
lemma card_split : Fintype.card Split = 3 := by decide

/-- At any ordered bounded-shape-defect quartet there is a choice among three globally
available probe points witnessing a near/far radius gap. -/
theorem gaps_for_probe {x : Fin 4 → ℝ} {t u v h : ℝ} (hh : 0<h)
    (ht : x 0<t) (ht' : t<x 1) (hu : x 1<u) (hu' : u<x 2) (hv : x 2<v) (hv' : v<x 3)
    (sh : shape (x 0) (x 1) (x 2) (x 3) ≤ boundaryTolerance h ∨
      1-shape (x 0) (x 1) (x 2) (x 3) ≤ boundaryTolerance h) :
    ∃ p : Split, ∀ i j, |x (p.near i)-p.probe t u v| ≤ h * |x (p.far j)-p.probe t u v| := by
  obtain hleft|hright|hmid := close_pair_or_middle hh (ht.trans ht') (hu.trans hu') (hv.trans hv') sh
  · refine ⟨.left, ?_⟩; intro i j
    have base : x 1-x 0 ≤ h*(x 2-t) := hleft.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    have base' : x 1-x 0 ≤ h*(x 3-t) := base.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    fin_cases i <;> fin_cases j <;> simp [Split.near,Split.far,Split.probe,
      abs_of_nonneg (show 0≤x 1-t by linarith),abs_of_nonneg (show 0≤x 2-t by linarith),
      abs_of_nonneg (show 0≤x 3-t by linarith),abs_of_nonpos (show x 0-t≤0 by linarith)] <;> linarith
  · refine ⟨.right, ?_⟩; intro i j
    have base : x 3-x 2 ≤ h*(v-x 1) := hright.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    have base' : x 3-x 2 ≤ h*(v-x 0) := base.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    fin_cases i <;> fin_cases j <;> simp [Split.near,Split.far,Split.probe,
      abs_of_nonpos (show x 1-v≤0 by linarith),abs_of_nonpos (show x 0-v≤0 by linarith),
      abs_of_nonpos (show x 2-v≤0 by linarith),abs_of_nonneg (show 0≤x 3-v by linarith)] <;> nlinarith
  · refine ⟨.middle, ?_⟩; intro i j
    have base : x 2-x 1 ≤ h*(u-x 0) := hmid.1.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    have base' : x 2-x 1 ≤ h*(x 3-u) := hmid.2.trans (mul_le_mul_of_nonneg_left (by linarith) hh.le)
    fin_cases i <;> fin_cases j <;> simp [Split.near,Split.far,Split.probe,
      abs_of_nonpos (show x 0-u≤0 by linarith),abs_of_nonpos (show x 1-u≤0 by linarith),
      abs_of_nonneg (show 0≤x 2-u by linarith),abs_of_nonneg (show 0≤x 3-u by linarith)] <;> nlinarith

/-- The boundary branch is normalized in the ORIGINAL affine plane. The output chart is the
single shear/dilation `(x,y) ↦ (x,(y−probe*x)/R)`, with two small slopes and two small
*reciprocal* slopes. All named far slopes are nonzero after the shear. -/
theorem exists_boundary_chart {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → Fin 4 → ℝ)
    (hinj : ∀ i j, i≠j → Set.InjOn (fun e => (x e i,x e j)) ↑s)
    {t u v ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (hord : ∀ e ∈ s, x e 0<t ∧ t<x e 1 ∧ x e 1<u ∧ u<x e 2 ∧ x e 2<v ∧ v<x e 3)
    (hbad : ∀ e ∈ s, shape (x e 0) (x e 1) (x e 2) (x e 3) ≤ boundaryTolerance (ε^4) ∨
        1-shape (x e 0) (x e 1) (x e 2) (x e 3) ≤ boundaryTolerance (ε^4))
    {N : ℕ} (hN : ∀ i, (s.image (fun e => x e i)).card ≤ N) :
    ∃ p : Split, ∃ R > 0, ∃ T ⊆ s, s.card^2 ≤ 576*N^2*T.card ∧
      ∀ e ∈ T, (∀ i, |(x e (p.near i)-p.probe t u v)/R| ≤ ε) ∧
      (∀ j, x e (p.far j)-p.probe t u v ≠ 0 ∧ |R/(x e (p.far j)-p.probe t u v)| ≤ ε) := by
  classical
  have hp (e) (he : e ∈ s) : ∃ p : Split, ∀ i j,
      |x e (p.near i)-p.probe t u v| ≤ ε^4*|x e (p.far j)-p.probe t u v| := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hord e he
    exact gaps_for_probe (pow_pos hε _) h1 h2 h3 h4 h5 h6 (hbad e he)
  let f := fun e => if he : e ∈ s then Classical.choose (hp e he) else .left
  obtain ⟨p,U,hUs,hU,hcnt,hr⟩ := choose_color s hs f
  have hcnt' : s.card ≤ 3 * U.card := by simpa only [card_split] using hcnt
  let c := p.probe t u v
  let A := fun i e => |x e (p.near i)-c|
  let B := fun i e => |x e (p.far i)-c|
  have sign (i : Fin 4) : (∀ e ∈ s, x e i < c) ∨ (∀ e ∈ s, c < x e i) := by
    cases p <;> fin_cases i <;>
      first | (left; intro e he; obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hord e he; dsimp [c,Split.probe]; linarith only [h1,h2,h3,h4,h5,h6]) |
              (right; intro e he; obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hord e he; dsimp [c,Split.probe]; linarith only [h1,h2,h3,h4,h5,h6])
  have noeq (e) (he : e∈s) (i) : x e i-c ≠ 0 := by rcases sign i with h|h <;> linarith [h e he]
  have cancel (e) (he : e∈s) (e') (he' : e'∈s) (i) (ha : |x e i-c| = |x e' i-c|) : x e i=x e' i := by
    rcases sign i with h|h
    · rw [abs_of_neg (sub_neg.mpr (h e he)),abs_of_neg (sub_neg.mpr (h e' he'))] at ha; linarith
    · rw [abs_of_pos (sub_pos.mpr (h e he)),abs_of_pos (sub_pos.mpr (h e' he'))] at ha; linarith
  have hsmall (e) (he : e∈U) (i j) : A i e ≤ ε^4*B j e := by
    have h := hr e he
    simp only [f, dif_pos (hUs he)] at h
    have h' := Classical.choose_spec (hp e (hUs he)) i j
    rw [h] at h'; exact h'
  have radcard (i) : (U.image (fun e => |x e i-c|)).card ≤ N := calc
    _ = ((U.image (fun e => x e i)).image (fun z => |z-c|)).card := by rw [image_image]; rfl
    _ ≤ _ := card_image_le.trans ((card_le_card (image_subset_image hUs)).trans (hN i))
  obtain ⟨R,hR,T,hTU,hsize,hthin⟩ := exists_two_by_two_zoom U hU hε hε1 A B
    (fun e he j => abs_pos.mpr (noeq e (hUs he) (p.far j))) hsmall
    (fun i j e he e' he' hh => hinj _ _ (p.disjoint i j) (hUs he) (hUs he') (Prod.ext
      (cancel e (hUs he) e' (hUs he') _ (congrArg Prod.fst hh))
      (cancel e (hUs he) e' (hUs he') _ (congrArg Prod.snd hh))))
    (fun i => radcard (p.near i)) (fun j => radcard (p.far j))
  refine ⟨p,R,hR,T,hTU.trans hUs,?_,?_⟩
  · calc
      _ ≤ (3*U.card)^2 := Nat.pow_le_pow_left hcnt' _
      _ = 9*U.card^2 := by ring
      _ ≤ 9*(64*N^2*T.card) := Nat.mul_le_mul_left _ hsize
      _ = _ := by ring
  · intro e he
    have h := hthin e he
    refine ⟨fun i => ?_,fun j => ⟨noeq e (hUs (hTU he)) (p.far j),?_⟩⟩
    · rw [abs_div,abs_of_pos hR,div_le_iff₀ hR]
      exact h.1 i
    · rw [abs_div,abs_of_pos hR,div_le_iff₀ (abs_pos.mpr (noeq e (hUs (hTU he)) (p.far j)))]
      exact h.2 j

/-- The same shear and positive dilation realize both output line equations. -/
theorem actual_equations {m b c R x y : ℝ} (hR : 0 < R) (h : y=m*x+b) :
    (y-c*x)/R = ((m-c)/R)*x + b/R ∧
    (m-c ≠ 0 → x = (R/(m-c))*((y-c*x)/R)-b/(m-c)) := by
  rw [h]; constructor
  · ring
  · intro hc; field_simp; ring

#print axioms exists_boundary_chart
#print axioms actual_equations

end E101Boundary
