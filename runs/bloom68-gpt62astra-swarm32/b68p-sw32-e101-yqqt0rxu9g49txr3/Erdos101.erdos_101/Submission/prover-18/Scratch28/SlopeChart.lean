import Mathlib

/-!
# One common projective chart for a dense family of ordered, nonboundary quartets

This is an elementary finite normalization lemma. Pair-injectivity prevents normalized quartet
spans from dispersing between scales. No assumption on the original diameter, gaps between
slots or individual slope spacings is imposed.
-/

noncomputable section

open Finset

namespace E101SlopeChart

/-- Some row of a linear bipartite edge relation has a two-hop edge neighborhood of relative
size at least the square of the overall edge density. Kept edges have a common column with an
edge of the chosen row. -/
theorem exists_two_hop {E L R : Type*} [DecidableEq L] [DecidableEq R]
    (s : Finset E) (hs : s.Nonempty) (l : E → L) (r : E → R)
    (hinj : Set.InjOn (fun e => (l e, r e)) (s : Set E)) :
    ∃ p ∈ s.image l, ∃ t ⊆ s,
      s.card ^ 2 ≤ (s.image l).card * (s.image r).card * t.card ∧
      ∀ e ∈ t, ∃ f ∈ s, l f = p ∧ r f = r e := by
  classical
  let row := fun p => s.filter (l · = p)
  let nbr := fun p => (row p).image r
  let t := fun p => s.filter (fun e => r e ∈ nbr p)
  let deg := fun c => (s.filter (r · = c)).card
  obtain ⟨p,hp,hmax⟩ := (s.image l).exists_max_image (fun q => (t q).card) (hs.image l)
  refine ⟨p,hp,t p,filter_subset _ _,?_,?_⟩
  · have hsum : s.card = ∑ c ∈ s.image r, deg c :=
      card_eq_sum_card_fiberwise (fun _ he => mem_image_of_mem r he)
    have hsq : s.card^2 ≤ (s.image r).card * ∑ c ∈ s.image r, (deg c)^2 := by
      rw [hsum]
      exact sq_sum_le_card_mul_sum_sq
    have h1 (q) : (t q).card = ∑ e ∈ row q, deg (r e) := by
      have hmem : ∀ e ∈ t q, r e ∈ nbr q := fun _ he => (mem_filter.mp he).2
      rw [card_eq_sum_card_fiberwise hmem]
      calc
        _ = ∑ c ∈ nbr q, deg c := by
          apply sum_congr rfl
          intro c hc
          congr 1
          ext e
          simp [t, and_assoc]
          grind
        _ = _ := sum_image (fun x hx y hy hxy => hinj (mem_filter.mp hx).1
          (mem_filter.mp hy).1 (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy))
    have h2 : (∑ q ∈ s.image l, (t q).card) = ∑ c ∈ s.image r, (deg c)^2 := by
      simp_rw [h1]
      rw [show (∑ q ∈ s.image l, ∑ e ∈ row q, deg (r e)) = ∑ e ∈ s, deg (r e) from
        sum_fiberwise_of_maps_to (fun _ he => mem_image_of_mem l he) _]
      rw [← sum_fiberwise_of_maps_to (g := r) (t := s.image r)
        (fun _ he => mem_image_of_mem r he) (fun e => deg (r e))]
      apply sum_congr rfl
      intro c hc
      rw [show (∑ e ∈ s.filter (r · = c), deg (r e)) = ∑ _ ∈ s.filter (r · = c), deg c by
        apply sum_congr rfl; intro e he; rw [(mem_filter.mp he).2]]
      simp [deg, sq]
    rw [← h2] at hsq
    have hmax' : (∑ q ∈ s.image l, (t q).card) ≤ (s.image l).card * (t p).card := by
      simpa using (sum_le_sum hmax : _ ≤ ∑ _ ∈ s.image l, (t p).card)
    exact hsq.trans ((Nat.mul_le_mul_left _ hmax').trans_eq (by ring))
  · intro e he
    obtain ⟨f,hf,hf'⟩ := mem_image.mp (mem_filter.mp he).2
    exact ⟨f, (mem_filter.mp hf).1, (mem_filter.mp hf).2, hf'⟩

/-- The interior parameter of a quartet in increasing order. -/
def shape (a b c d : ℝ) : ℝ := (b-a)*(d-c)/((c-a)*(d-b))

lemma shape_reverse (a b c d : ℝ) : shape (-d) (-c) (-b) (-a) = shape a b c d := by
  unfold shape
  congr 1 <;> ring

/-- If the smaller outer gap is on the left, all three successive gaps are at least
`η/2` times the length of the first three points. -/
theorem gaps_of_shape {a b c d η : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsmall : b-a ≤ d-c) (hη : 0 < η)
    (hlo : η ≤ shape a b c d) (hhi : shape a b c d ≤ 1-η) :
    (η/2)*(c-a) ≤ b-a ∧ (η/2)*(c-a) ≤ c-b ∧ (η/2)*(c-a) ≤ d-c := by
  have hca : 0 < c-a := by linarith
  have hdb : 0 < d-b := by linarith
  have hden := mul_pos hca hdb
  rw [shape,le_div_iff₀ hden] at hlo
  rw [shape,div_le_iff₀ hden] at hhi
  have ha : η*(c-a) ≤ b-a := by
    apply le_of_mul_le_mul_right (a := d-b) _ hdb
    nlinarith only [hlo, mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hbc.le)]
  have hb : η*(c-a) ≤ 2*(c-b) := by
    apply le_of_mul_le_mul_right (a := d-b) _ hdb
    nlinarith only [hhi,mul_nonneg (sub_nonneg.mpr hbc.le) (sub_nonneg.mpr hsmall),
      sq_nonneg (c-b)]
  have hη' := mul_nonneg hη.le hca.le
  exact ⟨by linarith only [ha,hη'], by linarith only [hb], by linarith only [ha,hη',hsmall]⟩

/-- The amount of separation guaranteed by the single Möbius compactification.
The `B` parameter is a bound on the first three coordinates; `g` bounds their gaps below. -/
def compressionGap (B g : ℝ) : ℝ := g / ((1+2*B)*(1+2*B+g))

def compress (B : ℝ) (x : ℝ) : ℝ := -1/(1+B+x)

lemma compress_bounds {B x : ℝ} (hx : -B ≤ x) : -1 ≤ compress B x ∧ compress B x ≤ 0 := by
  have h : 0 < 1+B+x := by linarith
  constructor
  · unfold compress; rw [le_div_iff₀ h]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) h.le

lemma compress_gap {B g x y : ℝ} (hB : 0 ≤ B) (hg : 0 < g)
    (hl : -B ≤ x) (hu : x ≤ B) (hxy : x+g ≤ y) :
    compress B x + compressionGap B g ≤ compress B y := by
  have h : 0 < 1+B+x := by linarith
  have h' : 0 < 1+B+(x+g) := by linarith
  have h'' : 0 < 1+B+y := by linarith
  have hg' : compressionGap B g ≤ g/((1+B+x)*(1+B+(x+g))) := by
    unfold compressionGap
    apply div_le_div_of_nonneg_left hg.le (mul_pos h h')
    exact mul_le_mul (by linarith) (by linarith) h'.le (by linarith)
  have hid : compress B x + g/((1+B+x)*(1+B+(x+g))) = compress B (x+g) := by
    unfold compress; field_simp; ring
  calc
    _ ≤ compress B x + g/((1+B+x)*(1+B+(x+g))) := by linarith
    _ = _ := hid
    _ ≤ compress B y := by unfold compress; rw [div_le_div_iff₀ h' h'']; linarith

/-- The affine zoom and Möbius compactification of physical graph-line slopes. -/
def chart (h t R x : ℝ) : ℝ := compress (1/h^2) ((x-t)/R)

/-- Applied to `y = m x + b`, the genuine invertible linear change of plane coordinates
`(x,y) ↦ (y + ((1+1/h²)R − t)x, −R x)` realizes `chart h t R` on slopes. -/
theorem chart_linear {h t R m b x : ℝ} (hR : 0 < R) (hden : 0 < 1+1/h^2+(m-t)/R) :
    -R*x = chart h t R m * ((m*x+b) + ((1+1/h^2)*R-t)*x) - chart h t R m*b := by
  let A := 1+1/h^2
  have hident : m+A*R-t = (A+(m-t)/R)*R := by field_simp; ring
  have hc : chart h t R m * (m+A*R-t) = -R := by
    unfold chart compress
    rw [hident, ←mul_assoc, div_mul_cancel₀ _ hden.ne']
    ring
  change -R*x = chart h t R m * ((m*x+b) + (A*R-t)*x) - chart h t R m*b
  linear_combination -x*hc

/-- Two hops through a shared column select a single positive zoom scale. Upper bounds on the
fourth coordinate are neither assumed nor needed. The quantitative density-loss here is just
the second moment `|T| ≥ |s|²/(|A||C|)`. -/
theorem exists_chart_oriented {E : Type*} (s : Finset E) (hs : s.Nonempty) (a b c d : E → ℝ)
    (hinj : Set.InjOn (fun e => (a e, c e)) (s : Set E))
    {h t u : ℝ} (hh : 0 < h)
    (horder : ∀ e ∈ s, a e ≤ t ∧ t ≤ b e ∧ b e ≤ u ∧ u ≤ c e ∧ a e < b e ∧ b e < c e)
    (hgaps : ∀ e ∈ s, h*(c e - a e) ≤ b e-a e ∧
      h*(c e - a e) ≤ c e-b e ∧ h*(c e - a e) ≤ d e-c e) :
    ∃ R > 0, ∃ T ⊆ s, s.card^2 ≤ (s.image a).card * (s.image c).card * T.card ∧
      ∀ e ∈ T, let F := chart h t R; let g := compressionGap (1/h^2) (h^2)
               (∀ x ∈ ({a e,b e,c e,d e} : Finset ℝ),
                   0 < 1+1/h^2+(x-t)/R ∧ -1 ≤ F x ∧ F x ≤ 0) ∧
                 F (a e)+g ≤ F (b e) ∧ F (b e)+g ≤ F (c e) ∧ F (c e)+g ≤ F (d e) := by
  classical
  obtain ⟨p,hp,T,hTs,hsize,hcert⟩ := exists_two_hop s hs a c hinj
  let R := u-p
  obtain ⟨e₀,he₀,hp₀⟩ := mem_image.mp hp
  obtain ⟨_,_,hb₀,_,hab₀,_⟩ := horder e₀ he₀
  have hR : 0 < R := by dsimp [R]; linarith
  refine ⟨R,hR,T,hTs,hsize,?_⟩
  intro e he
  dsimp only
  obtain ⟨f,hf,hfp,hfc⟩ := hcert e he
  obtain ⟨hea,heb0,heb1,hec,heab,hebc⟩ := horder e (hTs he)
  obtain ⟨hfa,hfb0,hfb1,hfc0,hfab,hfbc⟩ := horder f hf
  obtain ⟨heg1,heg2,heg3⟩ := hgaps e (hTs he)
  obtain ⟨hfg1,hfg2,_⟩ := hgaps f hf
  have hlo : h*R ≤ c e-a e := by
    have hfspan : R ≤ c f-a f := by dsimp [R]; linarith
    have := mul_le_mul_of_nonneg_left hfspan hh.le
    linarith
  have hmid : h*(c e-a e) ≤ c f-a f := by linarith
  have hhi : h^2*(c e-a e) ≤ R := by
    have := mul_le_mul_of_nonneg_left hmid hh.le
    dsimp [R]; nlinarith
  let Z := fun x : ℝ => (x-t)/R
  let B := 1/h^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hspan : (c e-a e)/R ≤ B := by
    dsimp [B]; rw [div_le_div_iff₀ hR (sq_pos_of_pos hh)]
    nlinarith only [hhi]
  have hspan' := (div_le_iff₀ hR).mp hspan
  have hz {x : ℝ} (hx : a e ≤ x) : -B ≤ Z x := by
    dsimp [Z]; rw [le_div_iff₀ hR]; nlinarith only [hspan', heb0,hebc,hx]
  have hz' {x : ℝ} (hx : x ≤ c e) : Z x ≤ B := by
    dsimp [Z]; rw [div_le_iff₀ hR]; linarith
  have hgap {x y : ℝ} (hg : h*(c e-a e) ≤ y-x) : Z x + h^2 ≤ Z y := by
    have hh' := mul_le_mul_of_nonneg_left hlo hh.le
    dsimp [Z]; rw [le_div_iff₀ hR, add_mul, div_mul_cancel₀ _ hR.ne']
    nlinarith
  have hecd : c e ≤ d e := by
    have := mul_nonneg hh.le (sub_nonneg.mpr (heab.trans hebc).le); linarith
  have bound {x : ℝ} (hx : a e ≤ x) : 0 < 1+1/h^2+(x-t)/R ∧ -1 ≤ chart h t R x ∧ chart h t R x ≤ 0 := by
    have hx' := hz hx
    refine ⟨?_,compress_bounds hx'⟩
    dsimp [Z,B] at hx'; linarith
  refine ⟨?_,compress_gap hB (sq_pos_of_pos hh) (hz le_rfl) (hz' (heab.trans hebc).le)
    (hgap heg1),compress_gap hB (sq_pos_of_pos hh) (hz heab.le) (hz' hebc.le)
    (hgap heg2),compress_gap hB (sq_pos_of_pos hh) (hz (heab.trans hebc).le) (hz' le_rfl)
    (hgap heg3)⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> apply bound <;> linarith

/-- A common grid bin in all four coordinates gives *between-roster* separation, not just
separation at individual events. The bin indices belong to a fixed finite palette when `M` is
fixed, independently of the number of input labels. -/
theorem exists_separated_bins {E : Type*} (s : Finset E) (hs : s.Nonempty)
    (z : E → Fin 4 → ℝ) {g : ℝ} {M : ℕ} (hM : 0 < M) (hg : 4 ≤ (M : ℝ)*g)
    (hb : ∀ e ∈ s, ∀ i, -1 ≤ z e i ∧ z e i ≤ 0)
    (hd : ∀ e ∈ s, ∀ i j, i < j → z e i + g ≤ z e j) :
    ∃ S ⊆ s, s.card ≤ (M+1)^4 * S.card ∧ ∃ u : Fin 4 → Fin (M+1),
      (∀ e ∈ S, ∀ i, let L := (u i : ℝ)/M-1;
                         L ≤ z e i ∧ z e i ≤ L + 1/M) ∧
      ∀ i j, i < j → (u i : ℝ)/M + 1/M + g/2 ≤ (u j : ℝ)/M := by
  classical
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let code := fun e i => (⟨min ⌊(z e i + 1)*M⌋₊ M, Nat.lt_succ_of_le (min_le_right ..)⟩ : Fin (M+1))
  let K : Finset (Fin 4 → Fin (M+1)) := univ
  let cells := fun u => s.filter (code · = u)
  obtain ⟨u,hu,hmax⟩ := K.exists_max_image (fun u => (cells u).card) univ_nonempty
  have hsum : s.card = ∑ u ∈ K, (cells u).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have hsize : s.card ≤ (M+1)^4 * (cells u).card := calc
    _ = _ := hsum
    _ ≤ ∑ _ ∈ K, (cells u).card := sum_le_sum hmax
    _ = _ := by simp [K]
  have hS : 0 < (cells u).card := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at hsize; simp at hsize; exact hs.ne_empty hsize
  have hbounds (e) (he : e ∈ cells u) (i : Fin 4) :
      (u i : ℝ)/M-1 ≤ z e i ∧ z e i ≤ (u i : ℝ)/M-1 + 1/M := by
    obtain ⟨hz0,hz1⟩ := hb e (mem_filter.mp he).1 i
    have h0 : 0 ≤ (z e i+1)*M := mul_nonneg (by linarith) hM'.le
    have h1 : (z e i+1)*M ≤ M := by nlinarith [mul_nonpos_of_nonpos_of_nonneg hz1 hM'.le]
    have hf : ⌊(z e i+1)*M⌋₊ ≤ M := by
      simpa using Nat.floor_mono h1
    have hval : (u i : ℕ) = ⌊(z e i+1)*M⌋₊ := by
      rw [← (mem_filter.mp he).2]; exact min_eq_left hf
    have hl := Nat.floor_le h0
    have hh := Nat.lt_floor_add_one ((z e i+1)*M)
    rw [← hval] at hl hh
    constructor
    · have := (div_le_iff₀ hM').mpr hl
      linarith
    · have hx : z e i+1 ≤ ((u i : ℝ)+1)/M := (le_div_iff₀ hM').mpr hh.le
      rw [add_div] at hx; linarith
  refine ⟨cells u,filter_subset ..,hsize,u,fun e he i => hbounds e he i,?_⟩
  obtain ⟨e,he⟩ := card_pos.mp hS
  intro i j hij
  have hi := (hbounds e he i).1
  have hj := (hbounds e he j).2
  have hd' := hd e (mem_filter.mp he).1 i j hij
  have hw : (1:ℝ)/M ≤ g/4 := (div_le_iff₀ hM').mpr (by nlinarith only [hg])
  linarith

def aperture (η : ℝ) : ℝ := compressionGap (1/(η/2)^2) ((η/2)^2)

def gridSize (η : ℝ) : ℕ := ⌈4 / aperture η⌉₊

lemma aperture_pos {η : ℝ} (hη : 0 < η) : 0 < aperture η := by
  unfold aperture compressionGap; positivity

lemma gridSize_pos {η : ℝ} (hη : 0 < η) : 0 < gridSize η := by
  unfold gridSize; exact Nat.ceil_pos.mpr (div_pos (by norm_num) (aperture_pos hη))

lemma gridSize_spec {η : ℝ} (hη : 0 < η) : 4 ≤ (gridSize η : ℝ)*aperture η :=
  (div_le_iff₀ (aperture_pos hη)).mp (Nat.le_ceil _)

/-- Orientation-dependent final extraction using the `shape` hypothesis. -/
theorem normalized_of_oriented {E : Type*} (s : Finset E) (hs : s.Nonempty)
    (a b c d : E → ℝ) (hinj : Set.InjOn (fun e => (a e, c e)) (s : Set E))
    {η t u : ℝ} (hη : 0 < η)
    (hord : ∀ e ∈ s, a e ≤ t ∧ t ≤ b e ∧ b e ≤ u ∧ u ≤ c e ∧ a e < b e ∧ b e < c e ∧ c e < d e)
    (hsmall : ∀ e ∈ s, b e-a e ≤ d e-c e)
    (hshape : ∀ e ∈ s, η ≤ shape (a e) (b e) (c e) (d e) ∧ shape (a e) (b e) (c e) (d e) ≤ 1-η) :
    ∃ R > 0, ∃ S ⊆ s, s.card^2 ≤ (s.image a).card * (s.image c).card *
        ((gridSize η + 1)^4 * S.card) ∧ ∃ q : Fin 4 → Fin (gridSize η + 1),
      (∀ e ∈ S, ∀ i : Fin 4, let x := ![a e,b e,c e,d e] i
                              let L := (q i : ℝ)/gridSize η-1
                              0 < 1 + 1/(η/2)^2+(x-t)/R ∧
                                L ≤ chart (η/2) t R x ∧ chart (η/2) t R x ≤ L + 1/gridSize η) ∧
      ∀ i j, i < j → (q i : ℝ)/gridSize η + 1/gridSize η + aperture η/2 ≤ (q j : ℝ)/gridSize η := by
  classical
  obtain ⟨R,hR,T,hTs,hsize,hprops⟩ := exists_chart_oriented s hs a b c d hinj (hh := half_pos hη)
    (t := t) (u := u) (fun e he => by obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_⟩ := hord e he; exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩)
    (fun e he => by obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := hord e he
                    exact gaps_of_shape h₁ h₂ h₃ (hsmall e he) hη (hshape e he).1 (hshape e he).2)
  have hT : T.Nonempty := by
    by_contra! hc
    simp [hc] at hsize
    exact hs.ne_empty hsize
  let z := fun e (i : Fin 4) => chart (η/2) t R (![a e,b e,c e,d e] i)
  have hend (e) (he : e ∈ T) (i : Fin 4) :
      0 < 1+1/(η/2)^2+(![a e,b e,c e,d e] i-t)/R ∧ -1 ≤ z e i ∧ z e i ≤ 0 := by
    apply (hprops e he).1
    fin_cases i <;> simp
  have hgap (e) (he : e ∈ T) (i j : Fin 4) (hij : i < j) : z e i + aperture η ≤ z e j := by
    obtain ⟨_,h1,h2,h3⟩ := hprops e he
    have hh := aperture_pos hη
    change _ + aperture η ≤ _ at h1 h2 h3
    fin_cases i <;> fin_cases j <;> (norm_num [Fin.lt_def] at hij <;> simp [z] <;> linarith)
  obtain ⟨S,hST,hSsize,q,hq,hband⟩ := exists_separated_bins T hT z (gridSize_pos hη) (gridSize_spec hη)
    (fun e he i => (hend e he i).2) hgap
  refine ⟨R,hR,S,Subset.trans hST hTs,hsize.trans (Nat.mul_le_mul_left _ hSsize),q,?_,hband⟩
  exact fun e he i => ⟨(hend e (hST he) i).1,hq e he i⟩

/-- All four slope rosters lie in disjoint intervals with endpoints on the fixed grid. The
extra positivity condition is exactly what is needed for the graph-line chart formula. -/
def InBands {E : Type*} (η t R : ℝ) (S : Finset E) (a b c d : E → ℝ) : Prop :=
  ∃ q : Fin 4 → Fin (gridSize η + 1),
      (∀ e ∈ S, ∀ i : Fin 4, let x := ![a e,b e,c e,d e] i
                              let L := (q i : ℝ)/gridSize η-1
                              0 < 1 + 1/(η/2)^2+(x-t)/R ∧
                               L ≤ chart (η/2) t R x ∧ chart (η/2) t R x ≤ L + 1/gridSize η) ∧
      ∀ i j, i < j → (q i : ℝ)/gridSize η + 1/gridSize η + aperture η/2 ≤ (q j : ℝ)/gridSize η

/-- Finite projective normalization, allowing either ordering of the outer gaps. Given
ordered rosters of size ≤N and shapes in [η,1−η], it produces a common chart and quantized
separated bands on at least `|s|²/(4*N²*(M+1)^4)` events. Both the constant M and the positive
final band-separation depend only on η. Negating and reversing in the alternative is a single
reflection of the physical plane: `(x,y) ↦ (x,−y)`. -/
theorem exists_common_chart {E : Type*} (s : Finset E) (hs : s.Nonempty) (a b c d : E → ℝ)
    (hac : Set.InjOn (fun e => (a e, c e)) (s : Set E))
    (hbd : Set.InjOn (fun e => (b e, d e)) (s : Set E)) {η t u v : ℝ} (hη : 0 < η)
    (hsplit : ∀ e ∈ s, a e < t ∧ t < b e ∧ b e < u ∧ u < c e ∧ c e < v ∧ v < d e)
    (hshape : ∀ e ∈ s, η ≤ shape (a e) (b e) (c e) (d e) ∧ shape (a e) (b e) (c e) (d e) ≤ 1-η)
    {N : ℕ} (ha : (s.image a).card ≤ N) (hb : (s.image b).card ≤ N)
    (hc : (s.image c).card ≤ N) (hd : (s.image d).card ≤ N) :
    ∃ S ⊆ s, s.card^2 ≤ 4 * N^2 * (gridSize η+1)^4 * S.card ∧
      ∃ R > 0, InBands η t R S a b c d ∨ InBands η (-v) R S (-d) (-c) (-b) (-a) := by
  classical
  let P := fun e => b e-a e ≤ d e-c e
  let Y := s.filter P
  let Z := s.filter (fun e => ¬ P e)
  have hcard : Y.card + Z.card = s.card := card_filter_add_card_filter_not ..
  have finalize {U S : Finset E} {j k : ℕ} (hu : s.card ≤ 2*U.card)
      (hj : j≤N) (hk : k≤N) (h : U.card^2 ≤ j*k*((gridSize η+1)^4*S.card)) :
      s.card^2 ≤ 4 * N^2 * (gridSize η+1)^4 * S.card := calc
    _ ≤ (2*U.card)^2 := Nat.pow_le_pow_left hu 2
    _ = 4*(U.card^2) := by ring
    _ ≤ 4*(j*k*((gridSize η+1)^4*S.card)) := by gcongr
    _ ≤ 4*(N*N*((gridSize η+1)^4*S.card)) := by gcongr
    _ = _ := by ring
  by_cases h : Z.card ≤ Y.card
  · have hY : Y.Nonempty := card_pos.mp (by have := hs.card_pos; omega)
    have hYs : Y ⊆ s := filter_subset ..
    obtain ⟨R,hR,S,hSY,hSz,hQ⟩ := normalized_of_oriented Y hY a b c d (hac.mono hYs) (η := η) (t := t) (u := u) hη
      (fun e he => by obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hsplit e (hYs he)
                      exact ⟨h1.le,h2.le,h3.le,h4.le,h1.trans h2,h3.trans h4,h5.trans h6⟩)
      (fun _ he => (mem_filter.mp he).2) (fun e he => hshape e (hYs he))
    refine ⟨S,hSY.trans hYs,finalize (U := Y) (by omega) ?_ ?_ hSz,R,hR,Or.inl hQ⟩
    · exact (card_le_card (image_subset_image hYs)).trans ha
    · exact (card_le_card (image_subset_image hYs)).trans hc
  · have hZ : Z.Nonempty := card_pos.mp (by have := hs.card_pos; omega)
    have hZs : Z ⊆ s := filter_subset ..
    have hinj : Set.InjOn (fun e => ((-d) e, (-b) e)) (Z : Set E) := by
      intro e he f hf h
      apply hbd (hZs he) (hZs hf)
      exact Prod.ext (neg_inj.mp (congrArg Prod.snd h)) (neg_inj.mp (congrArg Prod.fst h))
    obtain ⟨R,hR,S,hSZ,hSz,hQ⟩ := normalized_of_oriented Z hZ (-d) (-c) (-b) (-a) hinj (η := η) (t := -v) (u := -u) hη
      (fun e he => by obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hsplit e (hZs he)
                      simp only [Pi.neg_apply]; exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩)
      (fun e he => by have h' : ¬ b e-a e ≤ d e-c e := (mem_filter.mp he).2
                      simp only [Pi.neg_apply]; linarith)
      (fun e he => by simpa only [Pi.neg_apply,shape_reverse] using hshape e (hZs he))
    have cardneg {f : E → ℝ} : (Z.image (-f)).card ≤ (s.image f).card := calc
      _ = ((Z.image f).image Neg.neg).card := by rw [image_image]; rfl
      _ ≤ _ := card_image_le.trans (card_le_card (image_subset_image hZs))
    exact ⟨S,hSZ.trans hZs,finalize (U := Z) (by omega) (cardneg.trans hd) (cardneg.trans hb) hSz,
      R,hR,Or.inr hQ⟩

#print axioms exists_common_chart
#print axioms chart_linear

end E101SlopeChart
