import Submission.Replica17.Grid.Topo16API

/-!
# A square mesh carried by a finite closed cover

The currents on grid edges use only graph edges witnessed on the actual closed
segments. In particular we can compute the outer circulation with a three-way
tagging of the cover, without any continuity assumption on the graphs.
-/

namespace Topo16
open Set
open scoped BigOperators
noncomputable section

/- ## Grid geometry -/

/-- A single coordinate axis, extended constantly after the last grid point. -/
private structure Axis (R δ : ℝ) where
  N : ℕ
  c : ℕ → ℝ
  h : ℝ
  hpos : 0 < h
  fine : h < δ / 10
  first : c 0 = -R
  last : c N = R
  mono : Monotone c
  bounds : ∀ i, -R ≤ c i ∧ c i ≤ R
  step_le : ∀ i, c (i + 1) ≤ c i + h

private theorem axis_exists {R δ : ℝ} (hR : 3 < R) (hδ : 0 < δ) : Nonempty (Axis R δ) := by
  have hR0 : 0 < 2 * R := by linarith
  have ht : 0 < δ / 10 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / (δ / 10))
  have hN0 : 0 < (N : ℝ) := (div_pos hR0 ht).trans hN
  let h := 2 * R / (N : ℝ)
  have hh : 0 < h := div_pos hR0 hN0
  have hf : h < δ / 10 := (div_lt_iff₀ hN0).2 (by
    rw [mul_comm (δ / 10) (N : ℝ)]
    exact (div_lt_iff₀ ht).1 hN)
  have hmul : (N : ℝ) * h = 2 * R := (mul_comm ..).trans (div_mul_cancel₀ _ hN0.ne')
  let c (i : ℕ) : ℝ := -R + (min i N : ℕ) * h
  have hfirst : c 0 = -R := by simp [c]
  have hlast : c N = R := by simp only [c, min_self, hmul]; ring
  have hmono : Monotone c := by
    intro i j hij
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ hh.le
    exact_mod_cast min_le_min_right N hij
  refine ⟨⟨N, c, h, hh, hf, hfirst, hlast, hmono, ?_, ?_⟩⟩
  · intro i
    refine ⟨hfirst ▸ hmono (Nat.zero_le i), ?_⟩
    have hu : ((min i N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.min_le_right i N
    change -R + _ * h ≤ R
    linarith [mul_le_mul_of_nonneg_right hu hh.le]
  · intro i
    have hi : ((min (i + 1) N : ℕ) : ℝ) ≤ (min i N : ℕ) + (1 : ℝ) := by
      exact_mod_cast (show min (i + 1) N ≤ min i N + 1 by omega)
    calc c (i + 1) ≤ -R + ((min i N : ℕ) + (1 : ℝ)) * h :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hi hh.le)
      _ = c i + h := by dsimp [c]; ring

variable {R δ : ℝ}

private def Axis.pt (A : Axis R δ) (i j : ℕ) : ℂ := ⟨A.c i, A.c j⟩

private theorem Axis.pt_mem (A : Axis R δ) (i j : ℕ) : A.pt i j ∈ sq R :=
  ⟨abs_le.mpr (A.bounds i), abs_le.mpr (A.bounds j)⟩

/-- This box is precisely a closed edge when its indices are the endpoints of an edge. -/
private def Axis.box (A : Axis R δ) (i j k l : ℕ) : Set ℂ :=
  {z | z.re ∈ Icc (A.c i) (A.c k) ∧ z.im ∈ Icc (A.c j) (A.c l)}

private theorem Axis.box_preconnected (A : Axis R δ) (i j k l : ℕ) :
    IsPreconnected (A.box i j k l) :=
  (((convex_halfSpace_re_ge (A.c i)).inter (convex_halfSpace_re_le (A.c k))).inter
    ((convex_halfSpace_im_ge (A.c j)).inter (convex_halfSpace_im_le (A.c l)))).isPreconnected

private theorem Axis.box_sub (A : Axis R δ) (i j k l : ℕ) : A.box i j k l ⊆ sq R := by
  intro z hz
  exact ⟨abs_le.mpr ⟨(A.bounds i).1.trans hz.1.1, hz.1.2.trans (A.bounds k).2⟩,
    abs_le.mpr ⟨(A.bounds j).1.trans hz.2.1, hz.2.2.trans (A.bounds l).2⟩⟩

private theorem Axis.small (A : Axis R δ) {i : ℕ} {x : ℝ}
    (hx : x ∈ Icc (A.c i) (A.c (i + 1))) : |A.c i - x| ≤ A.h := by
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)]
  linarith [hx.2, A.step_le i]

private theorem Axis.small_prev (A : Axis R δ) (i : ℕ) : |A.c (i - 1) - A.c i| ≤ A.h := by
  cases i with
  | zero => simpa only [Nat.zero_sub, sub_self, abs_zero] using A.hpos.le
  | succ i => exact A.small ⟨A.mono (Nat.le_succ i), le_rfl⟩

private theorem Axis.near (A : Axis R δ) {i j : ℕ} {z : ℂ}
    (hx : |A.c i - z.re| ≤ A.h) (hy : |A.c j - z.im| ≤ A.h) : dist (A.pt i j) z < δ := calc
  dist (A.pt i j) z = ‖A.pt i j - z‖ := dist_eq_norm _ _
  _ ≤ √2 * max |A.c i - z.re| |A.c j - z.im| := Complex.norm_le_sqrt_two_mul_max _
  _ ≤ √2 * A.h := mul_le_mul_of_nonneg_left (max_le hx hy) (Real.sqrt_nonneg _)
  _ < 2 * A.h := mul_lt_mul_of_pos_right (by linarith [Real.sqrt_two_lt_three_halves]) A.hpos
  _ < δ := by linarith [A.fine, A.hpos]

private theorem Axis.horiz_near (A : Axis R δ) {i j : ℕ} {z : ℂ}
    (hz : z ∈ A.box i j (i + 1) j) : dist (A.pt i j) z < δ ∧ dist (A.pt i (j - 1)) z < δ := by
  have he : z.im = A.c j := le_antisymm hz.2.2 hz.2.1
  exact ⟨A.near (A.small hz.1) (by simpa [he] using A.hpos.le),
    A.near (A.small hz.1) (he ▸ A.small_prev j)⟩

private theorem Axis.vert_near (A : Axis R δ) {i j : ℕ} {z : ℂ}
    (hz : z ∈ A.box i j i (j + 1)) : dist (A.pt i j) z < δ ∧ dist (A.pt (i - 1) j) z < δ := by
  have he : z.re = A.c i := le_antisymm hz.1.2 hz.1.1
  exact ⟨A.near (by simpa [he] using A.hpos.le) (A.small hz.2),
    A.near (he ▸ A.small_prev i) (A.small hz.2)⟩

/- ## Unit currents with exact edge supports -/

private structure Routing {V : Type*} [Fintype V] (A : Axis R δ)
    (F : V → Set ℂ) (G : ℂ → SimpleGraph V) where
  label : ℕ → ℕ → V
  label_mem : ∀ i j, A.pt i j ∈ F (label i j)
  H : ℕ → ℕ → Curr V
  W : ℕ → ℕ → Curr V
  endsH : ∀ i j, Ends (H i j) (label i j) (label (i + 1) j)
  endsW : ∀ i j, Ends (W i j) (label i j) (label i (j + 1))
  suppH : ∀ i j a b, H i j a b ≠ 0 → ∃ z ∈ A.box i j (i + 1) j, (G z).Adj a b
  suppW : ∀ i j a b, W i j a b ≠ 0 → ∃ z ∈ A.box i j i (j + 1), (G z).Adj a b

private theorem routing_exists {V : Type*} [Fintype V] (A : Axis R δ) (F : V → Set ℂ)
    (hF : ∀ v, IsClosed (F v)) (hcov : ∀ x ∈ sq R, ∃ v, x ∈ F v) (G : ℂ → SimpleGraph V)
    (hr : ∀ x ∈ sq R, ∀ v w, x ∈ F v → x ∈ F w → (G x).Reachable v w) :
    Nonempty (Routing A F G) := by
  classical
  choose p hp using fun i j : ℕ ↦ hcov _ (A.pt_mem i j)
  have route (i j k l : ℕ) (hik : i ≤ k) (hjl : j ≤ l) :
      ∃ c : Curr V, Ends c (p i j) (p k l) ∧
        ∀ a b, c a b ≠ 0 → ∃ z ∈ A.box i j k l, (G z).Adj a b := by
    have hsub := A.box_sub i j k l
    have h₁ : (A.box i j k l ∩ F (p i j)).Nonempty :=
      ⟨A.pt i j, ⟨⟨le_rfl, A.mono hik⟩, ⟨le_rfl, A.mono hjl⟩⟩, hp i j⟩
    have h₂ : (A.box i j k l ∩ F (p k l)).Nonempty :=
      ⟨A.pt k l, ⟨⟨A.mono hik, le_rfl⟩, ⟨A.mono hjl, le_rfl⟩⟩, hp k l⟩
    obtain ⟨c, hc, hs⟩ := exists_flow (reachable_iSup_of_preconnected G
      (A.box_preconnected i j k l) hF (fun x hx ↦ hcov x (hsub hx))
      (fun x hx ↦ hr x (hsub hx)) h₁ h₂)
    refine ⟨c, hc, fun a b hab ↦ ?_⟩
    obtain ⟨z, hz⟩ := SimpleGraph.iSup_adj.mp (hs a b hab)
    exact ⟨z, z.property, hz⟩
  choose H heH hsH using fun i j : ℕ ↦ route i j (i + 1) j (Nat.le_succ _) le_rfl
  choose W heW hsW using fun i j : ℕ ↦ route i j i (j + 1) le_rfl (Nat.le_succ _)
  exact ⟨⟨p, hp, H, W, heH, heW, hsH, hsW⟩⟩

/- ## Boundary tags and the nonzero total -/

private structure BoundaryTags {V : Type*} (R : ℝ) (F : V → Set ℂ) where
  tag : V → Fin 3
  bottom : ∀ {v z}, z ∈ F v → z.im = -R → tag v ≠ 2
  top : ∀ {v z}, z ∈ F v → z.im = R → tag v = 2
  left : ∀ {v z}, z ∈ F v → z.re = -R → tag v ≠ 1
  right : ∀ {v z}, z ∈ F v → z.re = R → tag v ≠ 0

private theorem boundaryTags_exists {V : Type*} (F : V → Set ℂ) (hR : 3 < R)
    (hd : ∀ v, ∀ x ∈ F v, ∀ y ∈ F v, dist x y < 2) : Nonempty (BoundaryTags R F) := by
  classical
  let rep (v : V) : ℂ := if hv : (F v).Nonempty then hv.choose else 0
  have close {v z} (hz : z ∈ F v) : ‖rep v - z‖ < 2 := by
    have hn : (F v).Nonempty := ⟨z, hz⟩
    have hm : rep v ∈ F v := by simpa only [rep, dif_pos hn] using hn.choose_spec
    simpa only [dist_eq_norm] using hd v _ hm z hz
  have re_close {v z} (hz : z ∈ F v) : |(rep v).re - z.re| < 2 :=
    (Complex.abs_re_le_norm (rep v - z)).trans_lt (close hz)
  have im_close {v z} (hz : z ∈ F v) : |(rep v).im - z.im| < 2 :=
    (Complex.abs_im_le_norm (rep v - z)).trans_lt (close hz)
  refine ⟨⟨fun v ↦ if 0 ≤ (rep v).im then 2 else if (rep v).re < 0 then 0 else 1,
    ?_, ?_, ?_, ?_⟩⟩
  · intro v z hz he
    have hi := (abs_lt.mp (im_close hz)).2
    rw [he] at hi
    simp only [if_neg (show ¬0 ≤ (rep v).im by linarith)]
    split <;> decide
  · intro v z hz he
    have hi := (abs_lt.mp (im_close hz)).1
    rw [he] at hi
    exact if_pos (by linarith)
  · intro v z hz he
    have hi := (abs_lt.mp (re_close hz)).2
    rw [he] at hi
    simp only [if_pos (show (rep v).re < 0 by linarith)]
    split <;> decide
  · intro v z hz he
    have hi := (abs_lt.mp (re_close hz)).1
    rw [he] at hi
    simp only [if_neg (show ¬(rep v).re < 0 by linarith)]
    split <;> decide

private theorem routing_total_ne {V : Type*} [Fintype V] {A : Axis R δ}
    {F : V → Set ℂ} {G : ℂ → SimpleGraph V} (E : Routing A F G) (T : BoundaryTags R F)
    (hends : ∀ x ∈ sq R, ∀ v w, (G x).Adj v w → x ∈ F v ∧ x ∈ F w) :
    Topo16Grid.total A.N (Topo16Grid.curl E.H E.W) ≠ 0 := by
  classical
  have onH (i j : ℕ) (a b : V) (hn : E.H i j a b ≠ 0) :
      ∃ z : ℂ, z.im = A.c j ∧ z ∈ F a ∧ z ∈ F b := by
    obtain ⟨z, hz, hab⟩ := E.suppH i j a b hn
    exact ⟨z, le_antisymm hz.2.2 hz.2.1, hends z (A.box_sub _ _ _ _ hz) a b hab⟩
  have onW (i j : ℕ) (a b : V) (hn : E.W i j a b ≠ 0) :
      ∃ z : ℂ, z.re = A.c i ∧ z ∈ F a ∧ z ∈ F b := by
    obtain ⟨z, hz, hab⟩ := E.suppW i j a b hn
    exact ⟨z, le_antisymm hz.1.2 hz.1.1, hends z (A.box_sub _ _ _ _ hz) a b hab⟩
  -- Only the bottom uses both classes 0 and 1; there the flux is an endpoint difference.
  let ind (i : ℕ) : ℤ := if T.tag (E.label i 0) = 0 then 1 else 0
  have bottom (i : ℕ) : cross01 T.tag (E.H i 0) = ind i - ind (i + 1) := by
    apply (E.endsH i 0).cross01_binary
    intro a b hab
    obtain ⟨z, hz, ha, hb⟩ := onH i 0 a b hab
    exact ⟨T.bottom ha (hz.trans A.first), T.bottom hb (hz.trans A.first)⟩
  have top (i : ℕ) : cross01 T.tag (E.H i A.N) = 0 := by
    apply cross01_eq_zero_of_no_support
    rintro a b hab ⟨ha, _⟩
    obtain ⟨z, hz, hza, _⟩ := onH i A.N a b hab
    have ht := T.top hza (hz.trans A.last)
    simp [ha] at ht
  have left (j : ℕ) : cross01 T.tag (E.W 0 j) = 0 := by
    apply cross01_eq_zero_of_no_support
    rintro a b hab ⟨_, hb⟩
    obtain ⟨z, hz, _, hzb⟩ := onW 0 j a b hab
    exact T.left hzb (hz.trans A.first) hb
  have right (j : ℕ) : cross01 T.tag (E.W A.N j) = 0 := by
    apply cross01_eq_zero_of_no_support
    rintro a b hab ⟨ha, _⟩
    obtain ⟨z, hz, hza, _⟩ := onW A.N j a b hab
    exact T.right hza (hz.trans A.last) ha
  have start : T.tag (E.label 0 0) = 0 := by
    have h₁ := T.bottom (E.label_mem 0 0) A.first
    have h₂ := T.left (E.label_mem 0 0) A.first
    omega
  have finish : T.tag (E.label A.N 0) = 1 := by
    have h₁ := T.bottom (E.label_mem A.N 0) A.first
    have h₂ := T.right (E.label_mem A.N 0) A.last
    omega
  have hflux : cross01 T.tag (Topo16Grid.total A.N (Topo16Grid.curl E.H E.W)) = 1 := by
    rw [Topo16Grid.sum_curl]
    simp only [cross01_add, cross01_sub, cross01_sum, bottom, top, right, left,
      Finset.sum_const_zero, sub_zero, add_zero, Finset.sum_range_sub']
    simp [ind, start, finish]
  intro hz
  simp [hz] at hflux

/-- Every sufficiently large square has an arbitrarily fine mesh with nonzero total
circulation, carried edge by edge by the given pointwise graphs. -/
theorem exists_mesh {V : Type*} [Fintype V] {R δ : ℝ} (hR : 3 < R) (hδ : 0 < δ)
    (F : V → Set ℂ) (hF : ∀ v, IsClosed (F v)) (hcov : ∀ x ∈ sq R, ∃ v, x ∈ F v)
    (hd : ∀ v, ∀ x ∈ F v, ∀ y ∈ F v, dist x y < 2) (G : ℂ → SimpleGraph V)
    (hends : ∀ x ∈ sq R, ∀ v w, (G x).Adj v w → x ∈ F v ∧ x ∈ F w)
    (hr : ∀ x ∈ sq R, ∀ v w, x ∈ F v → x ∈ F w → (G x).Reachable v w) :
    Nonempty (Mesh V (sq R) (sqo R) G δ) := by
  obtain ⟨A⟩ := axis_exists hR hδ
  obtain ⟨E⟩ := routing_exists A F hF hcov G hr
  obtain ⟨T⟩ := boundaryTags_exists F hR hd
  have b0 : |A.c 0| = R := by rw [A.first, abs_neg, abs_of_nonneg (by linarith)]
  have bN : |A.c A.N| = R := by rw [A.last, abs_of_nonneg (by linarith)]
  have badX (i j : ℕ) (hi : |A.c i| = R) : A.pt i j ∉ sqo R :=
    fun hm ↦ (not_lt_of_ge hi.ge) hm.1
  have badY (i j : ℕ) (hj : |A.c j| = R) : A.pt i j ∉ sqo R :=
    fun hm ↦ (not_lt_of_ge hj.ge) hm.2
  refine ⟨{
    N := A.N
    base := A.pt
    H := E.H
    W := E.W
    mem := fun i _ j _ ↦ A.pt_mem i j
    closed := ?_
    total_ne := routing_total_ne E T hends
    nearH := ?_
    nearW := ?_
    out_bottom := fun i _ ↦ ⟨A.pt i 0, badY i 0 b0, by simpa only [dist_self] using hδ.le⟩
    out_top := ?_
    out_left := fun j _ ↦ ⟨A.pt 0 j, badX 0 j b0, by simpa only [dist_self] using hδ.le⟩
    out_right := ?_ }⟩
  · intro i _ j _
    rw [Topo16Grid.curl, sub_sub, add_comm (E.H i (j + 1)) (E.W i j)]
    exact Ends.closedFlow_square (E.endsH i j) (E.endsW (i + 1) j) (E.endsW i j) (E.endsH i (j + 1))
  · intro i _ j _ a b hn
    obtain ⟨z, hz, hab⟩ := E.suppH i j a b hn
    exact ⟨z, A.box_sub _ _ _ _ hz, hab, A.horiz_near hz⟩
  · intro i _ j _ a b hn
    obtain ⟨z, hz, hab⟩ := E.suppW i j a b hn
    exact ⟨z, A.box_sub _ _ _ _ hz, hab, A.vert_near hz⟩
  · intro i _
    refine ⟨A.pt i A.N, badY i A.N bN, (A.near ?_ (A.small_prev A.N)).le⟩
    simpa only [Axis.pt, sub_self, abs_zero] using A.hpos.le
  · intro j _
    refine ⟨A.pt A.N j, badX A.N j bN, (A.near (A.small_prev A.N) ?_).le⟩
    simpa only [Axis.pt, sub_self, abs_zero] using A.hpos.le

end
end Topo16
