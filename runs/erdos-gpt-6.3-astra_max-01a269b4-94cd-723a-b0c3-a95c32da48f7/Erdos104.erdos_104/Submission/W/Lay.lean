import Submission.W.Tree

/-! Extend the chart incidences to graphs and take their transverse crossings. -/
noncomputable section
namespace Erdos104.W
open Erdos104 D A M

namespace LayAux

variable {a : Frame} {K ε m n : ℝ} {f g : ℝ → ℝ}

/-- Extend data given as a relation. The estimate guarantees agreement even
when the same abscissa is prescribed by several incidences. -/
lemma extend_data (hε : 0 ≤ ε) (S : ℝ → ℝ → Prop)
    (h : ∀ {x u y v}, S x u → S y v → |u-v| ≤ ε * |x-y|) :
    ∃ F : ℝ → ℝ, (∀ x y, |F x - F y| ≤ ε * |x-y|) ∧ ∀ x u, S x u → F x = u := by
  classical
  let dom : Set ℝ := {x | ∃ u, S x u}
  let f (x : ℝ) := if hx : ∃ u, S x u then hx.choose else 0
  have hf {x : ℝ} (hx : x ∈ dom) : S x (f x) := by
    change ∃ u, S x u at hx
    rw [show f x = hx.choose from dif_pos hx]
    exact hx.choose_spec
  have hl : LipschitzOnWith ⟨ε,hε⟩ f dom := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq, Real.dist_eq]
    exact h (hf hx) (hf hy)
  obtain ⟨F,hF,heq⟩ := hl.extend_real
  refine ⟨F, fun x y => ?_, fun x u hu => ?_⟩
  · rw [← Real.dist_eq, ← Real.dist_eq]
    exact hF.dist_le_mul x y
  · have hx : x ∈ dom := ⟨u,hu⟩
    rw [← heq hx]
    simpa only [sub_self, abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] using h (hf hx) hu

def Chords (ε m : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y, |f x - f y - m*(x-y)| ≤ ε * |x-y|

/-- Extend the error from the prescribed slope rather than the ordinate. -/
lemma graph (b : Scene a) (l : V) :
    ∃ f : ℝ → ℝ, Chords b.ε (b.m l) f ∧
      ∀ e ∈ b.E, v e l.1 = l → (b.p e).2 = f (b.p e).1 := by
  let S : ℝ → ℝ → Prop := fun x u => ∃ e ∈ b.E, v e l.1 = l ∧ (b.p e).1 = x ∧
    (b.p e).2 - b.m l * (b.p e).1 = u
  have hs : ∀ {x u y w}, S x u → S y w → |u-w| ≤ b.ε * |x-y| := by
    rintro x u y w ⟨e,he,hel,rfl,rfl⟩ ⟨d,hd,hdl,rfl,rfl⟩
    have hc := b.chord l.1 e he d hd (hel.trans hdl.symm)
    rw [hel] at hc
    rw [sub_sub_sub_comm, ← mul_sub]
    exact hc
  obtain ⟨F,hF,heq⟩ := extend_data b.hε.le S hs
  refine ⟨fun x => F x + b.m l*x, ?_, ?_⟩
  · intro x y
    dsimp only
    rw [add_sub_add_comm, ← mul_sub, add_sub_cancel_right]
    exact hF x y
  · intro e he hel
    exact sub_eq_iff_eq_add.mp (heq _ _ ⟨e,he,hel,rfl,rfl⟩).symm

lemma chart_inj (b : Scene a) : Set.InjOn b.p ↑b.E := by
  intro e he d hd h
  apply b.good.ip he hd
  have hz : z b.q (b.d.p e) = z b.q (b.d.p d) := by
    simp only [Stage.p, pos, shear, Prod.mk.injEq] at h
    obtain ⟨hx,hy⟩ := h
    rw [hy] at hx
    exact Prod.ext (add_right_cancel hx) hy
  have hr := b.arc.base
  have hl := MoveAux.diameter (η := 0) hr.pos hr.le (hr.small e he) (hr.small d hd)
    (by rw [hz, sub_self, norm_zero])
  rw [mul_zero] at hl
  exact sub_eq_zero.mp (len_eq_zero.mp (le_antisymm hl (len_nn _)))

lemma Chords.slope (hf : Chords ε m f) (hm : |m| ≤ K) (he : ε ≤ K) (x y : ℝ) :
    |f x - f y| ≤ 2*K*|x-y| := by
  have h := (abs_sub_abs_le_abs_sub (f x-f y) (m*(x-y))).trans (hf x y)
  rw [abs_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hm (abs_nonneg (x-y)),
    mul_le_mul_of_nonneg_right he (abs_nonneg (x-y))]

/-- Subtracting the vertical gap divided by the slope gap gives a contraction.
Its fixed-point estimate controls the distance to the crossing. -/
lemma meet (hk : 1 ≤ K) (hε : 0 < ε) (he : 4*ε*K ≤ 1) (hs : 1 ≤ K*|m-n|)
    (hf : Chords ε m f) (hg : Chords ε n g) :
    ∃ t, f t = g t ∧ ∀ x, |x-t| ≤ 2*K*|f x-g x| := by
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have hgap : 4*ε ≤ |m-n| := by
    apply le_of_mul_le_mul_right _ hk'
    exact (he.trans hs).trans_eq (mul_comm _ _)
  have hp : 0 < |m-n| := (show 0 < 4*ε by positivity).trans_le hgap
  have hn := abs_pos.mp hp
  let T (x : ℝ) := x - (f x - g x)/(m-n)
  have ht : ContractingWith ⟨1/2, by norm_num⟩ T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1:ℝ)/2 < 1
      norm_num
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    change |T x - T y| ≤ (1:ℝ)/2 * |x-y|
    have heq : (T x - T y)*(m-n) = (g x-g y-n*(x-y)) - (f x-f y-m*(x-y)) := by
      dsimp only [T]
      rw [sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
      ring
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, heq]
    refine (abs_sub _ _).trans ((add_le_add (hg x y) (hf x y)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hgap (abs_nonneg (x-y))]
  let t := ContractingWith.fixedPoint T ht
  have ht' : T t = t := ht.fixedPoint_isFixedPt.eq
  refine ⟨t, ?_, fun x => ?_⟩
  · exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sub_eq_self.mp ht')).resolve_right hn)
  · have hd : dist x t ≤ dist x (T x) / (1 - (1:ℝ)/2) := ht.dist_fixedPoint_le x
    simp only [Real.dist_eq, T, sub_sub_cancel, abs_div] at hd
    refine hd.trans ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 - 1/2), div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hs (abs_nonneg (f x-g x))]

structure Crossing (K : ℝ) (f g : ℝ → ℝ) (r : Pt) : Prop where
  left : r.2 = f r.1
  right : r.2 = g r.1
  bound : ∀ p q : Pt, p.2 = f p.1 → q.2 = g q.1 → dist p r ≤ ChartD K * dist p q

lemma Crossing.eq {r p : Pt} (h : Crossing K f g r) (hf : p.2 = f p.1) (hg : p.2 = g p.1) :
    r = p := by
  have hl := h.bound p p hf hg
  rw [dist_self, mul_zero] at hl
  exact (dist_le_zero.mp hl).symm

lemma crossing (hk : 1 ≤ K) (hε : 0 < ε) (he : 4*ε*K ≤ 1)
    (hm : |m| ≤ K) (hn : |n| ≤ K) (hs : 1 ≤ K*|m-n|)
    (hf : Chords ε m f) (hg : Chords ε n g) : ∃ r, Crossing K f g r := by
  have hk' : 0 < K := zero_lt_one.trans_le hk
  have he' : ε ≤ K := by linarith only [hk, he, le_mul_of_one_le_right hε.le hk]
  obtain ⟨t,ht,hbound⟩ := meet hk hε he hs hf hg
  refine ⟨(t,f t), rfl, ht, ?_⟩
  intro p q hp hq
  have hx : |q.1-p.1| ≤ dist p q := by
    rw [abs_sub_comm, Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have hy : |p.2-q.2| ≤ dist p q := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  have hgap : |f p.1-g p.1| ≤ 3*K*dist p q := by
    have hh : |q.2-g p.1| ≤ 2*K*dist p q := by
      rw [hq]
      exact (hg.slope hn he' _ _).trans (mul_le_mul_of_nonneg_left hx (by positivity))
    rw [← hp]
    refine (abs_sub_le p.2 q.2 _).trans ?_
    linarith only [hy, hh, le_mul_of_one_le_left (dist_nonneg (x := p) (y := q)) hk]
  calc
    dist p (t,f t) ≤ 2*K*|p.1-t| := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, hp]
      exact max_le (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hk]))
        (hf.slope hm he' _ _)
    _ ≤ 2*K * (2*K * |f p.1-g p.1|) := mul_le_mul_of_nonneg_left (hbound p.1) (by positivity)
    _ ≤ 2*K * (2*K * (3*K * dist p q)) := by gcongr
    _ = 12*K^3*dist p q := by ring
    _ ≤ ChartD K * dist p q := by unfold ChartD; gcongr; norm_num

/-- Unused pairs are sent to zero in both orders. On admissible pairs the
crossing is independent of the order by uniqueness. -/
lemma network (L : Finset V) (F : V → ℝ → ℝ)
    (h : ∀ l r, (l,r) ∈ pairs L → ∃ p, Crossing K (F l) (F r) p) :
    ∃ n : Net (ChartD K), n.L = L ∧
      ∀ l r, (l,r) ∈ pairs L → Crossing K (F l) (F r) (n.x (l,r)) := by
  let x (p : Pair) : Pt := if hp : p ∈ pairs L then (h p.1 p.2 hp).choose else 0
  have hx (l r : V) (hp : (l,r) ∈ pairs L) : Crossing K (F l) (F r) (x (l,r)) := by
    dsimp only [x]
    rw [dif_pos hp]
    exact (h l r hp).choose_spec
  have flip {l r : V} (hp : (l,r) ∈ pairs L) : (r,l) ∈ pairs L := by
    obtain ⟨hl,hr,hne⟩ := mem_pairs.mp hp
    exact mem_pairs.mpr ⟨hr,hl,hne.symm⟩
  refine ⟨⟨L,x,?_,?_⟩,rfl,hx⟩
  · intro l r
    by_cases hp : (l,r) ∈ pairs L
    · have hr := hx r l (flip hp)
      exact (hx l r hp).eq hr.right hr.left
    · have hr : (r,l) ∉ pairs L := mt flip hp
      simp only [x, dif_neg hp, dif_neg hr]
  · intro l c r d hlc hrd hne
    have hlr : (l,r) ∈ pairs L := mem_pairs.mpr ⟨(mem_pairs.mp hlc).1, (mem_pairs.mp hrd).1, hne⟩
    exact (hx l r hlr).bound _ _ (hx l c hlc).left (hx r d hrd).left

end LayAux

open LayAux in
theorem lay {a : Frame} (b : Scene a) (he : 4*b.ε*a.K ≤ 1) :
    ∃ n : Net (ChartD a.K), Contains b n := by
  choose F hc hhit using graph b
  have hcross (l r : V) (hp : (l,r) ∈ pairs (verts b.E)) : ∃ p, Crossing a.K (F l) (F r) p := by
    obtain ⟨hl,hr,hne⟩ := mem_pairs.mp hp
    exact crossing a.hk b.hε he (b.bd l hl) (b.bd r hr) (b.sep l hl r hr hne) (hc l) (hc r)
  obtain ⟨n,hl,hx⟩ := network (verts b.E) F hcross
  have hpair (e : Edge) (he' : e ∈ b.E) (i j : R) (hij : i ≠ j) :
      n.x (v e i,v e j) = b.p e := by
    have hp : (v e i,v e j) ∈ pairs (verts b.E) := mem_pairs.mpr ⟨vertex he' i,vertex he' j,hij⟩
    exact (hx _ _ hp).eq (hhit (v e i) e he' rfl) (hhit (v e j) e he' rfl)
  have hpos : ∀ e ∈ b.E, n.p e = b.p e := fun e h => hpair e h 0 1 (by decide)
  refine ⟨n,hl,⟨b.good.slim,?_,?_,?_⟩,hpos,?_⟩
  · intro e h i
    rw [hl]
    exact vertex h i
  · intro e h i j hij
    exact (hpair e h i j hij).trans (hpos e h).symm
  · exact (chart_inj b).congr (fun e h => (hpos e h).symm)
  · intro l c d hlc hld
    rw [Net.P, hl] at hlc hld
    rw [(hx l c hlc).left, (hx l d hld).left]
    exact hc l _ _

end Erdos104.W
