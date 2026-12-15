import Submission.A.Select
import Submission.A.Foot

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
variable {P Q : Draw → System → Prop}

namespace TightAux

variable {a b c p a₀ b₀ u v w : Pt} {g : ℝ}

private def Deficit (g : ℝ) (a b : Pt) : Prop :=
  0 ≤ 4 - len (a-b)^2 ∧ 4 - len (a-b)^2 ≤ 4*g^2

private lemma Deficit.symm (h : Deficit g a b) : Deficit g b a := by
  unfold Deficit
  rw [len_sub]
  exact h

private lemma deficit (ha : eqOne a p) (hb : eqOne b p) (ho : len (a+b-2•p) ≤ 2*g) :
    Deficit g a b := by
  unfold Deficit
  rw [show 4 - len (a-b)^2 = len (a+b-2•p)^2 by linarith only [chord ha hb]]
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ (len_nn _) ho 2).trans_eq (by ring)⟩

/-- A displacement larger than four times the gap is almost perpendicular to the chord. -/
private lemma small_dot (hg : 0 < g) (h : Deficit g a b) (h₀ : Deficit g a₀ b)
    (hn : len (a₀-a) ≤ 1/100) (hl : 4*g < len (a₀-a)) :
    |dot (a₀-a) (a-b)| ≤ len (a₀-a) / 2 := by
  have he : 2 * dot (a₀-a) (a-b) = len (a₀-b)^2 - len (a-b)^2 - len (a₀-a)^2 := by
    simp only [sq_len, sq, dot, Prod.fst_sub, Prod.snd_sub]; ring
  have hs := pow_le_pow_left₀ (by positivity) hl.le 2
  have ht := mul_le_mul_of_nonneg_right hn (len_nn (a₀-a))
  rw [abs_le]
  constructor <;> linarith only [he, hs, ht, h.1, h.2, h₀.1, h₀.2, len_nn (a₀-a)]

/-- The alternating sum around the rectangle bounds the mixed term. -/
private lemma mixed (h : Deficit g a b) (hx : Deficit g a₀ b) (hy : Deficit g a b₀)
    (h₀ : Deficit g a₀ b₀) : |dot (a₀-a) (b₀-b)| ≤ 4*g^2 := by
  have he : 2 * dot (a₀-a) (b₀-b) =
      len (a₀-b)^2 + len (a-b₀)^2 - len (a-b)^2 - len (a₀-b₀)^2 := by
    simp only [sq_len, sq, dot, Prod.fst_sub, Prod.snd_sub]; ring
  rw [abs_le]
  constructor <;> linarith only [he, h.1, h.2, hx.1, hx.2, hy.1, hy.2, h₀.1, h₀.2]

private lemma large_det (hw : 3 ≤ len w ^ 2) (hu : |dot u w| ≤ len u / 2) :
    3/2 * len u ≤ |det u w| := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  rw [← sq_le_sq₀ (mul_nonneg (by norm_num) (len_nn _)) (abs_nonneg _), sq_abs]
  linarith only [det_dot u w, hs, mul_le_mul_of_nonneg_left hw (sq_nonneg (len u)),
    sq_nonneg (len u)]

/-- In the plane two long displacements nearly perpendicular to the same
chord would have too large a dot product. -/
private lemma planar (hg : 0 < g) (hw : 3 ≤ len w ^ 2) (hw' : len w ^ 2 ≤ 4)
    (hu : 4*g < len u) (hv : 4*g < len v)
    (hx : |dot u w| ≤ len u / 2) (hy : |dot v w| ≤ len v / 2)
    (hxy : |dot u v| ≤ 4*g^2) : False := by
  have he : det u w * det v w = dot u v * len w ^ 2 - dot u w * dot v w := by
    rw [sq_len]; unfold det dot sq; ring
  have hl := mul_le_mul (large_det hw hx) (large_det hw hy)
    (mul_nonneg (by norm_num) (len_nn _)) (abs_nonneg _)
  rw [← abs_mul, he] at hl
  have hr := hl.trans (abs_sub _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (len w))] at hr
  have h₁ := mul_le_mul hxy hw' (sq_nonneg _) (by positivity)
  have h₂ := mul_le_mul hx hy (abs_nonneg _) (div_nonneg (len_nn _) (by norm_num))
  have ht := mul_lt_mul hu hv.le (by positivity) (len_nn _)
  linarith only [hr, h₁, h₂, ht, sq_nonneg g]

private lemma close_side (hg : 0 < g) (h : Deficit g a b)
    (hn : len (a₀-a) ≤ 1/100) (hm : len (b₀-b) ≤ 1/100)
    (hx : Deficit g a₀ b) (hy : Deficit g a b₀) (h₀ : Deficit g a₀ b₀) :
    len (a₀-a) ≤ 4*g ∨ len (b₀-b) ≤ 4*g := by
  by_contra! hl
  have hw : 3 ≤ len (a-b)^2 := by
    have hs := pow_le_pow_left₀ (by positivity) (hl.1.le.trans hn) 2
    linarith only [h.2, hs]
  have hu := small_dot hg h hx hn hl.1
  have hv := small_dot hg h.symm hy.symm hm hl.2
  rw [show dot (b₀-b) (b-a) = -dot (b₀-b) (a-b) by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]; ring, abs_neg] at hv
  exact planar hg hw (sub_nonneg.mp h.1) hl.1 hl.2 hu hv (mixed h hx hy h₀)

/-- The nearby anchor `o` substitutes for `b`; `t` is a proxy for `p`
determined by the third center. -/
private def Focus (p a b o t : Pt) (g : ℝ) : Prop :=
  len (o-b) ≤ 4*g ∧ len (a+o-2•p) ≤ 6*g ∧ len (t-p) ≤ g

private lemma focus (hg : 0 < g) (ha : eqOne a p) (hb : eqOne b p) (hc : eqOne c p)
    (ho : len (a+b-2•p) ≤ 2*g) (ht : 1000*g ≤ ang p b c)
    (hn : len (b₀-b) ≤ 1/100) (hy : Deficit g a b₀) (hs : len (b₀-b) ≤ 4*g) :
    ∃ i : Bool, Focus p a b b₀ (foot b₀ c i) g := by
  have he : len (a+b₀-2•p) ≤ 6*g := by
    have h := len_add (a+b-2•p) (b₀-b)
    rw [show a+b-2•p+(b₀-b) = a+b₀-2•p by abel] at h
    linarith only [h, ho, hs]
  -- The parallelogram identity gives a quadratic, not linear, miss.
  have hm : miss b₀ p ≤ 20*g^2 := by
    have hid : len (a-b₀)^2 + len (a+b₀-2•p)^2 = 2 + 2*sq (p-b₀) := by
      simp only [sq_len, sq, two_smul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      unfold eqOne at ha
      linarith only [ha]
    have hq := pow_le_pow_left₀ (len_nn _) he 2
    rw [miss, abs_le]
    constructor <;> linarith only [hid, hy.1, hy.2, hq, sq_nonneg (len (a+b₀-2•p)), sq_nonneg g]
  have ht' : 996*g ≤ ang p b₀ c := by
    have h := abs_sub_abs_le_abs_sub (det (p-b) (p-c)) (det (p-b₀) (p-c))
    rw [show det (p-b) (p-c) - det (p-b₀) (p-c) = det (b₀-b) (p-c) by
      simp only [det, Prod.fst_sub, Prod.snd_sub]; ring] at h
    have hd := det_le (b₀-b) (p-c)
    rw [len_unit hc, mul_one] at hd
    unfold ang at ht ⊢
    linarith only [h, hd, hs, ht]
  have hd : len (b₀-c) ≤ 3 := by
    have h := tri b p c
    rw [len_sub b p, len_unit hb, len_unit hc] at h
    linarith only [h, hn, tri b₀ b c]
  have hpos : 0 < ang p b₀ c := by linarith only [hg, ht']
  obtain ⟨i, _, hi, _⟩ := near_foot hd hc hpos
  refine ⟨i, hs, he, le_of_mul_le_mul_right ?_ hpos⟩
  linarith only [hi, hm, mul_le_mul_of_nonneg_right ht' hg.le, sq_nonneg g]

private def Focused (d : Draw) (E : System) (x y : Edge → Pt) : Prop :=
  ∃ (o : Pt) (t : ℕ → Pt), ∀ e ∈ E,
    Focus (d.p e) (x e) (y e) o (t (lst e)) (d.g e)

private def Ready (P : Draw → System → Prop) (d : Draw) (F : System) : Prop :=
  ∃ E, Good d E ∧ E.Nonempty ∧ P d E ∧ F ⊆ E ∧
    (Focused d F d.x d.y ∨ Focused d F d.y d.x)

/-- A single four-color restriction fixes both the close side and the foot sign.
Remember the original system, since `P` need not descend to a subset. -/
private lemma ready (h : Dense P) (a : ∀ d E, Good d E → P d E →
    Cluster (1/100) d E ∧ Opp d E) : Dense (Ready P) := by
  have hr : Dense (fun d F => ∃ E, Good d E ∧ E.Nonempty ∧ P d E ∧ F ⊆ E ∧ Rect d F) := by
    apply rect h a
    exact fun _ E hg hn hp _ hs _ hr => ⟨E, hg, hn, hp, hs, hr⟩
  refine (hr.pass (R := fun _ : Bool × Bool => Ready P) ?_).choose_spec
  rintro d E hg _ ⟨G, hG, hn, hp, hE, a₀, b₀, hrect⟩
  have ho := (a d G hG hp).2
  have pick (e : Edge) (he : e ∈ E) : ∃ i : Bool × Bool,
      if i.1 then Focus (d.p e) (d.x e) (d.y e) b₀ (foot b₀ (d.z e) i.2) (d.g e)
      else Focus (d.p e) (d.y e) (d.x e) a₀ (foot a₀ (d.z e) i.2) (d.g e) := by
    obtain ⟨hna, hnb, ha, ha', hb, hb', h₀⟩ := hrect e he
    have hx : Deficit (d.g e) a₀ (d.y e) := ⟨ha, ha'⟩
    have hy : Deficit (d.g e) (d.x e) b₀ := ⟨hb, hb'⟩
    have r := hg.reg e he
    have hgap : 0 < d.g e := gap_pos r
    obtain ⟨hmid, hax, hay⟩ := ho e (hE he)
    rcases close_side hgap (deficit r.ia r.ib hmid) hna hnb hx hy h₀ with hs | hs
    · have hm : len (d.y e + d.x e - 2•d.p e) ≤ 2*d.g e := by rw [add_comm]; exact hmid
      obtain ⟨i, hi⟩ := focus hgap r.ib r.ia r.ic hm hax hna hx.symm hs
      exact ⟨(false, i), hi⟩
    · obtain ⟨i, hi⟩ := focus hgap r.ia r.ib r.ic hmid hay hnb hy hs
      exact ⟨(true, i), hi⟩
  choose! q hq using pick
  refine ⟨q, ?_⟩
  rintro ⟨i, s⟩ F hs _ hf
  refine ⟨G, hG, hn, hp, Finset.Subset.trans hs hE, ?_⟩
  cases i
  · right
    refine ⟨a₀, fun k => foot a₀ (d.c k) s, ?_⟩
    intro e he
    have hc := hq e (hs he)
    rw [hf e he] at hc
    exact hc
  · left
    refine ⟨b₀, fun k => foot b₀ (d.c k) s, ?_⟩
    intro e he
    have hc := hq e (hs he)
    rw [hf e he] at hc
    exact hc

private lemma len_double (u : Pt) : len (2•u) = 2 * len u := by
  rw [← sq_eq_sq₀ (len_nn _) (mul_nonneg (by norm_num) (len_nn _)), mul_pow, sq_len, sq_len]
  simp only [sq, two_smul, Prod.fst_add, Prod.snd_add]; ring

/-- Edges sharing the third center have the same proxy `t`. The partner's
first center `a'` can be substituted at a cost controlled by the larger gap. -/
private lemma partner {o t p' a' b' : Pt} {g' : ℝ}
    (he : Focus p a b o t g) (hf : Focus p' a' b' o t g') (hg : g' ≤ g) :
    len (a'+o-2•p) ≤ 10*g ∧ len (a'-a) ≤ 16*g := by
  have hd := tri p' t p
  rw [len_sub p' t] at hd
  have hm := tri (a'+o) (2•p') (2•p)
  rw [← smul_sub, len_double] at hm
  have h : len (a'+o-2•p) ≤ 10*g := by
    linarith only [hd, hm, he.2.2, hf.2.2, hf.2.1, hg]
  have hx := tri (a'+o) (2•p) (a+o)
  rw [add_sub_add_right_eq_sub, len_sub (2•p) (a+o)] at hx
  exact ⟨h, by linarith only [h, hx, he.2.1]⟩

private lemma bounds {d : Draw} {E F : System} {q : Edge → ℕ} {x : ℕ → Pt} {y : Edge → Pt}
    (hf : Focused d E (fun e => x (q e)) y) (hs : F ⊆ E)
    (hi : ∃ i, ∀ e ∈ F, ∃ t ∈ E, q t = i ∧ lst e = lst t ∧ d.g t ≤ d.g e) :
    ∀ e ∈ F, ∀ t ∈ F, d.g t ≤ d.g e →
      len (d.p t - d.p e) ≤ 1000 * d.g e ∧ len (x (q t) - x (q e)) ≤ 1000 * d.g e ∧
      len (y t - y e) ≤ 1000 * d.g e := by
  obtain ⟨o, r, h⟩ := hf
  dsimp only at h
  obtain ⟨i, hi⟩ := hi
  have at_anchor (e : Edge) (he : e ∈ F) :
      len (x i + o - 2•d.p e) ≤ 10 * d.g e ∧ len (x i - x (q e)) ≤ 16 * d.g e := by
    obtain ⟨t, ht, hq, hz, hg⟩ := hi e he
    have h' := h t ht
    rw [hq, ← hz] at h'
    exact partner (h e (hs he)) h' hg
  intro e he t ht hg
  obtain ⟨hpe, hxe⟩ := at_anchor e he
  obtain ⟨hpt, hxt⟩ := at_anchor t ht
  have hge : 0 ≤ d.g e := (len_nn _).trans (h e (hs he)).2.2
  refine ⟨?_, ?_, ?_⟩
  · have hp := tri (2•d.p t) (x i + o) (2•d.p e)
    rw [← smul_sub, len_double, len_sub (2•d.p t) (x i + o)] at hp
    linarith only [hp, hpe, hpt, hg, hge]
  · have hx := tri (x (q t)) (x i) (x (q e))
    rw [len_sub (x (q t)) (x i)] at hx
    linarith only [hx, hxe, hxt, hg, hge]
  · have hy := tri (y t) o (y e)
    rw [len_sub (y t) o] at hy
    linarith only [hy, (h e (hs he)).1, (h t (hs ht)).1, hg, hge]

end TightAux

open TightAux in
theorem tight (h : Dense P) (a : ∀ d E, Good d E → P d E →
    Cluster (1/100) d E ∧ Opp d E)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∀ F ⊆ E, F.Nonempty → Tight d F → Q d F) :
    Dense Q := by
  -- Anchor the other center using partners in the same third-coordinate fiber.
  apply (ready h a).anchored
  rintro d E hg _ ⟨G, hG, hn, hp, hE, hx | hy⟩
  · refine ⟨fst, le_max_left _ _, d.g, fun e t => lst e = lst t, ?_, lst,
      (le_max_right _ _).trans (le_max_right _ _), ApiAux.revPair hg.slim.2.2, fun _ _ _ _ h => h⟩
    intro F hs hne hi
    apply f d G hG hn hp F (Finset.Subset.trans hs hE) hne
    exact bounds (q := fst) (x := d.a) hx hs hi
  · refine ⟨mid, (le_max_left _ _).trans (le_max_right _ _), d.g, fun e t => lst e = lst t,
      ?_, lst, (le_max_right _ _).trans (le_max_right _ _), hg.slim.2.1, fun _ _ _ _ h => h⟩
    intro F hs hne hi
    apply f d G hG hn hp F (Finset.Subset.trans hs hE) hne
    intro e he t ht hle
    obtain ⟨h₁, h₂, h₃⟩ := bounds (q := mid) (x := d.b) hy hs hi e he t ht hle
    exact ⟨h₁, h₃, h₂⟩

end Erdos104.A
