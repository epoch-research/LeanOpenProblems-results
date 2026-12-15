import Submission.A.Fan
import Submission.A.Foot

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace OppAux

variable {a b c p o r q : Pt} {g R t : ℝ}

/-- A label depending only on the center `a` and a fixed reference circle. -/
private def weight (o q a : Pt) : ℝ := len (o-a) + Real.sqrt (miss a q)

private lemma weight_parts {x : ℝ} (h : weight o q a ≤ x) :
    len (o-a) ≤ x ∧ miss a q ≤ x^2 := by
  unfold weight at h
  have hs : Real.sqrt (miss a q) ≤ x := (le_add_of_nonneg_left (len_nn _)).trans h
  exact ⟨(le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h, (Real.sqrt_le_iff.mp hs).2⟩

private lemma weight_bound (hd : len (o-a) ≤ 1000*g) (hm : miss a q ≤ 3000000*g^2) :
    weight o q a ≤ 3000*g := by
  have hs : Real.sqrt (miss a q) ≤ 2000*g := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith only [hd, len_nn (o-a)]
    · linarith only [hm, sq_nonneg g]
  unfold weight
  linarith only [hs, hd]

private lemma parallelogram (p a b : Pt) :
    len (a-b)^2 + len (a+b-2•p)^2 = 2*sq (p-a) + 2*sq (p-b) := by
  simp only [sq_len, sq, two_smul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma move_pair (p a b o r : Pt) :
    len (a+b-2•p) ≤ len (o+r-2•p) + len (o-a) + len (r-b) := by
  have h := tri (a+b) (o+r) (2•p)
  rw [len_sub (a+b) (o+r), show o+r-(a+b) = o-a+(r-b) by abel] at h
  linarith only [h, len_add (o-a) (r-b)]

/-- Swapping the point and center pairs controls the *difference* of misses. -/
private lemma exchange (ha : eqOne a p) (ho : eqOne o q) :
    |miss a q - miss o p| ≤ 2 * (len (q-p) * len (o-a)) := by
  have id : sq (q-a) - 1 - -(sq (p-o) - 1) = 2 * dot (q-p) (o-a) := by
    simp only [sq, dot, Prod.fst_sub, Prod.snd_sub]
    unfold eqOne at ha ho
    linarith only [ha, ho]
  have h := abs_abs_sub_abs_le_abs_sub (sq (q-a) - 1) (-(sq (p-o) - 1))
  rw [id, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h.trans (mul_le_mul_of_nonneg_left (dot_le _ _) (by norm_num))

private lemma deficit (ha : eqOne a p) (hb : eqOne b p) (h : len (a+b-2•p) ≤ 2*g) :
    0 ≤ 4 - len (a-b)^2 ∧ 4 - len (a-b)^2 ≤ 4*g^2 := by
  rw [show 4 - len (a-b)^2 = len (a+b-2•p)^2 by linarith only [chord ha hb]]
  exact ⟨sq_nonneg _, (pow_le_pow_left₀ (len_nn _) h 2).trans_eq (by ring)⟩

private lemma cross_miss (hb : eqOne b p) (h : len (a+b-2•p) ≤ 1002*g)
    (hd : 0 ≤ 4 - len (a-b)^2 ∧ 4 - len (a-b)^2 ≤ 4*g^2) :
    miss a p ≤ 600000*g^2 := by
  have id := parallelogram p a b
  rw [show sq (p-b) = 1 from hb] at id
  rw [miss, abs_le]
  constructor <;> linarith only [id, hd.1, hd.2, pow_le_pow_left₀ (len_nn _) h 2,
    sq_nonneg (len (a+b-2•p)), sq_nonneg g]

/-- The anchored partner with centers `o,b` gives a nearly diametral cross
chord. This rules out a common radial drift of both centers. -/
private lemma weights (ha : eqOne a p) (hb : eqOne b p) (ho : eqOne o q)
    (h : len (a+b-2•p) ≤ 2*g) (h₀ : len (o+r-2•q) ≤ 2*g)
    (hd : 0 ≤ 4 - len (o-b)^2 ∧ 4 - len (o-b)^2 ≤ 4*g^2)
    (hp : len (q-p) ≤ 1000*g) (hx : len (o-a) ≤ 1000*g) (hy : len (r-b) ≤ 1000*g) :
    weight o q a ≤ 3000*g ∧ weight r q b ≤ 3000*g := by
  constructor
  · apply weight_bound hx
    have hh : len (o+b-2•p) ≤ 1002*g := by
      have hm := move_pair p o b a b
      rw [sub_self, len_zero, len_sub a o] at hm
      linarith only [h, hx, hm]
    have hprod := mul_le_mul hp hx (len_nn _) ((len_nn _).trans hp)
    linarith only [(abs_sub_le_iff.mp (exchange ha ho)).1, cross_miss hb hh hd, hprod, sq_nonneg g]
  · apply weight_bound hy
    have hh : len (b+o-2•q) ≤ 1002*g := by
      have hm := move_pair q o b o r
      rw [sub_self, len_zero] at hm
      rw [add_comm b o]
      linarith only [h₀, hy, hm]
    rw [len_sub o b] at hd
    linarith only [cross_miss ho hh hd, sq_nonneg g]

/-- Away from the minimum gap, at least one label is large. Apply the
parallelogram identity at `q` to compare the new and old antipodal errors. -/
private lemma large_weight (ha : eqOne a p) (hb : eqOne b p) (hg : 0 < g)
    (hang : g ≤ ang p a b) (h₀ : len (o+r-2•q) ≤ g/50) :
    g ≤ 100 * weight o q a ∨ g ≤ 100 * weight r q b := by
  have hchord := chord ha hb
  have hlen : len (a-b) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hchord, sq_nonneg (len (a+b-2•p))]
  have hl : g ≤ len (a+b-2•p) := by
    linarith only [hang, ang_prod ha hb, mul_le_mul_of_nonneg_right hlen (len_nn (a+b-2•p))]
  by_contra! hsmall
  obtain ⟨hx,hm⟩ := weight_parts (show weight o q a ≤ g/100 by linarith only [hsmall.1])
  obtain ⟨hy,hn⟩ := weight_parts (show weight r q b ≤ g/100 by linarith only [hsmall.2])
  have hu : len (a+b-2•q) ≤ g/25 := by linarith only [move_pair q a b o r, h₀, hx, hy]
  linarith only [hchord, parallelogram q a b, pow_le_pow_left₀ hg.le hl 2,
    pow_le_pow_left₀ (len_nn _) hu 2, (abs_le.mp hm).1, (abs_le.mp hn).1, sq_pos_of_pos hg]

private def J (R : ℝ) : ℝ := 10000000000*R^2

private lemma J_lower (hr : 1 ≤ R) : 10000000000 * R ≤ J R := by
  unfold J
  have h := le_mul_of_one_le_right (zero_le_one.trans hr) hr
  linarith only [h]

private lemma label (hr : 1 ≤ R) (hg : 0 < g) (hu : t ≤ 3000*g) (hl : g ≤ J R * t) :
    cmp (J R) g t := by
  have hj : 3000 ≤ J R := by linarith only [hr, J_lower hr]
  exact ⟨pos_of_mul_pos_right (hg.trans_le hl) (by linarith only [hj]), hl,
    hu.trans (mul_le_mul_of_nonneg_right hj hg.le)⟩

/-- Make one factor of `R` explicit in each error estimate. -/
private lemma light (hr : 1 ≤ R) (hg : 0 < g) (ht : J R * weight o q a ≤ g) :
    len (o-a) * R ≤ g / 10000000000 ∧ miss a q * R ≤ g^2 / 10000000000 := by
  have hr₀ := zero_le_one.trans hr
  have hn : 0 ≤ weight o q a := add_nonneg (len_nn _) (Real.sqrt_nonneg _)
  have hwR : weight o q a * R ≤ g / 10000000000 := by
    linarith only [mul_le_mul_of_nonneg_right (J_lower hr) hn, ht]
  have hw : weight o q a ≤ g := by
    linarith only [le_mul_of_one_le_right hn hr, hwR, hg]
  obtain ⟨hd, hm⟩ := weight_parts (le_refl (weight o q a))
  refine ⟨(mul_le_mul_of_nonneg_right hd hr₀).trans hwR, ?_⟩
  have hh := mul_le_mul hwR hw hn (by positivity)
  linarith only [hh, mul_le_mul_of_nonneg_right hm hr₀]

/-- When the first label is negligible, its reference circle still crosses
transversely. A foot determined by `c` approximates the vertex. -/
private lemma proxy (hr : 1 ≤ R) (hg : 0 < g) (hg₁ : g ≤ 1)
    (ha : eqOne a p) (hc : eqOne c p) (ho : eqOne o q)
    (hang : 1000*g ≤ ang p a c) (hp : len (q-p) ≤ 1000*g)
    (hx : len (o-a) * R ≤ g / 10000000000) (hm : miss a q * R ≤ g^2 / 10000000000) :
    ∃ i, len (foot o c i - p) * R ≤ g / 1000 := by
  have hr₀ := zero_le_one.trans hr
  have hd : len (o-a) ≤ g := by
    linarith only [hx, le_mul_of_one_le_right (len_nn (o-a)) hr, hg]
  have hang' : 999*g ≤ ang p o c := by
    have h := abs_sub_abs_le_abs_sub (det (p-a) (p-c)) (det (p-o) (p-c))
    rw [show det (p-a) (p-c) - det (p-o) (p-c) = det (o-a) (p-c) by
      simp only [det, Prod.fst_sub, Prod.snd_sub]; ring] at h
    have hdet := det_le (o-a) (p-c)
    rw [len_unit hc, mul_one] at hdet
    unfold ang at hang ⊢
    linarith only [h, hdet, hd, hang]
  have hd' : len (o-c) ≤ 3 := by
    have h := tri a p c
    rw [len_sub a p, len_unit ha, len_unit hc] at h
    linarith only [h, tri o a c, hd, hg₁]
  have hmiss : miss o p * R ≤ g^2 / 1000 := by
    have hsw := (abs_sub_le_iff.mp (exchange ha ho)).2
    have hprod := mul_le_mul hp hx (mul_nonneg (len_nn _) hr₀) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hsw hr₀, hm, hprod, sq_nonneg g]
  have ht : 0 < ang p o c := by linarith only [hg, hang']
  obtain ⟨i, _, hi, _⟩ := near_foot hd' hc ht
  refine ⟨i, le_of_mul_le_mul_right ?_ ht⟩
  linarith only [mul_le_mul_of_nonneg_right hi hr₀, hmiss,
    mul_le_mul_of_nonneg_right hang' hg.le, sq_nonneg g]

private lemma far_label {u : Pt} (hr : 1 ≤ R) (hg : 0 < g) (hp : len (q-p) ≤ 1000*g)
    (hfar : g ≤ 100 * (len (q-p) * R)) (ht : len (u-p) * R ≤ g / 1000) :
    cmp (J R) g (len (u-q)) := by
  have hr₀ := zero_le_one.trans hr
  refine label hr hg ?_ ?_
  · rw [len_sub q p] at hp
    linarith only [tri u p q, hp, le_mul_of_one_le_right (len_nn (u-p)) hr, ht, hg]
  · have htri := tri q u p
    rw [len_sub q u] at htri
    linarith only [mul_le_mul_of_nonneg_right htri hr₀, hfar, ht, hg,
      mul_le_mul_of_nonneg_right (J_lower hr) (len_nn (u-q)), mul_nonneg (len_nn (u-q)) hr₀]

private structure Row (R : ℝ) (q o r p a b c : Pt) (g : ℝ) : Prop where
  baseA : eqOne o q
  baseB : eqOne r q
  small : 10000000 * R * g ≤ 1
  anti : len (a+b-2•p) ≤ 2*g
  angleA : 1000*g ≤ ang p a c
  angleB : 1000*g ≤ ang p b c
  close : len (q-p) ≤ 1000*g
  upperA : weight o q a ≤ 3000*g
  upperB : weight r q b ≤ 3000*g

private lemma Row.swap (h : Row R q o r p a b c g) : Row R q r o p b a c g :=
  ⟨h.baseB, h.baseA, h.small, by rw [add_comm]; exact h.anti, h.angleB, h.angleA,
    h.close, h.upperB, h.upperA⟩

private lemma Row.middle (h : Row R q o r p a b c g) (hr : 1 ≤ R) (hg : 0 < g)
    (hy : g ≤ 100 * weight r q b) : cmp (J R) g (weight r q b) := by
  have hn : 0 < weight r q b := by linarith only [hg, hy]
  exact label hr hg h.upperB (hy.trans (mul_le_mul_of_nonneg_right
    (by linarith only [hr, J_lower hr]) hn.le))

/-- The second label supplies a scale. Either the vertex is close enough to
make a reversed fan, or the foot distance gives a matching third label. -/
private lemma light_cases (hr : 1 ≤ R) (reg : Regular p a b c)
    (h : Row R q o r p a b c (gap p a b c)) (hy : gap p a b c ≤ 100 * weight r q b)
    (ht : J R * weight o q a ≤ gap p a b c) :
    Tip 1000000 R true o q (weight r q b) p a b c ∨
    ∃ i, cmp (J R) (gap p a b c) (len (foot o c i - q)) := by
  have hg := gap_pos reg
  obtain ⟨hx, hm⟩ := light hr hg ht
  by_cases hp : 100 * (len (q-p) * R) ≤ gap p a b c
  · left
    have hr₀ := zero_le_one.trans hr
    have hn : 0 < weight r q b := by linarith only [hg, hy]
    refine ⟨reg, ?_, ⟨hn, ?_, ?_⟩, ?_, ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right h.upperB hr₀, h.small, mul_nonneg hr₀ hg.le]
    · linarith only [hy, hn]
    · linarith only [h.upperB, hg]
    · rw [len_sub a o]
      linarith only [hx, hy, hg]
    · rw [len_sub q p] at hp
      exact ⟨by linarith only [h.anti, hy, hn], by linarith only [hp, hy]⟩
  · right
    obtain ⟨i, hi⟩ := proxy hr hg (gap_le reg) reg.ia reg.ic h.baseA h.angleA h.close hx hm
    exact ⟨i, far_label hr hg h.close (le_of_not_ge hp) hi⟩

private def Small (R : ℝ) (d : Draw) (E : System) : Prop :=
  Opp d E ∧ Tight d E ∧ ∀ e ∈ E, 10000000 * R * d.g e ≤ 1

private lemma band_or_small (hr : 1 ≤ R) (h : Dense (fun d E => Opp d E ∧ Tight d E)) :
    Dense (Band (10000000 * R)) ∨ Dense (Small R) := by
  apply h.either
  rintro d E hg _ ⟨hop, ht⟩
  refine ⟨fun e => 1 ≤ 10000000 * R * d.g e, ?_⟩
  intro F hs _
  constructor
  · intro hl
    refine ⟨1, zero_lt_one, ?_⟩
    intro e he
    refine ⟨zero_lt_one, (gap_le (hg.reg e (hs he))).trans ?_, hl e he⟩
    linarith only [hr]
  · intro hl
    exact ⟨fun e he => hop e (hs he), fun e he f hf => ht e (hs he) f (hs hf),
      fun e he => le_of_not_ge (hl e he)⟩

private def Based (R : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ (m : ℝ) (q o r : Pt), 0 < m ∧ len (o+r-2•q) ≤ 2*m ∧ ∀ e ∈ E, m ≤ d.g e ∧
    Row R q o r (d.p e) (d.x e) (d.y e) (d.z e) (d.g e)

/-- First fix a common first-coordinate partner for each middle coordinate.
Use the partner of the minimum-gap retained edge as the reference `s`; it
still has gap at most every retained gap, and lies in the original system. -/
private lemma based (h : Dense (Small R)) : Dense (Based R) := by
  apply h.anchored
  rintro d E hg _ ⟨hop, ht, hsmall⟩
  refine ⟨fst, le_max_left _ _, d.g, fun e t => mid e = mid t, ?_,
    mid, (le_max_left _ _).trans (le_max_right _ _), hg.slim.1, fun _ _ _ _ h => h⟩
  rintro F hs hn ⟨i, partner⟩
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image F d.g hn
  obtain ⟨s, hsE, hsi, _, hsf⟩ := partner f hf
  have rs := hg.reg s hsE
  have os := (hop s hsE).1
  refine ⟨d.g s, d.p s, d.x s, d.y s, gap_pos rs, os, ?_⟩
  intro e he
  have hse := hsf.trans (hmin e he)
  have re := hg.reg e (hs he)
  obtain ⟨hp, hx, hy⟩ := ht e (hs he) s hsE hse
  obtain ⟨ha, hax, hay⟩ := hop e (hs he)
  obtain ⟨t, htE, hti, htm, hte⟩ := partner e he
  have rt := hg.reg t htE
  have hd := deficit rt.ia rt.ib
    ((hop t htE).1.trans (mul_le_mul_of_nonneg_left hte (by norm_num)))
  rw [show d.x t = d.x s from congrArg d.a (hti.trans hsi.symm),
      show d.y t = d.y e from congrArg d.b htm.symm] at hd
  obtain ⟨wa, wb⟩ := weights re.ia re.ib rs.ia ha
    (os.trans (mul_le_mul_of_nonneg_left hse (by norm_num))) hd hp hx hy
  exact ⟨hse, rs.ia, rs.ib, hsmall e (hs he), ha, hax, hay, hp, wa, wb⟩

private def EitherSide (R : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ q o r : Pt, ∀ e ∈ E, Row R q o r (d.p e) (d.x e) (d.y e) (d.z e) (d.g e) ∧
    (d.g e ≤ 100 * weight o q (d.x e) ∨ d.g e ≤ 100 * weight r q (d.y e))

private lemma band_or_sides (h : Dense (Based R)) : Dense (Band 100) ∨ Dense (EitherSide R) := by
  apply h.either
  rintro d E hg _ ⟨m, q, o, r, hm, ho, hbase⟩
  refine ⟨fun e => d.g e ≤ 100*m, ?_⟩
  intro F hs _
  constructor
  · intro hl
    refine ⟨m, hm, ?_⟩
    intro e he
    exact ⟨hm, hl e he, by linarith only [hm, (hbase e (hs he)).1]⟩
  · intro hl
    refine ⟨q, o, r, ?_⟩
    intro e he
    have reg := hg.reg e (hs he)
    refine ⟨(hbase e (hs he)).2, large_weight reg.ia reg.ib (gap_pos reg) (min_le_left _ _) ?_⟩
    linarith only [ho, hl e he]

private def Oriented (R : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ q o r : Pt, ∀ e ∈ E, Row R q o r (d.p e) (d.x e) (d.y e) (d.z e) (d.g e) ∧
    d.g e ≤ 100 * weight r q (d.y e)

private lemma gap_swap (p a b c : Pt) : gap p b a c = gap p a b c := by
  rw [gap, gap, ang_symm p b a, ang_symm p a c, ang_symm p c b, min_comm (ang p c a)]

private lemma orient (h : Dense (EitherSide R)) : Dense (Oriented R) := by
  suffices hs : Dense (Oriented R) ∨ Dense (fun d E => Oriented R (flipD d) (flipE E)) from
    hs.elim id (fun hf => hf.flip (fun _ _ _ _ h => h))
  apply h.either
  rintro d E _ _ ⟨q, o, r, hrow⟩
  refine ⟨fun e => d.g e ≤ 100 * weight r q (d.y e), ?_⟩
  intro F hs _
  constructor
  · exact fun hl => ⟨q, o, r, fun e he => ⟨(hrow e (hs he)).1, hl e he⟩⟩
  · intro hl
    refine ⟨q, r, o, ?_⟩
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    change Row R q r o (d.p t) (d.y t) (d.x t) (d.z t) (gap (d.p t) (d.y t) (d.x t) (d.z t)) ∧
      gap (d.p t) (d.y t) (d.x t) (d.z t) ≤ 100 * weight o q (d.x t)
    rw [gap_swap]
    have h := hrow t (hs ht)
    exact ⟨h.1.swap, h.2.resolve_right (hl t ht)⟩

private def Paired (K : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ u v : ℕ → ℝ, ∀ e ∈ E, cmp K (d.g e) (u (fst e)) ∧ cmp K (d.g e) (v (mid e))

private def LightRows (R : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ q o r : Pt, ∀ e ∈ E, Row R q o r (d.p e) (d.x e) (d.y e) (d.z e) (d.g e) ∧
    d.g e ≤ 100 * weight r q (d.y e) ∧ J R * weight o q (d.x e) ≤ d.g e

private lemma first_split (hr : 1 ≤ R) (h : Dense (Oriented R)) :
    Dense (Paired (J R)) ∨ Dense (LightRows R) := by
  apply h.either
  rintro d E hg _ ⟨q, o, r, hrow⟩
  refine ⟨fun e => d.g e ≤ J R * weight o q (d.x e), ?_⟩
  intro F hs _
  constructor
  · intro hl
    refine ⟨fun i => weight o q (d.a i), fun j => weight r q (d.b j), ?_⟩
    intro e he
    obtain ⟨row, hw⟩ := hrow e (hs he)
    have hg' := gap_pos (hg.reg e (hs he))
    exact ⟨label hr hg' row.upperA (hl e he), row.middle hr hg' hw⟩
  · intro hl
    refine ⟨q, o, r, ?_⟩
    intro e he
    obtain ⟨row, hw⟩ := hrow e (hs he)
    exact ⟨row, hw, le_of_not_ge (hl e he)⟩

private def Ending (R : ℝ) : Option Bool → Draw → System → Prop
  | none => Fan 1000000 R
  | some _ => fun d E => Paired (J R) (rotD d) (rotE E)

private lemma gap_rot (p a b c : Pt) : gap p b c a = gap p a b c := by
  simp only [gap, min_comm, min_left_comm]

/-- A single three-color restriction selects the fan case or a fixed sign of
`foot`. In the latter case rotate the middle and last labels into place. -/
private lemma last_split (hr : 1 ≤ R) (h : Dense (LightRows R)) :
    Dense (Paired (J R)) ∨ Dense (Fan 1000000 R) := by
  suffices hc : ∃ i, Dense (Ending R i) by
    obtain ⟨i, hi⟩ := hc
    cases i with
    | none => exact Or.inr hi
    | some _ => exact Or.inl (hi.rot fun _ _ _ _ h => h)
  apply h.pass (R := Ending R)
  rintro d E hg _ ⟨q, o, r, hrow⟩
  let v (j : ℕ) := weight r q (d.b j)
  let w (i : Bool) (k : ℕ) := len (foot o (d.c k) i - q)
  let test (e : Edge) (s : Option Bool) : Prop := match s with
    | none => Tip 1000000 R true o q (v (mid e)) (d.p e) (d.x e) (d.y e) (d.z e)
    | some i => cmp (J R) (d.g e) (w i (lst e))
  have color (e : Edge) (he : e ∈ E) : ∃ i, test e i := by
    obtain ⟨row, hw, ht⟩ := hrow e he
    rcases light_cases hr (hg.reg e he) row hw ht with htip | ⟨i, hi⟩
    · exact ⟨none, htip⟩
    · exact ⟨some i, hi⟩
  choose! f hf using color
  refine ⟨f, ?_⟩
  intro s F hs _ hF
  have htest (e : Edge) (he : e ∈ F) : test e s := by
    rw [← hF e he]
    exact hf e (hs he)
  cases s with
  | none => exact ⟨true, o, q, v, htest⟩
  | some i =>
    refine ⟨v, w i, ?_⟩
    intro e he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    change cmp (J R) (gap (d.p t) (d.y t) (d.z t) (d.x t)) (v (mid t)) ∧
      cmp (J R) (gap (d.p t) (d.y t) (d.z t) (d.x t)) (w i (lst t))
    rw [gap_rot]
    obtain ⟨row, hw, _⟩ := hrow t (hs ht)
    exact ⟨row.middle hr (gap_pos (hg.reg t (hs ht))) hw, htest t ht⟩

end OppAux

open OppAux in
theorem opp_band (h : Dense (fun d E => Opp d E ∧ Tight d E)) : Banded := by
  obtain ⟨R, hr, fan⟩ := fan_band 1000000 (by norm_num)
  rcases band_or_small hr h with hb | hs
  · exact ⟨10000000 * R, by linarith only [hr], hb⟩
  rcases band_or_sides (based hs) with hb | ho
  · exact ⟨100, by norm_num, hb⟩
  have hj : 1 ≤ J R := by linarith only [hr, J_lower hr]
  have finish (hp : Dense (Paired (J R))) : Banded := common hp _ hj (fun _ _ _ _ h => h)
  rcases first_split hr (orient ho) with hp | hl
  · exact finish hp
  exact (last_split hr hl).elim finish fan

end Erdos104.A
