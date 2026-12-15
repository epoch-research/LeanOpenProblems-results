import Submission.A.Cluster
import Submission.A.Fan

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace SameAux

/-- Anchor one column using partners with smaller gap in each retained row. -/
private lemma anchor {K : ℝ} (hk : 1 ≤ K) (h : Dense (Same K)) : Dense (Anchor (2*K)) := by
  apply h.anchored
  intro d E hg _ ha
  refine ⟨mid, (le_max_left _ _).trans (le_max_right _ _), d.g, fun e t => fst e = fst t,
    ?_, fst, le_max_left _ _, ApiAux.revPair hg.slim.1, fun _ _ _ _ h => h⟩
  rintro F hs _ ⟨j,hj⟩
  refine ⟨d.b j, ?_⟩
  intro e he
  obtain ⟨t,ht,hy,hx,hle⟩ := hj e he
  have h₁ : len (d.x e - d.b j) ≤ K * d.g e := by
    rw [Draw.x, hx, ← hy]
    exact (ha t ht).trans (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hk))
  constructor
  · linarith only [h₁, len_nn (d.x e - d.b j)]
  · apply (tri (d.y e) (d.x e) (d.b j)).trans
    rw [len_sub (d.y e) (d.x e)]
    linarith only [ha e (hs he), h₁]

private def Oriented (K : ℝ) (d : Draw) (E : System) :=
  ∃ o : Pt, ∀ e ∈ E, len (d.x e-o) ≤ len (d.y e-o) ∧ len (d.y e-o) ≤ K * d.g e

/-- Use the farther center as the middle-coordinate label. -/
private lemma orient {K : ℝ} (h : Dense (Anchor K)) : Dense (Oriented K) := by
  suffices ht : Dense (Oriented K) ∨ Dense (fun d E => Oriented K (flipD d) (flipE E)) from
    ht.elim id (fun hf => hf.flip (fun _ _ _ _ h => h))
  apply h.either
  rintro d E _ _ ⟨o,ho⟩
  refine ⟨fun e => len (d.x e-o) ≤ len (d.y e-o), ?_⟩
  intro F hs _
  constructor
  · exact fun hl => ⟨o, fun e he => ⟨hl e he, (ho e (hs he)).2⟩⟩
  · intro hl
    refine ⟨o, ?_⟩
    intro e he
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    change len (d.y t-o) ≤ len (d.x t-o) ∧
      len (d.x t-o) ≤ K * gap (d.p t) (d.y t) (d.x t) (d.z t)
    have swap (p a b c : Pt) : gap p b a c = gap p a b c := by
      rw [gap, gap, ang_symm p b a, ang_symm p a c, ang_symm p c b, min_comm (ang p c a)]
    rw [swap]
    exact ⟨le_of_not_ge (hl t ht), (ho t (hs ht)).1⟩

private lemma chord_bound {a b o : Pt} (h : len (a-o) ≤ len (b-o)) :
    len (a-b) ≤ 2 * len (b-o) := by
  apply (tri a o b).trans
  rw [len_sub o b, two_mul]
  exact add_le_add_left h _

private lemma wide {K : ℝ} {p a b c o : Pt} (hk : 2 ≤ K) (h : Regular p a b c)
    (hx : len (a-o) ≤ len (b-o)) (hy : len (b-o) ≤ K * gap p a b c) :
    cmp K (gap p a b c) (len (b-o)) := by
  have hl : len (a+b-2•p) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [chord h.ia h.ib, sq_nonneg (len (a-b))]
  have hg : gap p a b c ≤ len (a-b) := by
    refine (min_le_left _ _).trans ?_
    linarith only [ang_prod h.ia h.ib, mul_le_mul_of_nonneg_left hl (len_nn (a-b))]
  have h₂ := hg.trans (chord_bound hx)
  have hp : 0 < len (b-o) := by linarith only [gap_pos h, h₂]
  exact ⟨hp, h₂.trans (mul_le_mul_of_nonneg_right hk hp.le), hy⟩

private def Small (K R : ℝ) (d : Draw) (E : System) :=
  ∃ o : Pt, ∀ e ∈ E, len (d.x e-o) ≤ len (d.y e-o) ∧
    cmp K (d.g e) (len (d.y e-o)) ∧ len (d.y e-o) * R ≤ 1

/-- A large second radius already puts the gap in a fixed band about 1. -/
private lemma band_or_small {K R : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ R) (h : Dense (Oriented K)) :
    Dense (Band (K*R)) ∨ Dense (Small K R) := by
  apply h.either
  rintro d E hg _ ⟨o,ho⟩
  refine ⟨fun e => 1 ≤ len (d.y e-o) * R, ?_⟩
  intro F hs _
  constructor
  · intro hl
    refine ⟨1, zero_lt_one, ?_⟩
    intro e he
    refine ⟨zero_lt_one, (gap_le (hg.reg e (hs he))).trans ?_, (hl e he).trans ?_⟩
    · rw [mul_one]
      exact one_le_mul_of_one_le_of_one_le (by linarith only [hk]) hr
    · rw [mul_right_comm K R]
      exact mul_le_mul_of_nonneg_right (ho e (hs he)).2 (zero_le_one.trans hr)
  · intro hl
    refine ⟨o, ?_⟩
    intro e he
    obtain ⟨hx,hy⟩ := ho e (hs he)
    exact ⟨hx, wide hk (hg.reg e (hs he)) hx hy, le_of_not_ge (hl e he)⟩

/-- If the first radius is comparable too, use both labels. Otherwise the
cluster supplies the base point of a non-reversed fan. -/
private lemma common_or_fan {K R : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ R) (h : Dense (Small K R)) :
    Dense (fun d E => ∃ u v : ℕ → ℝ, ∀ e ∈ E,
      cmp (K*R) (d.g e) (u (fst e)) ∧ cmp (K*R) (d.g e) (v (mid e))) ∨ Dense (Fan K R) := by
  have hr0 := zero_lt_one.trans_le hr
  have hk0 : 0 ≤ K := by linarith only [hk]
  have hc : Dense (fun d E => Small K R d E ∧ Cluster (1/R) d E) := by
    apply cluster (by positivity : 0 < 1/R) h
    rintro d E _ _ ⟨o,ho⟩ F hs _ hF
    exact ⟨⟨o, fun e he => ho e (hs he)⟩, hF⟩
  apply hc.either
  rintro d E hg _ ⟨⟨o,ho⟩,hc⟩
  refine ⟨fun e => len (d.y e-o) ≤ R * len (d.x e-o), ?_⟩
  rintro F hs ⟨i,hi⟩
  constructor
  · intro hl
    refine ⟨fun j => len (d.a j-o), fun j => len (d.b j-o), ?_⟩
    intro e he
    obtain ⟨hx,hw,_⟩ := ho e (hs he)
    have hy := le_mul_of_one_le_left hw.1.le hr
    have hp := pos_of_mul_pos_right (hw.1.trans_le (hl e he)) hr0.le
    exact ⟨ScaleAux.chain hk0 hr0.le hw ⟨hp, hl e he, hx.trans hy⟩,
      ScaleAux.chain hk0 hr0.le hw ⟨hw.1, hy, hy⟩⟩
  · intro hl
    refine ⟨false, o, d.p i, fun j => len (d.b j-o), ?_⟩
    intro e he
    obtain ⟨hx,hw,hsm⟩ := ho e (hs he)
    have hf := le_of_not_ge (hl e he)
    rw [mul_comm R] at hf
    refine ⟨hg.reg e (hs he), hsm, hw, hf, ?_⟩
    exact ⟨(chord_bound hx).trans (mul_le_mul_of_nonneg_right hk hw.1.le),
      (le_div_iff₀ hr0).mp (hc e (hs he) i (hs hi)).1⟩

end SameAux

open SameAux in
theorem same_band {K : ℝ} (hk : 1 ≤ K) (h : Dense (Same K)) : Banded := by
  have hk₂ : 2 ≤ 2*K := by linarith only [hk]
  have hk₁ : 1 ≤ 2*K := by linarith only [hk₂]
  obtain ⟨R,hr,fan⟩ := fan_band (2*K) hk₁
  have hj := one_le_mul_of_one_le_of_one_le hk₁ hr
  rcases band_or_small hk₂ hr (orient (anchor hk h)) with hb | hs
  · exact ⟨_,hj,hb⟩
  rcases common_or_fan hk₂ hr hs with hc | hf
  · exact common hc _ hj (fun _ _ _ _ hp => hp)
  · exact fan hf

end Erdos104.A
