import Submission.M.Base

/-! Keep a gap band while finding a common first center, then put a selected
incident point and center at the origin and the north pole of the chart. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu

namespace RoughAux

variable {K : ℝ}

section Classification
open A.CasesAux

/-- Attach the same scale to every edge test, including after cyclic relabeling. -/
def Batch (K : ℝ) (T : Test) (d : Draw) (E : System) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ e ∈ E, cmp K (d.g e) t ∧ T (d.p e) (d.x e) (d.y e) (d.z e) (d.g e)

variable {T U : Test}

lemma branch_band (h : Dense (Batch K (fork T U))) : Dense (Batch K T) ∨ Dense (Batch K U) := by
  apply h.either
  rintro d E _ _ ⟨t, ht, hp⟩
  refine ⟨fun e => T (d.p e) (d.x e) (d.y e) (d.z e) (d.g e), ?_⟩
  intro F hs _
  constructor
  · exact fun ha => ⟨t, ht, fun e he => ⟨(hp e (hs he)).1, ha e he⟩⟩
  · exact fun ha => ⟨t, ht, fun e he => ⟨(hp e (hs he)).1,
      Or.resolve_left (hp e (hs he)).2 (ha e he)⟩⟩

lemma rotate_band (h : Dense (Batch K (turn T))) : Dense (Batch K T) := by
  apply h.rot
  rintro d E _ _ ⟨t, ht, hp⟩
  refine ⟨t, ht, ?_⟩
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  have cyc (p a b c : Pt) : gap p b c a = gap p a b c := by
    simp only [gap, min_comm, min_left_comm]
  change cmp K (gap (d.p f) (d.y f) (d.z f) (d.x f)) t ∧
    T (d.p f) (d.y f) (d.z f) (d.x f) (gap (d.p f) (d.y f) (d.z f) (d.x f))
  rw [cyc]
  exact hp f hf

lemma choose_band (h : Dense (Batch K (anyTurn T))) : Dense (Batch K T) := by
  unfold anyTurn at h
  rcases branch_band h with h | h
  · exact h
  rcases branch_band h with h | h
  · exact rotate_band h
  · exact rotate_band (rotate_band h)

lemma cluster_band (h : Dense (Batch K T)) :
    Dense (fun d E => Band K d E ∧ Cluster (1/100) d E ∧ every T d E) := by
  apply cluster (by norm_num : (0:ℝ) < 1/100) h
  rintro d E _ _ ⟨t, ht, hp⟩ F hs _ hc
  exact ⟨⟨t, ht, fun e he => (hp e (hs he)).1⟩, hc, fun e he => (hp e (hs he)).2⟩

lemma alternatives (h : Dense (Band K)) :
    Dense (fun d E => Band K d E ∧ Cluster (1/100) d E ∧ Same 10000 d E) ∨
    Dense (fun d E => Band K d E ∧ Cluster (1/100) d E ∧ Opp d E) := by
  have hm : Dense (Batch K minimum) := by
    apply choose_band
    apply h.imp
    rintro d E _ _ ⟨t, ht, hp⟩
    exact ⟨t, ht, fun e he => ⟨hp e he, hasMinimum (d.p e) (d.x e) (d.y e) (d.z e)⟩⟩
  have hc : Dense (Batch K (fork (anyTurn CasesAux.near) opposite)) := by
    apply hm.imp
    rintro d E hg _ ⟨t, ht, hp⟩
    refine ⟨t, ht, ?_⟩
    intro e he
    exact ⟨(hp e he).1, classify (hg.reg e he) (gap_pos (hg.reg e he)) (hp e he).2⟩
  rcases branch_band hc with hs | ho
  · exact Or.inl (cluster_band (choose_band hs))
  · exact Or.inr (cluster_band ho)

end Classification

/-- An actual edge `f` supplies the origin and the first center for the chart. -/
def Ready (K : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∃ f ∈ E, ∀ e ∈ E, cmp K (d.g e) t ∧
    len (d.p e - d.p f) ≤ 1/100 ∧ len (d.x e - d.x f) ≤ 20000 * d.g e ∧
    (len (d.x e - d.y e) ≤ 10000 * d.g e ∨ d.anti e ≤ 2 * d.g e)

lemma ready (h : Dense (Band K)) : Dense (Ready K) := by
  rcases alternatives h with hs | ho
  · apply hs.anchored
    rintro d E hg _ ⟨⟨t, ht, hb⟩, hc, ha⟩
    refine ⟨mid, (le_max_left _ _).trans (le_max_right _ _), d.g, fun e i => fst e = fst i,
      ?_, fst, le_max_left _ _, ApiAux.revPair hg.slim.1, fun _ _ _ _ h => h⟩
    rintro F hF hn ⟨j, hj⟩
    -- Every retained first center has a partner on the common second circle.
    have close (e : Edge) (he : e ∈ F) : len (d.x e - d.b j) ≤ 10000 * d.g e := by
      obtain ⟨i, hi, hy, hx, hle⟩ := hj e he
      rw [Draw.x, hx, ← hy]
      exact (ha i hi).trans (mul_le_mul_of_nonneg_left hle (by norm_num))
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image F d.g hn
    refine ⟨t, ht, f, hf, ?_⟩
    intro e he
    refine ⟨hb e (hF he), (hc e (hF he) f (hF hf)).1, ?_, Or.inl (ha e (hF he))⟩
    apply (tri (d.x e) (d.b j) (d.x f)).trans
    rw [len_sub (d.b j) (d.x f)]
    linarith only [close e he, close f hf, hmin e he]
  · apply tight ho (fun _ _ _ hp => hp.2)
    rintro d E _ _ ⟨⟨t, ht, hb⟩, hc, ha⟩ F hF hn hT
    obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image F d.g hn
    refine ⟨t, ht, f, hf, ?_⟩
    intro e he
    refine ⟨hb e (hF he), (hc e (hF he) f (hF hf)).1, ?_, Or.inr (ha e (hF he)).1⟩
    rw [len_sub]
    linarith only [(hT e he f hf (hmin e he)).2.1, len_nn (d.x f - d.x e)]

section Motion

/-- For unit `u`, this rotation takes `u` to `(0,1)`. -/
def spin (u v : Pt) : Pt := (det v u, dot v u)
def place (p u v : Pt) : Pt := spin u (v-p)
def moved (p u : Pt) (d : Draw) : Draw :=
  ⟨place p u ∘ d.a, place p u ∘ d.b, place p u ∘ d.c, place p u ∘ d.p⟩

variable {u : Pt}

lemma spin_self (hu : A.sq u = 1) : spin u u = (0,1) := by
  apply Prod.ext
  · change det u u = 0
    unfold det; ring
  · change dot u u = 1
    rw [← hu]; unfold dot A.sq; ring

lemma spin_sq (hu : A.sq u = 1) (v : Pt) : A.sq (spin u v) = A.sq v := by
  have h := det_dot v u
  rw [sq_len, sq_len, hu, mul_one, add_comm] at h
  exact h

lemma spin_det (hu : A.sq u = 1) (v w : Pt) : det (spin u v) (spin u w) = det v w := by
  calc
    _ = det v w * A.sq u := by simp only [spin, det, dot, A.sq]; ring
    _ = _ := by rw [hu, mul_one]

lemma place_sub (p u a b : Pt) : place p u a - place p u b = spin u (a-b) := by
  apply Prod.ext <;> simp only [place, spin, det, dot, Prod.fst_sub, Prod.snd_sub] <;> ring

lemma place_dist (p : Pt) (hu : A.sq u = 1) (a b : Pt) :
    len (place p u a - place p u b) = len (a-b) := by
  rw [place_sub, len, len, spin_sq hu]

lemma place_anti (p : Pt) (hu : A.sq u = 1) (a b v : Pt) :
    len (place p u a + place p u b - 2 • place p u v) = len (a+b-2•v) := by
  have h : place p u a + place p u b - 2 • place p u v = spin u (a+b-2•v) := by
    apply Prod.ext <;> simp only [place, spin, det, dot, two_smul, Prod.fst_sub,
      Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> ring
  rw [h, len, len, spin_sq hu]

lemma moved_gap (p : Pt) (hu : A.sq u = 1) (d : Draw) (e : Edge) : (moved p u d).g e = d.g e := by
  simp only [moved, Draw.g, Draw.x, Draw.y, Draw.z, Function.comp_apply, gap, ang,
    place_sub, spin_det hu]

lemma moved_good (p : Pt) (hu : A.sq u = 1) {d : Draw} {E : System} (hg : Good d E) :
    Good (moved p u d) E := by
  have inj : Function.Injective (place p u) := by
    intro a b he
    apply sub_eq_zero.mp
    apply len_eq_zero.mp
    rw [← place_dist p hu, he, sub_self, len_zero]
  have inc {a v : Pt} (h : eqOne a v) : eqOne (place p u a) (place p u v) := by
    change A.sq (place p u v - place p u a) = 1
    rw [place_sub, spin_sq hu]
    exact h
  have transv {v a b : Pt} (h : tr v a b) : tr (place p u v) (place p u a) (place p u b) := by
    change det (place p u v - place p u a) (place p u v - place p u b) ≠ 0
    rw [place_sub, place_sub, spin_det hu]
    exact h
  refine ⟨hg.slim, fun _ hi _ hj h => hg.ia hi hj (inj h), fun _ hi _ hj h => hg.ib hi hj (inj h),
    fun _ hi _ hj h => hg.ic hi hj (inj h), fun _ hi _ hj h => hg.ip hi hj (inj h), ?_⟩
  intro e he
  have hr := hg.reg e he
  exact ⟨inc hr.ia, inc hr.ib, inc hr.ic, transv hr.ab, transv hr.bc, transv hr.ca⟩

end Motion

lemma normalize (hk : 1 ≤ K) {d : Draw} {E : System} (hg : Good d E) (hr : Ready K d E) :
    ∃ d', Good d' E ∧ ∃ q, Rough (20000*K) q d' E := by
  obtain ⟨t, ht, f, hf, h⟩ := hr
  let p := d.p f
  let u := d.x f - p
  have hu : A.sq u = 1 := by
    unfold u p
    rw [← sq_len, len_sub, len_unit (hg.reg f hf).ia, one_pow]
  have orig : place p u p = 0 := by simp [place, spin, det, dot]
  have pole : place p u (d.x f) = (0,1) := spin_self hu
  -- Clipping the scale at one keeps the upper bound since every gap is at most one.
  have bound (e : Edge) (he : e ∈ E) : d.g e ≤ K * min t 1 := by
    rw [mul_min_of_nonneg _ _ (zero_le_one.trans hk), mul_one]
    exact le_min (h e he).1.2.1 ((gap_le (hg.reg e he)).trans hk)
  refine ⟨moved p u d, moved_good p hu hg, min t 1, lt_min ht zero_lt_one,
    min_le_right _ _, ?_, ?_, ?_, ?_⟩
  · intro e he
    change len (place p u (d.p e)) ≤ 1/100
    rw [← sub_zero (place p u (d.p e)), ← orig, place_dist p hu]
    exact (h e he).2.1
  · intro e he
    rw [moved_gap p hu]
    linarith only [min_le_left t (1:ℝ), ht, (h e he).1.2.2]
  · intro e he
    change len (place p u (d.x e) - (0,1)) ≤ 20000*K * min t 1
    rw [← pole, place_dist p hu]
    linarith only [(h e he).2.2.1, bound e he]
  · intro e he
    have hpos : 0 < d.g e := gap_pos (hg.reg e he)
    rcases (h e he).2.2.2 with ha | ha
    · refine ⟨false, ?_⟩
      change len (place p u (d.x e) - place p u (d.y e)) ≤ 20000*K * min t 1
      rw [place_dist p hu]
      linarith only [ha, bound e he, hpos]
    · refine ⟨true, ?_⟩
      change len (place p u (d.x e) + place p u (d.y e) - 2 • place p u (d.p e)) ≤
        20000*K * min t 1
      rw [place_anti p hu]
      linarith only [ha, bound e he, hpos]

end RoughAux

open RoughAux in
theorem rough (h : Banded) : ∃ K : ℝ, 1 ≤ K ∧ Dense (fun d E => ∃ q, Rough K q d E) := by
  obtain ⟨K, hk, hb⟩ := h
  obtain ⟨δ, hd, H⟩ := ready hb
  refine ⟨20000*K, by linarith only [hk], δ, hd, ?_⟩
  intro n
  obtain ⟨d, E, hg, hr, hn, hl⟩ := H n
  obtain ⟨d', hg', hr'⟩ := normalize hk hg hr
  exact ⟨d', E, hg', hr', hn, hl⟩

end Erdos104.M
