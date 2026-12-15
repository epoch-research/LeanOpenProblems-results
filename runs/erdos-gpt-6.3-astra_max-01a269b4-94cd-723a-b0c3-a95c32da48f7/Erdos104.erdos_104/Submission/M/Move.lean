import Submission.M.Raw

/-! Recenter the small chart at one of the incidences, retaining the angular scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu Face

namespace MoveAux
open RoughAux ConeAux

variable {K q η ε : ℝ} {p t a b x : Pt}

/-- On the small disk, chart diameter controls ordinary diameter, even when `q`
is very small. This also applies to the stronger diameter in the mixed case. -/
lemma diameter (hq : 0 < q) (hq' : q ≤ 1) (hp : len p ≤ 1/100) (ht : len t ≤ 1/100)
    (hd : ‖z q p - z q t‖ ≤ η) : len (p-t) ≤ 4*η := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hd
  have he : 0 ≤ η := (abs_nonneg _).trans hd.1
  have eq : 2*(p-t).2 = 2*q*(z q p-z q t).2 + dot (p+t) (p-t) := by
    simp only [z, dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    field_simp
    ring
  have hy : 2*|(p-t).2| ≤ 2*η + 1/50*len (p-t) := calc
    _ = |2*(p-t).2| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ |2*q*(z q p-z q t).2| + |dot (p+t) (p-t)| := by rw [eq]; exact abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_pos (show 0 < 2*q by positivity)]
      apply add_le_add (mul_le_mul (by linarith only [hq']) hd.2 (abs_nonneg _) (by norm_num))
      exact (dot_le _ _).trans (mul_le_mul_of_nonneg_right
        (by linarith only [hp, ht, len_add p t]) (len_nn _))
  have hn : ‖p-t‖ ≤ η + 1/100*len (p-t) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply max_le
    · exact hd.1.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (len_nn _)))
    · linarith only [hy]
  linarith only [hn, (len_norm (p-t)).2, he]

/-- The vertical coordinate changes by an error involving the old pole and the
new one, not by a general rotation of the flattened chart. -/
lemma vertical (hq : 0 < q) (hu : A.sq (x-t) = 1) (p : Pt) :
    (z q (place t (x-t) p)).2 = (z q p-z q t).2 + dot (p-t) (x-pole)/q := by
  have s (v : Pt) : (z q v).2 = (2*v.2 - A.sq v)/(2*q) := by simp only [z, A.sq, sub_sub]
  rw [Prod.snd_sub, s, s, s, place, spin_sq hu]
  simp only [spin, pole, dot, A.sq, Prod.fst_sub, Prod.snd_sub]
  field_simp
  ring

lemma tiny (hq : 0 < q) (hu : A.sq (x-t) = 1) (hx : len (x-pole) ≤ K*q)
    (hd : ‖z q p-z q t‖ ≤ η) (hp : len (p-t) ≤ 4*η)
    (he : 4*η ≤ ε) (he' : η + 4*η*K ≤ ε) : ‖z q (place t (x-t) p)‖ ≤ ε := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  apply max_le
  · apply (fst_abs (place t (x-t) p)).trans
    rw [place, len, spin_sq hu]
    exact hp.trans he
  · rw [vertical hq hu]
    apply (abs_add_le _ _).trans
    refine le_trans (add_le_add ?_ ?_) he'
    · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hd
      exact (le_max_right _ _).trans hd
    · rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
      exact ((dot_le _ _).trans (mul_le_mul hp hx (len_nn _) ((len_nn _).trans hp))).trans_eq
        (by ring)

lemma ang_bound (ha : len (a-pole) ≤ 2*(K*q)) (hb : eqOne b p) :
    ang p a b ≤ |w b p| + 2*(K*q) := by
  rw [ang, show det (p-a) (p-b) = w b p + det (pole-a) (p-b) by
    simp only [w, pole, det, Prod.fst_sub, Prod.snd_sub]; ring]
  apply (abs_add_le _ _).trans
  refine add_le_add le_rfl ((det_le _ _).trans ?_)
  rw [len_unit hb, mul_one, len_sub pole a]
  exact ha

lemma steep_bound (hq : 0 < q) (hη : 0 < η) (hsmall : 2*η*K ≤ 1/2) (he : 2*η ≤ ε)
    (ha : len (a-pole) ≤ 2*(K*q)) (hb : eqOne b p) (h : q ≤ η * ang p a b) :
    q ≤ ε * |w b p| := by
  have h' := h.trans (mul_le_mul_of_nonneg_left (ang_bound ha hb) hη.le)
  apply le_trans _ (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  linarith only [h', mul_le_mul_of_nonneg_right hsmall hq.le]

variable {r : Pt} {d : Draw} {E : System} {T : Regime}

lemma len_place (t : Pt) (hu : A.sq r = 1) (p : Pt) : len (place t r p) = len (p-t) := by
  rw [place, len, spin_sq hu]; rfl

lemma move_u (t r : Pt) (d : Draw) (e : Edge) (i : R) :
    u (moved t r d) e i = place t r (u d e i) := by
  simp only [u, ctr, moved, Function.comp_apply]
  split_ifs <;> rfl

lemma move_pair (t : Pt) (hu : A.sq r = 1) (hk : K*q ≤ 3*K*q) {s : Bool}
    (h : near q K s p a b) : near q (3*K) s (place t r p) (place t r a) (place t r b) := by
  cases s
  · change len (place t r a - place t r b) ≤ _
    rw [place_dist t hu]
    exact (show len (a-b) ≤ K*q from h).trans hk
  · change len (place t r a + place t r b - 2 • place t r p) ≤ _
    rw [place_anti t hu]
    exact (show len (a+b-2•p) ≤ K*q from h).trans hk

/-- Compare each center to the new pole by way of its first center. -/
lemma move_face (hq : 0 < q) (hη : 0 < η) (hsmall : 2*η*K ≤ 1/2) (he : 2*η ≤ ε)
    (hu : A.sq r = 1) (ha : len (place t r a-pole) ≤ 2*(K*q))
    (hb : eqOne (place t r b) (place t r p)) (s : Face)
    (h : match s with
      | top => near q K false p a b
      | bot => near q K true p a b
      | steep => q ≤ η * ang p a b) : placeOK (3*K) q ε (place t r p) (place t r b) s := by
  cases s with
  | top =>
    change len (a-b) ≤ K*q at h
    change len (place t r b - pole) ≤ _
    apply (tri _ (place t r a) _).trans
    rw [place_dist t hu, len_sub b a]
    linarith only [ha, h]
  | bot =>
    change len (a+b-2•p) ≤ K*q at h
    change len (pole+place t r b-2•place t r p) ≤ _
    have ht := len_add (pole-place t r a) (place t r a+place t r b-2•place t r p)
    rw [show pole-place t r a+(place t r a+place t r b-2•place t r p) =
          pole+place t r b-2•place t r p by abel, len_sub pole, place_anti t hu] at ht
    linarith only [ha, ht, h]
  | steep =>
    apply steep_bound hq hη hsmall he ha hb
    rw [ang, place_sub, place_sub, spin_det hu]
    exact h

lemma recenter (hk : 1 ≤ K) (hη : 0 < η) (hs : 400*K*η ≤ 1) (he : 400*K*η ≤ ε)
    (hn : E.Nonempty) (hg : Good d E) (h : Raw K η q d E T) :
    ∃ d', Good d' E ∧ Arc (3*K) ε q d' E T := by
  obtain ⟨f,hf⟩ := hn
  let t := d.p f
  let r := d.x f - t
  let d' := moved t r d
  have hu : A.sq r = 1 := by
    unfold r t
    rw [← sq_len, len_sub, len_unit (hg.reg f hf).ia, one_pow]
  have hg' : Good d' E := moved_good t hu hg
  have hr := h.base
  have hK := mul_le_mul_of_nonneg_right hk hη.le
  have hq : 0 < K*q := mul_pos (zero_lt_one.trans_le hk) hr.pos
  have hε : 4*η ≤ ε := by linarith only [he, hK, hη]
  have close (e : Edge) (he : e ∈ E) {s : ℝ} (hd : ‖z q (d.p e)-z q t‖ ≤ s) :
      len (d.p e-t) ≤ 4*s := diameter hr.pos hr.le (hr.small e he) (hr.small f hf) hd
  have left (e : Edge) (he : e ∈ E) : len (place t r (d.x e)-pole) ≤ 2*(K*q) := by
    rw [← show place t r (d.x f) = pole from spin_self hu, place_dist t hu]
    apply (tri _ pole _).trans
    rw [len_sub pole]
    have h₁ : len (d.x e-pole) ≤ K*q := hr.left e he
    have h₂ : len (d.x f-pole) ≤ K*q := hr.left f hf
    linarith only [h₁, h₂]
  refine ⟨d', hg', ⟨hr.pos, hr.le, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he'
    change len (place t r (d.p e)) ≤ _
    rw [len_place t hu]
    exact (close e he' (h.close e he' f hf)).trans (by linarith only [hs, hK])
  · intro e he'
    unfold d'
    rw [moved_gap t hu]
    linarith only [hr.wide e he', hr.pos]
  · intro e he'
    exact (left e he').trans (by linarith only [hq])
  · intro e he'
    obtain ⟨s, hpair⟩ := hr.pair e he'
    exact ⟨s, move_pair t hu (by linarith only [hq]) hpair⟩
  · intro e he'
    have hd := h.close e he' f hf
    exact tiny hr.pos hu (hr.left f hf) hd (close e he' hd) hε (by linarith only [hK, he, hη])
  · cases T with
    | none =>
      have h₁ : 1 ≤ K*q := h.kind
      change 1 ≤ 3*K*q
      linarith only [h₁]
    | some c =>
      obtain ⟨hqc, h₀, h₁, hm, hc⟩ := h.kind
      refine ⟨by linarith only [hqc, hε, hη], h₀, h₁, ?_, ?_⟩
      · intro hmixed e he'
        apply (fst_abs (place t r (d.p e))).trans
        rw [len_place t hu]
        apply (close e he' (hm hmixed e he' f hf)).trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hε hr.pos.le
      · intro e he' i
        have hb := incident hg' he' i
        unfold d' at hb ⊢
        rw [move_u] at hb ⊢
        exact move_face hr.pos hη (by linarith only [hs, hK, hη])
          (by linarith only [hε, hη]) hu (left e he') hb _ (hc e he' i)

end MoveAux

open MoveAux in
theorem arc (h : plenty Raw) : plenty Arc := by
  obtain ⟨K,T,δ,hk,hδ,H⟩ := h
  refine ⟨3*K,T,δ,by linarith only [hk],hδ,?_⟩
  intro ε hε n
  have hK : 0 < K := zero_lt_one.trans_le hk
  let η := min 1 ε / (400*K)
  have hη : 0 < η := by unfold η; positivity
  have heq : 400*K*η = min 1 ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨d,E,q,hg,hl,hn,hr⟩ := H η hη (n+1)
  have hne : E.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [N] at hn
  obtain ⟨d',hg',ha⟩ := recenter hk hη (heq.le.trans (min_le_left _ _))
    (heq.le.trans (min_le_right _ _)) hne hg hr
  exact ⟨d',E,q,hg',hl,(Nat.le_succ n).trans hn,ha⟩

end Erdos104.M
