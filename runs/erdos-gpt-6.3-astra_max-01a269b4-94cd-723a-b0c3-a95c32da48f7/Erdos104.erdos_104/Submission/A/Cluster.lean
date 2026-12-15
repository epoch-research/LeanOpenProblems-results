import Submission.A.Case

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu
variable {P Q : Draw → System → Prop}

namespace ClusterAux

/-- Remember the original system: `P` need not be inherited by subsystems. -/
lemma bounded (h : Dense P) : Dense (fun d F =>
    (∃ E, Good d E ∧ E.Nonempty ∧ P d E ∧ F ⊆ E) ∧
    ∃ o : Pt, ∀ e ∈ F, len (d.p e - o) ≤ 3) := by
  apply h.anchored
  intro d E hg he hp
  refine ⟨fst, le_max_left _ _, fun _ => 0, fun e t => mid e = mid t, ?_,
    mid, (le_max_left _ _).trans (le_max_right _ _), hg.slim.1, fun _ _ _ _ h => h⟩
  rintro F hs _ ⟨i, hi⟩
  refine ⟨⟨E,hg,he,hp,hs⟩,d.a i,?_⟩
  intro e hem
  obtain ⟨t, ht, ht₁, ht₂, _⟩ := hi e hem
  -- The witness t joins the common first center to the second center of e.
  have hx : d.x t = d.a i := congrArg d.a ht₁
  have hy : d.y e = d.y t := congrArg d.b ht₂
  calc
    _ ≤ len (d.p e - d.y e) + len (d.y e - d.a i) := tri _ _ _
    _ ≤ len (d.p e - d.y e) + (len (d.y e - d.p t) + len (d.p t - d.a i)) :=
      add_le_add_right (tri _ _ _) _
    _ = 3 := by
      rw [len_unit (hg.reg e (hs hem)).ib, hy, len_sub, len_unit (hg.reg t ht).ib,
        ← hx, len_unit (hg.reg t ht).ia]
      norm_num

/-- A single finite coloring works on all translates of the bounded region. -/
lemma colors {r : ℝ} (hr : 0 < r) :
    ∃ s : Set Pt, s.Finite ∧ ∃ q : Pt → s, ∀ {o v w : Pt},
      len (v-o) ≤ 4 → len (w-o) ≤ 4 → q (v-o) = q (w-o) → len (v-w) ≤ r := by
  obtain ⟨s, _, hs, cover⟩ := (isCompact_closedBall (0 : Pt) 4).finite_cover_balls
    (show 0 < r/4 by positivity)
  have pick (v : Pt) (hv : len v ≤ 4) : ∃ i : s, dist v (i : Pt) < r/4 := by
    have hm : v ∈ Metric.closedBall (0 : Pt) 4 := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact (len_norm v).1.trans hv
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.mp (cover hm)
    exact ⟨⟨x,hx⟩, Metric.mem_ball.mp h⟩
  have : Nonempty s := (pick 0 (by simp)).nonempty
  choose! q hq using pick
  refine ⟨s,hs,q,?_⟩
  intro o v w hv hw he
  have h₁ := hq (v-o) hv
  rw [he] at h₁
  have hd := (dist_triangle_right (v-o) (w-o) (q (w-o) : Pt)).trans_lt
    (add_lt_add h₁ (hq (w-o) hw))
  rw [dist_eq_norm, show v-o-(w-o) = v-w by abel] at hd
  exact (len_norm _).2.trans (by linarith only [hd])

end ClusterAux

theorem cluster {r : ℝ} (hr : 0 < r) (h : Dense P)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∀ F ⊆ E, F.Nonempty → Cluster r d F → Q d F) :
    Dense Q := by
  obtain ⟨s, hs, q, hq⟩ := ClusterAux.colors hr
  have := hs.to_subtype
  refine ((ClusterAux.bounded h).pass (R := fun _ : s × s × s × s => Q) ?_).choose_spec
  rintro d E hg _ ⟨⟨A,ha,hn,hp,hs⟩, o, ho⟩
  have bp (e : Edge) (he : e ∈ E) : len (d.p e - o) ≤ 4 :=
    (ho e he).trans (by norm_num)
  have bound (e : Edge) (he : e ∈ E) {a : Pt} (hu : eqOne a (d.p e)) : len (a-o) ≤ 4 := by
    apply (tri a (d.p e) o).trans
    rw [len_sub a, len_unit hu]
    linarith only [ho e he]
  refine ⟨fun e => (q (d.p e-o), q (d.x e-o), q (d.y e-o), q (d.z e-o)), ?_⟩
  intro i F hF hne hi
  apply f d A ha hn hp F (Finset.Subset.trans hF hs) hne
  intro e he t ht
  have heq := (hi e he).trans (hi t ht).symm
  simp only [Prod.mk.injEq] at heq
  have u := hg.reg e (hF he)
  have v := hg.reg t (hF ht)
  exact ⟨hq (bp e (hF he)) (bp t (hF ht)) heq.1,
    hq (bound e (hF he) u.ia) (bound t (hF ht) v.ia) heq.2.1,
    hq (bound e (hF he) u.ib) (bound t (hF ht) v.ib) heq.2.2.1,
    hq (bound e (hF he) u.ic) (bound t (hF ht) v.ic) heq.2.2.2⟩

end Erdos104.A
