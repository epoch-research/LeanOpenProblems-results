import Submission.CutDense
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Short paths in a cut-dense cluster after losses

The balls used here count all vertices reached in the prescribed cluster. As long as a ball
has at most half the cluster, its cut has enough edges to reach a fixed fraction of the cluster
in one step. This suffices even after losing a bounded number of vertices and edges per vertex.
-/

namespace Erdos184.Routing

open SimpleGraph CutDense
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- A version of cut-density loss stability in terms of the original cluster size. In the cut
with smaller side `a`, the original cut across `a` also counts edges to the forbidden vertices;
its density lower bound includes those vertices before we subtract the losses. -/
theorem restrict_of_loss_on_original {G H : SimpleGraph V} {d : ℝ} {s t : Finset V}
    (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hHG : H ≤ G) (ht : t ⊆ s)
    (hloss : ∀ v ∈ t, (degreeIn (G \ H) s v : ℝ) + ((s \ t).card : ℝ) ≤
      d * (s.card : ℝ) / 4) : IsCutDense H (d / 2) t := by
  classical
  let f := s \ t
  have hft : (f.card : ℝ) + (t.card : ℝ) = (s.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
  have small (a : Finset V) (ha : a ⊆ t) (hab : a.card ≤ (t \ a).card) :
      d / 2 * (a.card : ℝ) * ((t \ a).card : ℝ) ≤ (crossEdges H a (t \ a) : ℝ) := by
    let b := t \ a
    have hfb : f ∪ b = s \ a := Finset.sdiff_union_sdiff_cancel ht ha
    have hdisj : Disjoint f b := (disjoint_sdiff_self_left : Disjoint f t).mono_right Finset.sdiff_subset
    have hc : ((s \ a).card : ℝ) = (f.card : ℝ) + (b.card : ℝ) := by
      rw [← hfb, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
    have hba : (b.card : ℝ) + (a.card : ℝ) = (t.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card ha
    have hle : (a.card : ℝ) ≤ (b.card : ℝ) := by exact_mod_cast hab
    have hsize : (s.card : ℝ) ≤ 2 * (b.card : ℝ) + (f.card : ℝ) := by
      linarith only [hft, hba, hle]
    have hbudget : d * (s.card : ℝ) / 4 ≤ d / 2 * (b.card : ℝ) + d * (f.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hsize hd
      have hf : 0 ≤ d * (f.card : ℝ) := by positivity
      nlinarith only [h, hf]
    have hdeg (v : V) (hv : v ∈ a) :
        (degreeIn G (s \ a) v : ℝ) ≤ (degreeIn H b v : ℝ) + d * (s.card : ℝ) / 4 := by
      have hg : (degreeIn G (s \ a) v : ℝ) =
          (degreeIn G f v : ℝ) + (degreeIn G b v : ℝ) := by
        rw [← hfb, degreeIn_union G hdisj v, Nat.cast_add]
      have he : (degreeIn H b v : ℝ) + (degreeIn (G \ H) b v : ℝ) =
          (degreeIn G b v : ℝ) := by exact_mod_cast degreeIn_subgraph_add_sdiff hHG b v
      have hdel : (degreeIn (G \ H) b v : ℝ) ≤ (degreeIn (G \ H) s v : ℝ) := by
        exact_mod_cast degreeIn_mono (G \ H) (Finset.sdiff_subset.trans ht : b ⊆ s) v
      have hfv : (degreeIn G f v : ℝ) ≤ (f.card : ℝ) := by exact_mod_cast degreeIn_le_card G f v
      linarith only [hg, he, hdel, hfv, hloss v (ha hv)]
    have hcross : (crossEdges G a (s \ a) : ℝ) ≤
        (crossEdges H a b : ℝ) + (a.card : ℝ) * (d * (s.card : ℝ) / 4) := by
      simp only [crossEdges, Nat.cast_sum]
      calc
        _ ≤ ∑ v ∈ a, ((degreeIn H b v : ℝ) + d * (s.card : ℝ) / 4) := Finset.sum_le_sum hdeg
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
    have hcut := hdense a (ha.trans ht)
    rw [hc] at hcut
    have hscale := mul_le_mul_of_nonneg_left hbudget (by positivity : 0 ≤ (a.card : ℝ))
    change d / 2 * (a.card : ℝ) * (b.card : ℝ) ≤ (crossEdges H a b : ℝ)
    nlinarith only [hscale, hcut, hcross]
  intro a ha
  by_cases hab : a.card ≤ (t \ a).card
  · exact small a ha hab
  · have hc : t \ (t \ a) = a := Finset.sdiff_sdiff_eq_self ha
    have hab' : (t \ a).card ≤ (t \ (t \ a)).card := by
      rw [hc]
      exact (lt_of_not_ge hab).le
    have h := small (t \ a) Finset.sdiff_subset hab'
    rw [hc, crossEdges_comm H (t \ a) a] at h
    convert h using 1; ring

open scoped Classical in
private noncomputable def ball (G : SimpleGraph V) (s : Finset V) (x : V) (k : ℕ) : Finset V :=
  s.filter fun v ↦ ∃ p : G.Walk x v, p.length ≤ k ∧ ∀ w ∈ p.support, w ∈ s

omit [DecidableEq V] in
private lemma ball_subset (G : SimpleGraph V) (s : Finset V) (x : V) (k : ℕ) :
    ball G s x k ⊆ s := by
  classical
  exact Finset.filter_subset _ _

omit [DecidableEq V] in
private lemma ball_start {G : SimpleGraph V} {s : Finset V} {x : V} (hx : x ∈ s) (k : ℕ) :
    x ∈ ball G s x k := by
  classical
  refine Finset.mem_filter.mpr ⟨hx, Walk.nil, by simp, ?_⟩
  simpa using hx

omit [DecidableEq V] in
private lemma ball_mono (G : SimpleGraph V) (s : Finset V) (x : V) {k l : ℕ} (hkl : k ≤ l) :
    ball G s x k ⊆ ball G s x l := by
  classical
  intro v hv
  obtain ⟨hs, p, hp, hsup⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hs, p, hp.trans hkl, hsup⟩

private lemma ball_step {G : SimpleGraph V} {d : ℝ} {s : Finset V} {x : V}
    (hdense : IsCutDense G d s) (hx : x ∈ s) (k : ℕ) :
    (ball G s x k).card + d * ((s \ ball G s x k).card : ℝ) ≤
      ((ball G s x (k + 1)).card : ℝ) := by
  classical
  let a := ball G s x k
  let n := (s \ a).filter fun v ↦ 0 < degreeIn G a v
  have has := ball_subset G s x k
  have ha : 0 < (a.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨x, ball_start hx k⟩
  have hsum : crossEdges G (s \ a) a = ∑ v ∈ n, degreeIn G a v := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun v hv hn ↦
      Nat.eq_zero_of_not_pos fun hp ↦ hn (Finset.mem_filter.mpr ⟨hv, hp⟩)
  have hcut := hdense a has
  rw [crossEdges_comm, hsum] at hcut
  have hn : d * ((s \ a).card : ℝ) ≤ (n.card : ℝ) := by
    apply le_of_mul_le_mul_right _ ha
    calc
      _ = d * (a.card : ℝ) * ((s \ a).card : ℝ) := by ring
      _ ≤ ((∑ v ∈ n, degreeIn G a v : ℕ) : ℝ) := hcut
      _ ≤ (n.card : ℝ) * (a.card : ℝ) := by
        exact_mod_cast (Finset.sum_le_card_nsmul n _ _ fun v _ ↦ degreeIn_le_card G a v)
  have hsub : a ∪ n ⊆ ball G s x (k + 1) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact ball_mono G s x (Nat.le_succ k) hv
    · obtain ⟨hvs, hp⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hp
      obtain ⟨hwa, hwv⟩ := Finset.mem_filter.mp hw
      obtain ⟨_, p, hlen, hs⟩ := Finset.mem_filter.mp hwa
      have hv' := (Finset.mem_sdiff.mp hvs).1
      refine Finset.mem_filter.mpr ⟨hv', p.concat hwv.symm, ?_, ?_⟩
      · simpa only [Walk.length_concat] using Nat.succ_le_succ hlen
      · intro u hu
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
        exact hu.elim (hs u) (fun h ↦ h ▸ hv')
  have hdisj : Disjoint a n :=
    (disjoint_sdiff_self_right : Disjoint a (s \ a)).mono_right (Finset.filter_subset _ _)
  have hcnt : (a.card : ℝ) + (n.card : ℝ) ≤ ((ball G s x (k + 1)).card : ℝ) := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h
    exact_mod_cast h
  exact (add_le_add (le_refl (a.card : ℝ)) hn).trans hcnt

private lemma ball_card_lower_of_small {G : SimpleGraph V} {d : ℝ} {s : Finset V} {x : V}
    (hdense : IsCutDense G d s) (hd : 0 ≤ d) (hx : x ∈ s) (k : ℕ)
    (hhalf : ((ball G s x k).card : ℝ) ≤ (s.card : ℝ) / 2) :
    1 + (k : ℝ) * (d * (s.card : ℝ) / 2) ≤ ((ball G s x k).card : ℝ) := by
  induction k with
  | zero =>
    have h := Finset.card_pos.mpr ⟨x, ball_start (G := G) hx 0⟩
    simpa using (show (1 : ℝ) ≤ ((ball G s x 0).card : ℝ) by exact_mod_cast h)
  | succ k ih =>
    have hmono : ((ball G s x k).card : ℝ) ≤ ((ball G s x (k + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (ball_mono G s x (Nat.le_succ k))
    have hsmall := hmono.trans hhalf
    have hsplit : ((s \ ball G s x k).card : ℝ) + ((ball G s x k).card : ℝ) = (s.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (ball_subset G s x k)
    have hrest : (s.card : ℝ) / 2 ≤ ((s \ ball G s x k).card : ℝ) := by
      linarith only [hsmall, hsplit]
    calc
      _ = (1 + (k : ℝ) * (d * (s.card : ℝ) / 2)) + d * ((s.card : ℝ) / 2) := by push_cast; ring
      _ ≤ ((ball G s x k).card : ℝ) + d * ((s \ ball G s x k).card : ℝ) :=
        add_le_add (ih hsmall) (mul_le_mul_of_nonneg_left hrest hd)
      _ ≤ _ := ball_step hdense hx k

/-- A positive-density cluster has short paths between any two of its vertices. The length bound
is given in product form so that it can be used directly with a natural-number budget. -/
theorem exists_short_path {G : SimpleGraph V} {d : ℝ} {s : Finset V} {x y : V} {L : ℕ}
    (hdense : IsCutDense G d s) (hd : 0 < d) (hL : 4 ≤ d * (L : ℝ))
    (hx : x ∈ s) (hy : y ∈ s) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ L ∧ p.support.toFinset ⊆ s := by
  classical
  by_cases hxy : x = y
  · subst y
    exact ⟨Walk.nil, Walk.IsPath.nil, by simp, by simpa⟩
  have hd1 : d ≤ 1 := by
    have hy' : y ∈ s \ {x} :=
      Finset.mem_sdiff.mpr ⟨hy, by simpa only [Finset.mem_singleton] using Ne.symm hxy⟩
    have hs : 0 < ((s \ {x}).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨y, hy'⟩
    have h := hdense {x} (Finset.singleton_subset_iff.mpr hx)
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, crossEdges_singleton_left] at h
    have hdeg : (degreeIn G (s \ {x}) x : ℝ) ≤ ((s \ {x}).card : ℝ) := by
      exact_mod_cast degreeIn_le_card G (s \ {x}) x
    exact le_of_mul_le_mul_right (by simpa using h.trans hdeg) hs
  let k := L / 2
  have hk : 2 * k ≤ L := by dsimp [k]; omega
  have hnear : (L : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    exact_mod_cast (show L ≤ 2 * k + 1 by dsimp [k]; omega)
  have hkd : 1 ≤ (k : ℝ) * d := by
    have h := mul_le_mul_of_nonneg_left hnear hd.le
    nlinarith only [h, hL, hd1]
  have hlarge (z : V) (hz : z ∈ s) : (s.card : ℝ) / 2 < ((ball G s z k).card : ℝ) := by
    by_contra! hsmall
    have hlower := ball_card_lower_of_small hdense hd.le hz k hsmall
    have h := mul_le_mul_of_nonneg_right hkd (by positivity : 0 ≤ (s.card : ℝ) / 2)
    nlinarith only [hlower, h, hsmall]
  have hnd : ¬ Disjoint (ball G s x k) (ball G s y k) := by
    intro hdis
    have hsub := Finset.union_subset (ball_subset G s x k) (ball_subset G s y k)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis] at hc
    have hc' : ((ball G s x k).card : ℝ) + ((ball G s y k).card : ℝ) ≤ (s.card : ℝ) := by
      exact_mod_cast hc
    linarith only [hlarge x hx, hlarge y hy, hc']
  obtain ⟨z, hzx, hzy⟩ := Finset.not_disjoint_iff.mp hnd
  obtain ⟨_, p, hp, hps⟩ := Finset.mem_filter.mp hzx
  obtain ⟨_, q, hq, hqs⟩ := Finset.mem_filter.mp hzy
  let w := p.append q.reverse
  have hlen : w.length ≤ L := by
    simp only [w, Walk.length_append, Walk.length_reverse]
    omega
  refine ⟨w.bypass, w.bypass_isPath, w.length_bypass_le_length.trans hlen, ?_⟩
  intro v hv
  have hv' := w.support_bypass_subset_support (List.mem_toFinset.mp hv)
  simp only [w, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv'
  exact hv'.elim (hps v) (hqs v)

/-- A single short route avoiding a forbidden vertex set and a graph of used edges. The loss
budget counts forbidden vertices (even if outside `s`) and the used degree into `s`. -/
theorem exists_short_path_after_loss {G U : SimpleGraph V} {d : ℝ} {s F : Finset V}
    {x y : V} {L : ℕ} (hdense : IsCutDense G d s) (hd : 0 < d) (hL : 8 ≤ d * (L : ℝ))
    (hx : x ∈ s \ F) (hy : y ∈ s \ F)
    (hloss : ∀ v ∈ s \ F, (degreeIn U s v : ℝ) + (F.card : ℝ) ≤ d * (s.card : ℝ) / 4) :
    ∃ p : G.Walk x y, p.IsPath ∧ p.length ≤ L ∧ p.support.toFinset ⊆ s \ F ∧
      Disjoint p.edgeSet U.edgeSet := by
  classical
  have hle : G \ U ≤ G := sdiff_le
  have hdel : G \ (G \ U) ≤ U := by
    intro v w h
    simp only [SimpleGraph.sdiff_adj] at h
    by_contra hn
    exact h.2 ⟨h.1, hn⟩
  have hF : s \ (s \ F) ⊆ F := by
    intro v hv
    by_contra hn
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1, hn⟩)
  have hd' : IsCutDense (G \ U) (d / 2) (s \ F) := by
    apply restrict_of_loss_on_original hdense hd.le hle Finset.sdiff_subset
    intro v hv
    have hdeg : (degreeIn (G \ (G \ U)) s v : ℝ) ≤ (degreeIn U s v : ℝ) := by
      have hnat : degreeIn (G \ (G \ U)) s v ≤ degreeIn U s v := by
        unfold degreeIn
        apply Finset.card_le_card
        intro w hw
        simp only [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, hdel hw.2⟩
      exact_mod_cast hnat
    have hc : ((s \ (s \ F)).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_le_card hF
    exact (add_le_add hdeg hc).trans (hloss v hv)
  obtain ⟨p, hp, hlen, hsup⟩ := exists_short_path hd' (by positivity)
    (show 4 ≤ d / 2 * (L : ℝ) by linarith only [hL]) hx hy
  refine ⟨p.mapLe hle, hp.mapLe hle, by simpa using hlen, ?_, ?_⟩
  · rwa [Walk.support_mapLe_eq_support]
  · rw [Walk.edgeSet_mapLe_eq_edgeSet]
    refine Set.disjoint_left.mpr fun e he hu ↦ ?_
    have he' := p.edges_subset_edgeSet he
    rw [SimpleGraph.edgeSet_sdiff] at he'
    exact he'.2 hu

end Erdos184.Routing
