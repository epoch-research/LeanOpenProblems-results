import Submission.Dichotomy
import Submission.Binary
import Submission.Clash
import Submission.TopoCut

/-!
# Size of the exceptional sets

A connected set shared by three colors would furnish a family of
virtually binary circles. We use discreteness to rule this out. The same
argument, together with the transverse wedge obstruction for clashing
directions, makes nonexact graphs of interface germs countable.
-/

open Set Filter Topology Metric
noncomputable section
namespace HN

lemma freq_in {x y : ℂ} (hd : dist y x = 1) : ∃ᶠ z in 𝓝 y, dist z x < 1 := by
  have h : y ∈ closure (ball x 1) := by simp [closure_ball x one_ne_zero, hd]
  exact mem_closure_iff_frequently.mp h

lemma freq_out {x y : ℂ} (hd : dist y x = 1) : ∃ᶠ z in 𝓝 y, 1 < dist z x := by
  have h : y ∈ closure (closedBall x 1)ᶜ := by
    simp [closure_compl, interior_closedBall x one_ne_zero, hd]
  exact (mem_closure_iff_frequently.mp h).mono fun _ hz => lt_of_not_ge hz

lemma two_remaining {a b c : C} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∃ d e : C, d ≠ e ∧ ∀ i, i ∉ ({a,b,c} : Set C) ↔ i = d ∨ i = e := by
  have ht : (univ \ {a,b,c} : Set C).ncard = 2 := by
    rw [ncard_sdiff (subset_univ _), ncard_univ, ncard_insert_of_notMem (by simp [ab,ac]),
      ncard_pair bc]
    simp [C]
  obtain ⟨d,e,hde,h⟩ := ncard_eq_two.mp ht
  exact ⟨d,e,hde,fun i => by simpa using Set.ext_iff.mp h i⟩

namespace Paint
variable {S : Cover} (P : Paint S)
include P

lemma avoid_common {A : Set C} {K : Set ℂ} {x : ℂ}
    (hk : IsPreconnected K) (hs : ∀ i ∈ A, K ⊆ S i) (hx : x ∈ K)
    (hn : K.Nontrivial) {t : ℝ} (hp : Patch S x t) : ¬ pal S (rim x t) ⊆ A := by
  intro h
  obtain ⟨i,hi⟩ := P.covers (rim x t)
  obtain ⟨y,hy,ne⟩ := hn.exists_ne x
  have ht : dist y x < 2 := lt_of_le_of_lt
    (P.small i K hk (hs i (h hi)) y hy x hx) (by norm_num)
  have neq : dist y (rim x t) ≠ 1 := fun he =>
    (Set.disjoint_left.mp (P.patch_disjoint hp he (dist_pos.mpr ne) ht)) hi (hs i (h hi) hy)
  have hu := P.shrink (rim x t)
  rw [dist_comm] at neq
  rcases neq.lt_or_gt with hl|hl
  · have f : ∀ᶠ z in 𝓝 (rim x t), dist z y < 1 := isOpen_ball.eventually_mem hl
    obtain ⟨z,hz,hh,ha⟩ := ((freq_out (dist_rim x t)).and_eventually (hu.and f)).exists
    obtain ⟨j,hj⟩ := P.covers z
    exact P.crosses hk (hs j (h (hh hj))) hy hx ha hz hj
  · have f : ∀ᶠ z in 𝓝 (rim x t), 1 < dist z y :=
      (isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := y)))).eventually_mem hl
    obtain ⟨z,hz,hh,ha⟩ := ((freq_in (dist_rim x t)).and_eventually (hu.and f)).exists
    obtain ⟨j,hj⟩ := P.covers z
    exact P.crosses hk (hs j (h (hh hj))) hx hy hz ha hj

lemma thin_three {a b c : C} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    IsTotallyDisconnected (S a ∩ S b ∩ S c) := by
  intro K hs hk
  by_contra hn
  obtain ⟨d,e,_,hde⟩ := two_remaining ab bc ac
  have hA : ∀ i ∈ ({a,b,c} : Set C), K ⊆ S i := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro i (rfl|rfl|rfl) y hy
    · exact (hs hy).1.1
    · exact (hs hy).1.2
    · exact (hs hy).2
  apply hn
  refine (binary_countable P).isTotallyDisconnected _ (fun x hx => ?_) hk
  classical
  have H (t : ℝ) (pt : Patch S x t) :
      d ∈ pal S (rim x t) ∨ e ∈ pal S (rim x t) := by
    obtain ⟨i,hi,ho⟩ := not_subset.mp (P.avoid_common hk hA hx (not_subsingleton_iff.mp hn) pt)
    rcases (hde i).mp ho with rfl|rfl
    · exact .inl hi
    · exact .inr hi
  refine ⟨fun p => decide (d ∈ p), fun s t h₁ h₂ hd => ?_⟩
  have hs' := H s h₁
  have ht' := H t h₂
  rw [Set.disjoint_left] at hd
  simp only [ne_eq, decide_eq_decide]
  grind

lemma thin : IsTotallyDisconnected (triple S) := by
  classical
  rintro K hs hk
  by_contra hn
  have hnt := not_subsingleton_iff.mp hn
  -- Pick a point of least palette size. Locally on K the palette is constant there.
  obtain ⟨_, ⟨x,hx,rfl⟩,hmin⟩ := exists_min_image (pal S '' K) ncard
    (Set.toFinite _) (hnt.nonempty.image _)
  obtain ⟨y,hy,hne⟩ := hnt.exists_ne x
  obtain ⟨a,b,c,ab,bc,ac,ha,hb,hc⟩ := hs hx
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (P.shrink x)
  let L := closedBall x r ∩ (S a ∩ S b ∩ S c)
  let U := ball x (min r (dist y x))
  have inU : x ∈ U := mem_ball_self (lt_min hr (dist_pos.mpr hne))
  have outU : y ∉ U := fun H => (mem_ball.mp H).not_ge (min_le_right _ _)
  have sub : K ∩ U ⊆ L := by
    rintro z ⟨hz,hu⟩
    have hlt := (lt_min_iff.mp (mem_ball.mp hu)).1
    have he := (Set.eq_of_subset_of_ncard_le (hr' hlt) (hmin _ (mem_image_of_mem _ hz))).symm
    exact ⟨mem_closedBall.mpr hlt.le, ⟨he.subset ha,he.subset hb⟩,he.subset hc⟩
  have hL : IsCompact L := (isCompact_closedBall x r).inter_right
    (((P.closed a).inter (P.closed b)).inter (P.closed c))
  obtain ⟨f,hf,h1,h0⟩ := Topo.cutoff hL (isClosed_singleton (x := x)) isOpen_ball
    (singleton_subset_iff.mpr inU) (by
      intro M hm hm' z hz hz' w hw
      have he := P.thin_three ab bc ac M (hm'.trans inter_subset_right) hm hz hw
      exact he ▸ (show z ∈ U from singleton_subset_iff.mpr inU hz'))
  have cont : ContinuousOn f K := by
    intro z hz
    by_cases hu : z ∈ U
    · exact (Filter.EventuallyEq.continuousAt (hf _ (sub ⟨hz,hu⟩))).continuousWithinAt
    · exact (Filter.EventuallyEq.continuousAt (h0 _ hu)).continuousWithinAt
  have he : f x = f y := (hk.image _ cont).subsingleton (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  exact one_ne_zero (((h1 _ (mem_singleton _)).symm.trans he).trans ((h0 _ outU).self_of_nhds))

lemma patchSize (x : ℂ) (t : ℝ) (h : Patch S x t) : (pal S (rim x t)).ncard ≤ 2 := by
  by_contra! hn
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := (two_lt_ncard_iff (toFinite _)).mp hn
  obtain ⟨l,r,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  have hs : rim x '' Ioo l r ⊆ triple S := by
    rintro _ ⟨s,hs,rfl⟩
    have he : pal S (rim x s) = pal S (rim x t) := hsub hs
    exact ⟨a,b,c,ab,bc,ac,(he.symm ▸ ha : a ∈ pal S (rim x s)),
      (he.symm ▸ hb : b ∈ pal S (rim x s)),(he.symm ▸ hc : c ∈ pal S (rim x s))⟩
  obtain ⟨s,hl,hg⟩ := exists_between (lt_min ht.2 (show t < t + 3 by linarith))
  have he := P.thin _ hs (isPreconnected_Ioo.image _ (continuous_rim x).continuousOn)
    (mem_image_of_mem _ ht) (mem_image_of_mem _ (show s ∈ Ioo l r from
      ⟨ht.1.trans hl, hg.trans_le (min_le_left _ _)⟩))
  exact (dist_pos.mp (rim_dist_pos (x:=x) hl (hg.trans_le (min_le_right _ _)))) he.symm

lemma rare : Set.Countable {x | ¬ Exact (germ S x)} :=
  ((binary_countable P).union (clash_countable P)).mono (fun x hx => dichotomy P P.patchSize x hx)

end Paint
end HN
