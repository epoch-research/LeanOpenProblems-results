import Submission.I.Base

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical

private lemma near_limit {X : Type} [MetricSpace X] {K : Set X} (hc : IsCompact K)
    (q : ℕ → X) (hq : ∀ n, ∃ x ∈ K, dist (q n) x ≤ N.small n) :
    ∃ x ∈ K, Tendsto q time0.U (𝓝 x) := by
  choose y hy hd using hq
  obtain ⟨x,hx,ht⟩ := hc.ultrafilter_le_nhds' (time0.F.map y)
    (show ∀ᶠ n in time0.U, y n ∈ K from Eventually.of_forall hy)
  refine ⟨x,hx,(show Tendsto y time0.U (𝓝 x) from ht).congr_dist ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).le.trans (hd n)) N.shrink

private lemma glue {X : Type} [Nonempty X] {M : ℕ} (e : Fin M → Edge) (x : Fin M → R → X)
    (h : ∀ a b j, v (e a) j = v (e b) j → x a j = x b j) :
    ∃ g : V → X, ∀ a, tuple g (e a) = x a := by
  let f : Fin M × R → V := fun p => v (e p.1) p.2
  let y : Fin M × R → X := fun p => x p.1 p.2
  have hf : Function.FactorsThrough y f := by
    rintro ⟨a,j⟩ ⟨b,k⟩ he
    have hj : j = k := congrArg Prod.fst he
    subst k
    exact h a b j he
  let d : V → X := fun _ => Classical.arbitrary X
  exact ⟨Function.extend f y d,fun a => funext fun j => hf.extend_apply d (a,j)⟩

private lemma repair_labels {X : Type} [MetricSpace X] [Nonempty X] {K : Set (R → X)}
    (hc : IsCompact K) (M : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (e : Fin M → Edge) (q : Fin M → R → X),
      (∀ a, ∃ x ∈ K, dist (q a) x ≤ δ) →
      (∀ a b j, v (e a) j = v (e b) j → dist (q a j) (q b j) ≤ δ) →
      ∃ g : V → X, ∀ a, tuple g (e a) ∈ K ∧ dist (q a) (tuple g (e a)) ≤ ε := by
  by_contra h
  simp only [not_exists, not_and, not_forall] at h
  choose e q hq hv hn using fun n => h _ (N.small_pos n)
  choose x hx ht using fun a => near_limit hc (fun n => q n a) (fun n => hq n a)
  -- Freeze the incidence pattern, not the vertex names.
  let pat (n : ℕ) (a b : Fin M) (j : R) := v (e n a) j = v (e n b) j
  obtain ⟨P,hP⟩ := time0.fixed pat
  have same : ∀ a b j, P a b j → x a j = x b j := by
    intro a b j hab
    apply dist_le_zero.mp
    refine le_of_tendsto_of_tendsto ((tendsto_pi_nhds.mp (ht a) j).dist
      (tendsto_pi_nhds.mp (ht b) j)) N.shrink ?_
    filter_upwards [hP] with n hp
    exact hv n a b j (show pat n a b j by rw [hp]; exact hab)
  have close : ∀ᶠ n in time0.U, ∀ a, dist (q n a) (x a) ≤ ε :=
    eventually_all.mpr fun a => (Metric.tendsto_nhds.mp (ht a) ε he).mono fun _ hi => hi.le
  obtain ⟨n,hp,hd⟩ := (hP.and close).exists
  obtain ⟨g,hg⟩ := glue (e n) x (by rw [← hp] at same; exact same)
  obtain ⟨a,ha⟩ := hn n g
  rw [hg a] at ha
  exact ha (hx a) (hd a)

theorem repair {X : Type} [MetricSpace X] [Nonempty X] {K : Set (R → X)} (hc : IsCompact K)
    (M : ℕ) {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ (S : System), S.card ≤ M →
    ∀ (q : Edge → R → X), (∀ e ∈ S, ∃ x ∈ K, dist (q e) x ≤ δ) → agrees S q δ →
      ∃ g : V → X, ∀ e ∈ S, tuple g e ∈ K ∧ dist (q e) (tuple g e) ≤ ε := by
  obtain ⟨δ,hd,hr⟩ := repair_labels hc M he
  refine ⟨δ,hd,?_⟩
  intro S hS q hq hv
  by_cases hs : S.Nonempty
  · have : Nonempty ↥S := Finset.nonempty_coe_sort.mpr hs
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥S ≤ Fintype.card (Fin M) by simpa using hS)
    let e := Function.invFun f
    obtain ⟨g,hg⟩ := hr (fun a => e a) (fun a => q (e a))
      (fun a => hq _ (e a).property) (fun a b => hv _ (e a).property _ (e b).property)
    refine ⟨g,fun t ht => ?_⟩
    obtain ⟨a,ha⟩ := Function.invFun_surjective f.injective (⟨t,ht⟩ : ↥S)
    change e a = _ at ha
    simpa only [ha] using hg a
  · exact ⟨fun _ => Classical.arbitrary X, fun t ht => (hs ⟨t,ht⟩).elim⟩

end Erdos104.I
