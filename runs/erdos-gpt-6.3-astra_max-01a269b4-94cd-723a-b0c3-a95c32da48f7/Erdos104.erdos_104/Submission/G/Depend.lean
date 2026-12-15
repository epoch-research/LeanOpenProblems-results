import Submission.G.Maps

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

lemma project {h' : Lab Y (Option ι)} (eq : EquippedLab h C) (eq' : EquippedLab h' C)
    (pr : ∀ j, h'.h (some j) = h.h j) {r : R} {x : Vec ι} (hx : h.Supp z r x) :
    ∃ u, h'.Supp z r u ∧ liftVec u = x := by
  have hc : Continuous (liftVec (ι := ι)) := continuous_pi fun j => continuous_apply (some j)
  have hv (l : Line z) : liftVec (h'.val l) = h.val l := by
    funext j
    simp only [liftVec, Lab.val, pr]
  apply ((L.compact eq' z r).image hc).isClosed.closure_subset
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  obtain ⟨u, hu, hs⟩ := Lab.locate eq' (L.cover eq hx 0 (half_pos he)) (r := r) (H := ε/2)
    (fun l hl => ⟨hl.1, hl.2.1, by simpa using hl.2.2.1.le⟩)
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := u)) _ (half_pos he)
  obtain ⟨l, hl, hdist⟩ := (hs δ hd).witness
  refine ⟨liftVec u, ⟨u, hu, rfl⟩, ?_⟩
  have ht := hδ hdist
  rw [hv] at ht
  exact (dist_triangle x (h.val l) (liftVec u)).trans_lt
    (by rw [dist_comm x, ← add_halves ε]; exact add_lt_add hl.2.2.2 ht)

theorem depend (hm : maximal a τ ι) {h' : Lab Y (Option ι)}
    (eq : EquippedLab h C) (eq' : EquippedLab h' C)
    (pr : ∀ j, h'.h (some j) = h.h j) (hf : Full h z) :
    ∃ t : Vec ι, ∀ j u, h'.Supp z j u → u none = t ⬝ᵥ liftVec u := by
  have hn : ¬ Full h' z := fun hf' =>
    hm ⟨Option ι, inferInstance, Y, h', C, F, z, Fintype.card_option, eq', hf'⟩
  unfold Full at hn
  push Not at hn
  obtain ⟨v, hv, hne⟩ := hn
  have rel (j) (u) (hu : h'.Supp z j u) : v none * u none + liftVec v ⬝ᵥ liftVec u = 0 := by
    simpa only [dotProduct, Fintype.sum_option, liftVec] using hv j u hu
  have hp : v none ≠ 0 := by
    intro hz
    have hzero : liftVec v = 0 := by
      apply hf
      intro j x hx
      obtain ⟨u, hu, rfl⟩ := project eq eq' pr hx
      simpa only [hz, zero_mul, zero_add] using rel j u hu
    apply hne
    funext i
    cases i with
    | none => exact hz
    | some j => exact congrFun hzero j
  refine ⟨(-(v none)⁻¹) • liftVec v, fun j u hu => ?_⟩
  rw [smul_dotProduct, smul_eq_mul, neg_mul, ← mul_neg,
    ← eq_neg_of_add_eq_zero_left (rel j u hu), inv_mul_cancel_left₀ hp]

end Erdos104.G
