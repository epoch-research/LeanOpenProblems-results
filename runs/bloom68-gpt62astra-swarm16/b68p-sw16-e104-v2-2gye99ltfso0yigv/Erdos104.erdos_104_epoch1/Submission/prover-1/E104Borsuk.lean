import Submission.E104Parity
import Submission.E104Subdivision
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! E104Borsuk. -/
noncomputable section
open E104Chain E104Subdivision
open scoped BigOperators
attribute [local instance low] Classical.propDecidable

namespace E104Borsuk

private abbrev Space (m : ℕ) := Fin (m+1) → ℝ

private def basis (m i : ℕ) (b : Bool) : Space m :=
  fun j ↦ if (j : ℕ) = i then (if b then 1 else -1) else 0

private lemma neg_basis (m i : ℕ) (b : Bool) : -basis m i b = basis m i (!b) := by
  funext j
  by_cases h : (j : ℕ) = i <;> cases b <;> simp [basis, h]

private def ant {E : Type*} [AddGroup E] (c : Ch E) := push (fun x : E ↦ -x) c

private lemma ant_ant {E : Type*} [AddGroup E] (c : Ch E) : ant (ant c) = c := by
  simp only [ant, push_comp, Function.comp_def, neg_neg]
  exact push_id c

private def hem (m : ℕ) : ℕ → Ch (Space m)
  | 0 => gen {basis m 0 true}
  | n+1 => cone (basis m (n+1) true) (hem m n + ant (hem m n))

private lemma hem_base (m : ℕ) : d (hem m 0) = gen ∅ := d_gen_singleton _

private lemma hem_step (m i : ℕ) : d (hem m (i+1)) = hem m i + ant (hem m i) := by
  suffices h : d (hem m i + ant (hem m i)) = 0 by rw [hem, d_cone_eq, h, map_zero, add_zero]
  induction i with
  | zero => simp [ant, hem_base, ← push_d]
  | succ i ih =>
    have h : d (hem m (i+1)) = hem m i + ant (hem m i) := by
      rw [hem, d_cone_eq, ih, map_zero, add_zero]
    rw [map_add, show d (ant (hem m (i+1))) = ant (d (hem m (i+1))) from (push_d _ _).symm, h]
    have hg : ∀ v w : Ch (Space m), ant (v+w) = ant v + ant w := fun _ _ ↦ map_add _ _ _
    rw [hg, ant_ant, add_assoc, ← add_assoc (ant (hem m i)), add_self, zero_add, add_self]

private def InFacet (m i : ℕ) (s : Finset (Space m)) :=
  ∃ b : ℕ → Bool, ∀ v ∈ s, ∃ j ≤ i, v = basis m j (b j)

private lemma hem_support (m i : ℕ) (s : Finset (Space m)) (hs : s ∈ (hem m i).support) :
    s.card = i+1 ∧ InFacet m i s := by
  induction i generalizing s with
  | zero =>
    have : s = {basis m 0 true} := by simpa [hem] using hs
    subst s
    refine ⟨Finset.card_singleton _, fun j ↦ true, ?_⟩
    intro v hv
    exact ⟨0, le_rfl, Finset.mem_singleton.mp hv⟩
  | succ i ih =>
    rw [hem] at hs
    obtain ⟨t, ht, hnt, rfl⟩ := mem_support_cone hs
    have htc : t.card = i+1 ∧ InFacet m i t := by
      rcases Finset.mem_union.mp (Finsupp.support_add ht) with ht | ht
      · exact ih t ht
      · obtain ⟨u, hu, hinj, rfl⟩ := mem_support_push ht
        obtain ⟨hcard, b, hb⟩ := ih u hu
        refine ⟨(Finset.card_image_of_injOn hinj).trans hcard, fun k ↦ !(b k), ?_⟩
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j, hj, rfl⟩ := hb _ hv
        exact ⟨j, hj, neg_basis _ _ _⟩
    obtain ⟨hc, b, hb⟩ := htc
    refine ⟨by rw [Finset.card_insert_of_notMem hnt, hc], fun j ↦ if j = i+1 then true else b j, ?_⟩
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact ⟨i+1, le_rfl, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := hb v h
      exact ⟨j, hj.trans (Nat.le_succ _), by simp [show j ≠ i+1 by omega]⟩

private def lin {m : ℕ} (b : ℕ → Bool) : Space m →ₗ[ℝ] ℝ :=
  ∑ j : Fin (m+1), (if b j then (1:ℝ) else -1) • LinearMap.proj j

private lemma lin_basis {m j : ℕ} (b : ℕ → Bool) (hj : j ≤ m) :
    lin (m := m) b (basis m j (b j)) = 1 := by
  classical
  simp only [lin, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  let k : Fin (m+1) := ⟨j, by omega⟩
  rw [Finset.sum_eq_single k]
  · change (if b j then (1:ℝ) else -1) * (if j=j then (if b j then 1 else -1) else 0) = 1
    cases b j <;> simp
  · intro i _ h
    have hne : (i : ℕ) ≠ j := fun h' ↦ h (Fin.ext h')
    simp [basis, hne]
  · simp

private lemma zero_notMem_hull {m i : ℕ} (hi : i ≤ m) (s : Finset (Space m))
    (hs : InFacet m i s) : 0 ∉ convexHull ℝ (s : Set (Space m)) := by
  obtain ⟨b, hb⟩ := hs
  have h : (s : Set (Space m)) ⊆ {z | lin b z = 1} := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hb v hv
    exact lin_basis b (hj.trans hi)
  intro h0
  have hz : lin (m := m) b 0 = 1 := convexHull_min h (convex_hyperplane (lin b).isLinear 1) h0
  simp at hz

private def carrier (m : ℕ) : Set (Space m) :=
  ⋃ i : Fin (m+1), ⋃ s ∈ (hem m i).support, convexHull ℝ (s : Set _)

private lemma carrier_compact (m : ℕ) : IsCompact (carrier m) :=
  isCompact_iUnion fun i : Fin (m+1) ↦ ((hem m i).support.finite_toSet).isCompact_biUnion
    fun s _ ↦ s.finite_toSet.isCompact_convexHull ℝ

private lemma carrier_hull {m i : ℕ} (hi : i ≤ m) {s : Finset (Space m)}
    (hs : s ∈ (hem m i).support) : convexHull ℝ (s : Set _) ⊆ carrier m := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨⟨i, by omega⟩, Set.mem_iUnion₂.mpr ⟨s, hs, hx⟩⟩

private lemma carrier_ne_zero (m : ℕ) : 0 ∉ carrier m := by
  intro h0
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h0
  obtain ⟨s, hs, h⟩ := Set.mem_iUnion₂.mp hi
  exact zero_notMem_hull (Nat.le_of_lt_succ i.isLt) s (hem_support _ _ _ hs).2 h

private lemma carrier_nonempty (m : ℕ) : (carrier m).Nonempty := by
  refine ⟨basis m 0 true, carrier_hull (i := 0) (s := {basis m 0 true}) (by omega) ?_ ?_⟩
  · simp [hem]
  · exact subset_convexHull ℝ _ (Finset.mem_singleton_self _)

section Label
variable {m : ℕ} [Nonempty (Fin m)]

private def maxIndex (v : Fin m → ℝ) : Fin m :=
  (Finset.exists_max_image Finset.univ v Finset.univ_nonempty).choose

private def index (v : Fin m → ℝ) := maxIndex fun j ↦ |v j|

private lemma index_neg (v : Fin m → ℝ) : index (-v) = index v := by simp [index]

private lemma abs_index (v : Fin m → ℝ) : |v (index v)| = ‖v‖ := by
  apply le_antisymm
  · exact norm_le_pi_norm v (index v)
  · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    exact fun j ↦ (Finset.exists_max_image _ (fun j ↦ |v j|) Finset.univ_nonempty).choose_spec.2 j
      (Finset.mem_univ _)

private def label (v : Fin m → ℝ) : Fin m × Bool := (index v, decide (0 < v (index v)))

private lemma label_neg {v : Fin m → ℝ} (hv : v ≠ 0) : label (-v) = signFlip (label v) := by
  have hp : 0 < |v (index v)| := (abs_index v).symm ▸ norm_pos_iff.mpr hv
  by_cases h : 0 < v (index v)
  · simp [label, index_neg, signFlip, h, not_lt_of_ge h.le]
  · have h' : v (index v) < 0 := lt_of_le_of_ne (le_of_not_gt h) (abs_pos.mp hp)
    simp [label, index_neg, signFlip, h, h']

private lemma conflict_dist {v w : Fin m → ℝ} (h : label w = signFlip (label v)) : ‖v‖ ≤ dist v w := by
  have hi : index w = index v := congrArg Prod.fst h
  have hs : decide (0 < w (index w)) = !decide (0 < v (index v)) := congrArg Prod.snd h
  rw [hi] at hs
  refine le_trans ?_ (dist_le_pi_dist v w (index v))
  rw [← abs_index, Real.dist_eq]
  by_cases hp : 0 < v (index v)
  · have hw : w (index v) ≤ 0 := by simpa [hp] using hs
    rw [abs_of_pos hp, abs_of_nonneg (by linarith)]
    linarith
  · have hw : 0 < w (index v) := by simpa [hp] using hs
    rw [abs_of_nonpos (not_lt.mp hp), abs_of_nonpos (by linarith)]
    linarith

end Label

theorem exists_ne_zero_of_continuous_odd (m : ℕ) (f : (Fin (m+1) → ℝ) → (Fin m → ℝ))
    (hf : Continuous f) (hodd : ∀ x, f (-x) = - f x) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  classical
  by_cases hm : m = 0
  · subst m
    exact ⟨1, one_ne_zero, Subsingleton.elim _ _⟩
  have : NeZero m := ⟨hm⟩
  by_contra! hno
  have hk := carrier_compact m
  obtain ⟨x₀, hx₀, hmin⟩ := hk.exists_isMinOn (carrier_nonempty m) hf.norm.continuousOn
  have he : 0 < ‖f x₀‖ := norm_pos_iff.mpr (hno x₀ (fun h ↦ carrier_ne_zero m (h ▸ hx₀)))
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hf.continuousOn) ‖f x₀‖ he
  obtain ⟨k, hmesh⟩ := exists_fine_sdIter (E := Space m) m (Metric.diam (carrier m)) hδ
  have hmem (i : ℕ) (hi : i ≤ m) (t : Finset (Space m)) (ht : t ∈ (sdIter k (hem m i)).support) :
      (t : Set _) ⊆ carrier m := by
    obtain ⟨s, hs, _, hsub, _⟩ := sdIter_support ht
    exact (subset_convexHull ℝ _).trans (hsub.trans (carrier_hull hi hs))
  obtain ⟨i, hi, t, ht, x, hx, y, hy, hconf⟩ := signed_tucker (fun x : Space m ↦ -x)
    (fun i ↦ sdIter k (hem m i)) (by rw [d_sdIter, hem_base, sdIter_gen_empty]; simp [gen])
    (fun i _ ↦ by rw [d_sdIter, hem_step, map_add, push_neg_sdIter]; rfl)
    (fun s hs ↦ by
      obtain ⟨u, hu, hcard, _⟩ := sdIter_support hs
      rw [hcard, (hem_support m m u hu).1]; omega)
    (fun x ↦ label (f x)) (fun i hi t ht x hx ↦ by
      have hxK := hmem i hi.le t ht hx
      rw [hodd]; exact label_neg (hno x (fun h ↦ carrier_ne_zero m (h ▸ hxK))))
  have hxK := hmem i hi t ht hx
  have hyK := hmem i hi t ht hy
  have hdiam := hmesh (hem m i) (fun s hs ↦
    ⟨by rw [(hem_support _ _ _ hs).1]; omega,
     Metric.diam_mono ((subset_convexHull ℝ _).trans (carrier_hull hi hs)) hk.isBounded⟩) t ht
  have hdist := (Metric.dist_le_diam_of_mem t.finite_toSet.isBounded hx hy).trans_lt hdiam
  have hclose := hnear x hxK y hyK hdist
  exact (not_lt_of_ge (le_trans (hmin hxK) (conflict_dist hconf))) hclose

end E104Borsuk
