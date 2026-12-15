import Submission.Arms
import Submission.Leaf

/-!
## Minimal subgraphs of non-negligible extremal growth

A vertex-minimal subgraph need only achieve a constant times the original
power along a subsequence. We do not assume it has an asymptotic equivalent.
-/

open SimpleGraph Finset Filter Asymptotics Topology

namespace Erdos713

variable {W U : Type*} {α c : ℝ} {H : SimpleGraph W}

def Thin (H : SimpleGraph W) (α : ℝ) :=
  Tendsto (fun n : ℕ => (extremalNumber n H : ℝ) / (n:ℝ)^α) atTop (𝓝 0)

lemma thin_of_bound {b : ℕ → ℕ}
    (ht : Tendsto (fun n : ℕ => (b n : ℝ)/(n:ℝ)^α) atTop (𝓝 0))
    (hle : ∀ᶠ n : ℕ in atTop, extremalNumber n H ≤ b n) : Thin H α := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [hle] with n hn
    exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)

lemma Thin.sub {K : SimpleGraph U} (h : Thin H α) (hk : K ⊑ H) : Thin K α :=
  thin_of_bound (b := fun n => extremalNumber n H) h
    (Eventually.of_forall fun _ => hk.extremalNumber_le)

lemma not_thin (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : ¬ Thin H α :=
  fun h => hc.ne (tendsto_nhds_unique h (tendsto_normalize hc hf))

private lemma sum_zero {f g : ℕ → ℕ}
    (hf : Tendsto (fun n : ℕ => (f n : ℝ)/(n:ℝ)^α) atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => (g n : ℝ)/(n:ℝ)^α) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((f n + g n : ℕ) : ℝ)/(n:ℝ)^α) atTop (𝓝 0) := by
  simpa only [Nat.cast_add, add_div,add_zero] using hf.add hg

private lemma lin_zero (ha : 1 < α) (b : ℕ) :
    Tendsto (fun n : ℕ => ((b*n : ℕ):ℝ)/(n:ℝ)^α) atTop (𝓝 0) := by
  apply tendsto_normalize_at_larger_power (c := (b:ℝ)) ha
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_one,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

variable [Fintype W]

/-- Minimality both with respect to vertex count and to deleting edges. -/
structure Critical (H : SimpleGraph W) (α : ℝ) : Prop where
  thick : ¬Thin H α
  minimal : ∀ k : ℕ, k < Fintype.card W →
    ∀ J : SimpleGraph (Fin k), J ⊑ H → Thin J α
  edgeMinimal : ∀ K : SimpleGraph W, K < H → Thin K α

lemma exists_critical {q : ℕ} {G : SimpleGraph (Fin q)} (ht : ¬Thin G α) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k), J ⊑ G ∧ Critical J α := by
  classical
  let D (k : ℕ) := ∃ J : SimpleGraph (Fin k), J ⊑ G ∧ ¬Thin J α
  have hex : ∃ k, D k := ⟨q,G,IsContained.refl _,ht⟩
  let k := Nat.find hex
  let T : Finset (SimpleGraph (Fin k)) := univ.filter fun J => J ⊑ G ∧ ¬Thin J α
  have hT : T.Nonempty := by
    obtain ⟨J,hJ⟩ := Nat.find_spec hex
    exact ⟨J,mem_filter.mpr ⟨mem_univ _,hJ⟩⟩
  obtain ⟨J,hJ,hmin⟩ := exists_minimalFor id T hT
  obtain ⟨hj,hj'⟩ := (mem_filter.mp hJ).2
  refine ⟨k,Nat.find_min' hex (m := q) ⟨G,IsContained.refl _,ht⟩,J,hj,hj',?_,?_⟩
  · intro l hl K hK
    rw [Fintype.card_fin] at hl
    by_contra h
    exact hl.not_ge (Nat.find_min' hex (m := l) ⟨K,hK.trans hj,h⟩)
  · intro K hK
    by_contra hk
    have hm : K ∈ T := mem_filter.mpr ⟨mem_univ _,(IsContained.of_le hK.le).trans hj,hk⟩
    exact hK.not_ge (hmin hm hK.le)

namespace Critical

lemma smaller (h : Critical H α) [Fintype U] {K : SimpleGraph U}
    (hl : Fintype.card U < Fintype.card W) (hk : K ⊑ H) : Thin K α := by
  let e := Fintype.equivFin U
  have hi : K ≃g K.map e := .map e K
  exact (h.minimal _ hl _ (hi.isContained'.trans hk)).sub hi.isContained

lemma nonempty (h : Critical H α) : Nonempty W := by
  by_contra! hw
  apply h.thick
  apply thin_of_bound (b := fun _ => 0) (by simp)
  filter_upwards with n
  rw [← Fintype.card_fin n,extremalNumber_le_iff]
  intro G _ hg
  exact (hg IsContained.of_isEmpty).elim

lemma smaller_delete (h : Critical H α) (x : W) : Thin (H.induce {x}ᶜ) α := by
  classical
  refine h.smaller ?_ (Copy.induce H _).isContained
  have := Fintype.card_pos_iff.mpr h.nonempty
  rw [Fintype.card_compl_set,@Fintype.card_unique ({x} : Set W)]
  omega

open scoped Classical in
lemma min_degree (h : Critical H α) (hα : 1 < α) (x : W) : 2 ≤ H.degree x := by
  by_contra! hd
  apply h.thick
  exact thin_of_bound ((sum_zero (f := fun n => extremalNumber n (H.induce {x}ᶜ))
      (g := fun n => Fintype.card W * n) (h.smaller_delete x) (lin_zero hα _)))
    (Eventually.of_forall (extremal_leaf x (by omega)))

lemma arm_limit (h : Critical H α) (hα : 1 < α) (x : W) :
    Tendsto (fun n : ℕ => (armCost H x n : ℝ)/(n:ℝ)^α) atTop (𝓝 0) := by
  classical
  have hdeg : 0 < H.degree x := lt_of_lt_of_le (by decide) (h.min_degree hα x)
  obtain ⟨y,hy⟩ := (H.degree_pos_iff_exists_adj _).mp hdeg
  have hd : H.deleteIncidenceSet x < H := lt_of_le_not_ge (H.deleteIncidenceSet_le x)
    fun hh => (deleteIncidenceSet_adj.mp (hh hy)).2.1 rfl
  have ht := h.edgeMinimal _ hd
  unfold Thin at ht
  have ht' := ht.const_mul (((2:ℕ)^(2*Fintype.card W + 2)):ℝ)
  have hlim := ht'.add (lin_zero hα (Fintype.card W))
  simpa only [armCost,Nat.cast_add,Nat.cast_mul,add_div,mul_div_assoc,Nat.cast_pow,
    mul_zero,add_zero,mul_comm (Fintype.card W)] using hlim

lemma connected (h : Critical H α) (hα : 1 < α) : H.Connected := by
  refine (H.connected_iff).mpr ⟨fun a b => ?_,h.nonempty⟩
  by_contra hab
  apply h.thick
  refine thin_of_bound (sum_zero (f := armCost H a) (g := armCost H b)
    (h.arm_limit hα a) (h.arm_limit hα b)) ?_
  filter_upwards [eventually_ge_atTop (2 * Fintype.card W)] with n hn
  exact disconnected_bound hab hn

/-- A minimal obstruction has no splitting into three arms at either a
single vertex or two adjacent vertices. -/
theorem no_three_arms (h : Critical H α) (hα : 1 < α)
    {x y : W} (hxy : H.Adj x y ∨ x = y) {A B C : Set W}
    (hA : Arm H x y A) (hB : Arm H x y B) (hC : Arm H x y C)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) : False := by
  classical
  obtain ⟨a,ha⟩ := hA.nonempty
  obtain ⟨b,hb⟩ := hB.nonempty
  obtain ⟨c,hc⟩ := hC.nonempty
  apply h.thick
  have hl := sum_zero (f := armCost H a) (g := armCost H b)
    (h.arm_limit hα a) (h.arm_limit hα b)
  refine thin_of_bound (sum_zero (f := fun n => armCost H a n + armCost H b n)
    (g := armCost H c) hl (h.arm_limit hα c)) ?_
  filter_upwards [eventually_ge_atTop (3 * Fintype.card W)] with n hn
  exact arms_bound hxy (h.min_degree hα x) hA hB hC hab hac hbc ha hb hc hn

end Critical

open scoped Classical in
/-- Structural reduction of the irrational-exponent case. `Critical` asserts
non-negligible growth at this power; no sharp asymptotic is assumed for `J`. -/
theorem critical_reduction {q : ℕ} {G : SimpleGraph (Fin q)}
    (hb : G.IsBipartite) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α))
    (hi : α ∉ Set.range ((↑) : ℚ → ℝ)) :
    ∃ k ≤ q, ∃ J : SimpleGraph (Fin k), J ⊑ G ∧ J.IsBipartite ∧ Critical J α ∧
      J.Connected ∧ (∀ x, 2 ≤ J.degree x) ∧
      ∀ x y, J.Adj x y ∨ x = y → ∀ A B C, Arm J x y A → Arm J x y B → Arm J x y C →
        Disjoint A B → Disjoint A C → Disjoint B C → False := by
  have ha : 1 < α := hα.1.lt_of_ne fun he => hi ⟨1, by push_cast; exact he⟩
  obtain ⟨k,hk,J,⟨f⟩,h⟩ := exists_critical (not_thin hc hf)
  exact ⟨k,hk,J,⟨f⟩,Colorable.of_hom f.toHom hb,h,h.connected ha,h.min_degree ha,
    fun _ _ hxy _ _ _ => h.no_three_arms ha hxy⟩

end Erdos713
