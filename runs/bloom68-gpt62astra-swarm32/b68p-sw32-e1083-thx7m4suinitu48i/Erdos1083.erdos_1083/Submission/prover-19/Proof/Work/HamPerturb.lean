import FormalConjecturesUtil
import Submission.Proof.Work.HamBasic

/-!
# General-position and odd-fiber reduction for homogeneous ham sandwiches

The finite point labels may repeat, as may their positions.  General position is imposed
only on approximants to the padded configuration, including the fresh reference labels.
-/

namespace HamCut

open Set Metric Function Filter
open scoped Topology

variable {m : ℕ} {α : Type*} [Fintype α]

/-- In every ball we can make a specified collection of at most `m+1` vectors independent. -/
private theorem dense_indepOn (S : Finset α) (hS : S.card ≤ m + 1) :
    Dense {w : α → Coeff m | LinearIndepOn ℝ w (S : Set α)} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [linearIndepOn_empty]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hS
    have hlt : S.card < m + 1 := by omega
    apply Metric.dense_iff.mpr
    intro v ε hε
    obtain ⟨w, hwε, hw⟩ := Metric.dense_iff.mp (ih hlt.le) v ε hε
    let U := Submodule.span ℝ (w '' (S : Set α))
    have hU : U < ⊤ := by
      apply span_lt_top_of_card_lt_finrank
      simpa [Set.toFinset_image, Coeff, Module.finrank_pi] using
        (Finset.card_image_le (s := S) (f := w)).trans_lt hlt
    have hd : Dense (U : Set (Coeff m))ᶜ :=
      interior_eq_empty_iff_dense_compl.mp <| Set.not_nonempty_iff_eq_empty.mp
        fun h => hU.ne (U.eq_top_of_nonempty_interior' h)
    obtain ⟨x, hxε, hx⟩ := Metric.dense_iff.mp hd (v a) ε hε
    have he : EqOn w (Function.update w a x) (S : Set α) := by
      intro b hb
      have hba : b ≠ a := by rintro rfl; exact ha hb
      exact (Function.update_of_ne hba x w).symm
    refine ⟨Function.update w a x, ?_, ?_⟩
    · apply (dist_pi_lt_iff hε).2
      intro b
      by_cases hb : b = a
      · simpa [hb] using hxε
      · simpa [Function.update_of_ne hb] using (dist_pi_lt_iff hε).1 hwε b
    · rw [Set.mem_ofPred_eq, Finset.coe_insert]
      apply (hw.congr he).insert
      simpa [← he.image_eq] using hx

/-- Simultaneously generic configurations are dense, including for empty label types. -/
theorem dense_genPos : Dense {w : α → Coeff m | GenPos w} := by
  classical
  let I := {S : Finset α // S.card ≤ m + 1}
  let A := fun S : I => {w : α → Coeff m | LinearIndepOn ℝ w (S.val : Set α)}
  have he : {w : α → Coeff m | GenPos w} = ⋂ S : I, A S := by
    ext w
    rw [Set.mem_iInter]
    exact ⟨fun h S => h S.val S.property, fun h S hS => h ⟨S, hS⟩⟩
  rw [he]
  apply dense_iInter_of_isOpen
  · intro S
    exact isOpen_setOfPred_linearIndependent.preimage
      (show Continuous (fun (w : α → Coeff m) (a : S.val) => w a) by fun_prop)
  · exact fun S => dense_indepOn _ S.property

private theorem dotH_smul_right (x h : Coeff m) (r : ℝ) :
    dotH x (r • h) = r * dotH x h := by
  simp [dotH, Finset.mul_sum, mul_left_comm]

private theorem balanced_pos_smul {col : α → Fin m} {v : α → Coeff m} {h : Coeff m}
    (hb : Balanced col v h) {r : ℝ} (hr : 0 < r) : Balanced col v (r • h) := by
  classical
  have hn (t : ℝ) : r * t < 0 ↔ t < 0 := by
    simpa using (mul_lt_mul_iff_right₀ (b := t) (c := 0) hr)
  simpa only [Balanced, dotH_smul_right, hn, mul_pos_iff_of_pos_left hr] using hb

/-- An existing cut remains balanced if each strict side only loses points. -/
private theorem balanced_of_sign_imp {col : α → Fin m} {v w : α → Coeff m} {h k : Coeff m}
    (hb : Balanced col w k)
    (hs : ∀ a, (dotH (v a) h < 0 → dotH (w a) k < 0) ∧
               (0 < dotH (v a) h → 0 < dotH (w a) k)) : Balanced col v h := by
  classical
  intro i
  constructor
  · refine (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (Finset.monotone_filter_right _ ?_))).trans (hb i).1
    exact fun a _ ha => ⟨ha.1, (hs a).1 ha.2⟩
  · refine (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (Finset.monotone_filter_right _ ?_))).trans (hb i).2
    exact fun a _ ha => ⟨ha.1, (hs a).2 ha.2⟩

private theorem strict_signs_eventually {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {p : X} (hf : ContinuousAt f p) :
    ∀ᶠ q in 𝓝 p, (f p < 0 → f q < 0) ∧ (0 < f p → 0 < f q) := by
  apply Filter.Eventually.and
  · by_cases hn : f p < 0
    · exact (hf.eventually_lt continuousAt_const hn).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hn h).elim
  · by_cases hp : 0 < f p
    · exact (continuousAt_const.eventually_lt hf hp).mono fun _ h _ => h
    · exact .of_forall fun _ h => (hp h).elim

/-- Existence of a nonzero balanced normal is a closed condition on the configuration. -/
theorem isClosed_exists_balanced (col : α → Fin m) :
    IsClosed {w : α → Coeff m | ∃ h : Coeff m, h ≠ 0 ∧ Balanced col w h} := by
  classical
  let N := ↥(sphere (0 : Coeff m) 1)
  let P := {p : (α → Coeff m) × N | Balanced col p.1 p.2.val}
  have hP : IsClosed P := by
    apply isClosed_iff_frequently.mpr
    intro p hp
    let f := fun (a : α) (q : (α → Coeff m) × N) => dotH (q.1 a) q.2.val
    have hcont (a : α) : Continuous (f a) := by
      dsimp [f, dotH]
      apply continuous_finsetSum
      intro i _
      exact ((continuous_apply i).comp ((continuous_apply a).comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    have he : ∀ᶠ q in 𝓝 p, ∀ a, (f a p < 0 → f a q < 0) ∧ (0 < f a p → 0 < f a q) :=
      Filter.eventually_all.mpr fun a => strict_signs_eventually (hcont a).continuousAt
    obtain ⟨q, hq, hsign⟩ := (hp.and_eventually he).exists
    exact balanced_of_sign_imp hq hsign
  have heq : {w : α → Coeff m | ∃ h : Coeff m, h ≠ 0 ∧ Balanced col w h} = Prod.fst '' P := by
    ext w
    constructor
    · rintro ⟨h, hh, hb⟩
      have hn : ‖h‖⁻¹ • h ∈ sphere (0 : Coeff m) 1 :=
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hh)
      exact ⟨(w, ⟨_, hn⟩), balanced_pos_smul hb (inv_pos.mpr (norm_pos_iff.mpr hh)), rfl⟩
    · rintro ⟨⟨w, h⟩, hb, rfl⟩
      exact ⟨h.val, ne_of_mem_sphere h.property one_ne_zero, hb⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hP

/-- Forget general position even when the oracle also needs `m` unused reference vectors. -/
private theorem balanced_drop_gp (col : α → Fin m) (v : α → Coeff m)
    (oracle : ∀ w : (α ⊕ Fin m) → Coeff m, GenPos w →
      ∃ h : Coeff m, h ≠ 0 ∧ Balanced col (w ∘ Sum.inl) h) :
    ∃ h : Coeff m, h ≠ 0 ∧ Balanced col v h := by
  let restrict := fun (w : (α ⊕ Fin m) → Coeff m) => w ∘ Sum.inl
  have hcont : Continuous restrict := by dsimp [restrict, Function.comp_def]; fun_prop
  exact dense_genPos.induction (P := fun w => ∃ h : Coeff m, h ≠ 0 ∧ Balanced col (restrict w) h)
    oracle ((isClosed_exists_balanced col).preimage hcont) (Sum.elim v (fun _ => 0))

private theorem card_filter_sum {β γ : Type*} [Fintype β] [Fintype γ]
    (p : β ⊕ γ → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun b => p (Sum.inl b)).card +
      (Finset.univ.filter fun c => p (Sum.inr c)).card := by
  simp only [Finset.card_filter, Fintype.sum_sum_type]

universe u

/-- An odd-fiber, general-position ham-sandwich oracle suffices for arbitrary finite
configurations. The `Fin m` summand of the oracle's configuration consists of fresh
reference labels, disjoint from both the input labels and the parity dummies. -/
theorem exists_balanced_of_gp {m : ℕ} {α : Type u} [Fintype α] (col : α → Fin m)
    (v : α → Coeff m)
    (oracle : ∀ (β : Type u) [Fintype β] (cb : β → Fin m),
      (∀ i : Fin m, Odd (Finset.univ.filter fun b => cb b = i).card) →
      ∀ w : (β ⊕ Fin m) → Coeff m, GenPos w →
        ∃ h : Coeff m, h ≠ 0 ∧ Balanced cb (w ∘ Sum.inl) h) :
    ∃ h : Coeff m, h ≠ 0 ∧ Balanced col v h := by
  classical
  let n := fun i : Fin m => (Finset.univ.filter fun a => col a = i).card
  let D := {i : Fin m // Even (n i)}
  let cb : (α ⊕ D) → Fin m := Sum.elim col Subtype.val
  let w : (α ⊕ D) → Coeff m := Sum.elim v (fun _ => 0)
  have hd (i : Fin m) : (Finset.univ.filter fun d : D => d.val = i).card =
      if Even (n i) then 1 else 0 := by
    split_ifs with hi
    · have hsingle : (Finset.univ.filter fun d : D => d.val = i) = {⟨i, hi⟩} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (Subtype.ext_iff (a1 := (d : {i : Fin m // Even (n i)})) (a2 := ⟨i, hi⟩)).symm
      rw [hsingle, Finset.card_singleton]
    · have hempty : (Finset.univ.filter fun d : D => d.val = i) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro d _ he
        exact hi (he ▸ d.property)
      rw [hempty, Finset.card_empty]
  have hc (i : Fin m) : (Finset.univ.filter fun b => cb b = i).card =
      n i + if Even (n i) then 1 else 0 := by
    rw [card_filter_sum]
    exact congrArg (n i + ·) (hd i)
  have hodd (i : Fin m) : Odd (Finset.univ.filter fun b => cb b = i).card := by
    rw [hc]
    by_cases hi : Even (n i)
    · rw [if_pos hi]
      exact hi.add_one
    · rw [if_neg hi, Nat.add_zero]
      exact Nat.not_even_iff_odd.mp hi
  obtain ⟨h, hh, hb⟩ := balanced_drop_gp cb w (oracle _ cb hodd)
  refine ⟨h, hh, fun i => ?_⟩
  have hside (p : ℝ → Prop) [DecidablePred p] (hp : ¬ p 0) :
      (Finset.univ.filter fun b => cb b = i ∧ p (dotH (w b) h)).card =
      (Finset.univ.filter fun a => col a = i ∧ p (dotH (v a) h)).card := by
    rw [card_filter_sum]
    simp [cb, w, dotH, hp]
    congr 1
  have hround (k : ℕ) (hk : 2 * k ≤ n i + (if Even (n i) then 1 else 0)) :
      2 * k ≤ n i := by
    split_ifs at hk with he
    · obtain ⟨r, hr⟩ := he
      omega
    · simpa using hk
  have hbi := hb i
  rw [hside (· < 0) (lt_irrefl _), hside (0 < ·) (lt_irrefl _), hc] at hbi
  exact ⟨hround _ hbi.1, hround _ hbi.2⟩

end HamCut
