import Submission.ScalarPresentation17
import Submission.BorelFiniteSolve17

/-! # A Borel basis for all solutions of countably many linear equations
-/

namespace Erdos101.BorelPresentation

open Set ScalarPresentation FiniteSolve Module
noncomputable section

variable {I E Ω V : Type*} [MeasurableSpace Ω] {d : ℕ}

private theorem msEx {A : Sort*} [Countable A] {p : A → Ω → Prop}
    (hp : ∀ a, MeasurableSet {ω | p a ω}) : MeasurableSet {ω | ∃ a, p a ω} := by
  rw [ofPred_exists]; exact .iUnion hp

private theorem msAll {A : Sort*} [Countable A] {p : A → Ω → Prop}
    (hp : ∀ a, MeasurableSet {ω | p a ω}) : MeasurableSet {ω | ∀ a, p a ω} := by
  rw [ofPred_forall]; exact .iInter hp

theorem exists_measurable_pick {A : Type*} [Countable A] [MeasurableSpace V] (v : V)
    {p : A → Ω → Prop} {f : A → Ω → V} (hp : ∀ a, MeasurableSet {ω | p a ω})
    (hf : ∀ a, Measurable (f a)) : ∃ F : Ω → V, Measurable F ∧
    (∀ x, (∃ a, p a x) → ∃ a, p a x ∧ F x = f a x) ∧
    ∀ x, (¬ ∃ a, p a x) → F x = v := by
  classical
  let g : Option A → Ω → V := fun o => Option.elim o (fun _ => v) f
  let P : Option A → Ω → Prop := fun o x => Option.elim o (¬∃ a, p a x) (p · x)
  obtain ⟨list, hlist⟩ := exists_surjective_nat (Option A)
  have ex (x : Ω) : ∃ k, P (list k) x := by
    by_cases h : ∃ a, p a x
    · obtain ⟨a, ha⟩ := h; obtain ⟨k, hk⟩ := hlist (some a); exact ⟨k, hk ▸ ha⟩
    · obtain ⟨k, hk⟩ := hlist none; exact ⟨k, hk ▸ h⟩
  refine ⟨fun x => g (list (Nat.find (ex x))) x,
    Measurable.find (p := fun k x => P (list k) x) (f := fun k => g (list k)) ?_ ?_ ex, ?_, ?_⟩
  · intro k; cases list k with
    | none => exact measurable_const
    | some a => exact hf a
  · intro k; cases list k with
    | none => exact (msEx hp).compl
    | some a => exact hp a
  · intro x hx
    have h := Nat.find_spec (ex x)
    cases ho : list (Nat.find (ex x)) with
    | none => exact False.elim (by rw [ho] at h; exact h hx)
    | some a => exact ⟨a, by rw [ho] at h; exact h, by change g _ x = f a x; rw [ho]; rfl⟩
  · intro x hx
    have h := Nat.find_spec (ex x)
    cases ho : list (Nat.find (ex x)) with
    | none => change g _ x = v; rw [ho]; rfl
    | some a => exact False.elim (hx ⟨a, by rw [ho] at h; exact h⟩)

abbrev Packet (E : Type*) := Σ n : ℕ, Fin n → E

def δ (i : I) : I → ℝ := Finsupp.single i 1

def block (R : E → I →₀ ℝ) (p : Fin d → I) (w : Packet E) : Fin (d + w.1) → I → ℝ :=
  Fin.append (fun j => δ (p j)) (fun k i => R (w.2 k) i)

abbrev Feas (R : E → I →₀ ℝ) (p : Fin d → I) (w : Packet E) (i : I) : Prop :=
  Feasible (block R p w) (δ i)

def pivotPart [Countable I] (R : E → I →₀ ℝ) (p : Fin d → I) (w : Packet E) (i : I) : Fin d → ℝ :=
  fun j => solve (block R p w) (δ i) (Fin.castAdd w.1 j)

variable {p : Fin d → I} {R₀ : E → I →₀ ℝ} {i : I} {w : Packet E}

theorem represents_pivotPart [Countable I] (hw : Feas R₀ p w i) :
    Represents R₀ p i (pivotPart R₀ p w i) := by
  refine represents_iff_exists_block.mpr ⟨w.1, w.2,
    fun j => solve (block R₀ p w) (δ i) (Fin.natAdd _ j), ?_⟩
  intro l
  have h := solve_spec hw l
  simpa only [Fin.sum_univ_add, block, Fin.append_left, Fin.append_right, pivotPart, δ] using h

theorem representable_iff_packet : (∃ c, Represents R₀ p i c) ↔ ∃ w, Feas R₀ p w i := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨n,t,a,ha⟩ := represents_iff_exists_block.mp h
    refine ⟨⟨n,t⟩, Fin.append c a, fun l => ?_⟩
    simpa only [Fin.sum_univ_add, block, Fin.append_left, Fin.append_right, δ] using ha l
  · rintro ⟨w,c,h⟩
    refine ⟨fun j => c (Fin.castAdd w.1 j), represents_iff_exists_block.mpr ?_⟩
    refine ⟨w.1, w.2, (fun j => c (Fin.natAdd _ j)), fun l => ?_⟩
    simpa only [Fin.sum_univ_add, block, Fin.append_left, Fin.append_right, δ] using h l

def Spans (R₀ : E → I →₀ ℝ) (p : Fin d → I) : Prop := ∀ i, ∃ c, Represents R₀ p i c

theorem Spans.finite_le (hs : Spans R₀ p) : FiniteDimensional ℝ (Y R₀) ∧
    finrank ℝ (Y R₀) ≤ d := by
  let F := Fintype.linearCombination ℝ (u R₀ ∘ p)
  have hF : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← span_u R₀, Submodule.span_le, Set.range_subset_iff]
    intro i
    obtain ⟨c,hc⟩ := hs i
    exact ⟨c, by simpa [F, Fintype.linearCombination_apply, Represents] using hc⟩
  have : FiniteDimensional ℝ (U R₀) := Module.Finite.of_surjective F hF
  refine ⟨(finiteDimensional_U_iff R₀).mp inferInstance, ?_⟩
  rw [← finrank_U]
  simpa [F] using LinearMap.finrank_le_finrank_of_surjective hF

variable [Countable E] [Countable I] {R : Ω → E → I →₀ ℝ}

def RowBorel (R : Ω → E → I →₀ ℝ) : Prop := ∀ e i, Measurable fun x => R x e i

variable (hR : RowBorel R)
include hR

omit [Countable I] [Countable E] in
private lemma measurable_block (p : Fin d → I) (w : Packet E) (j : Fin (d+w.1)) (l : I) :
    Measurable fun x => block (R x) p w j l := by
  induction j using Fin.addCases with
  | left j => simp [block]
  | right k => simpa [block] using hR (w.2 k) l

omit [Countable E] in
lemma measurableSet_feas (p : Fin d → I) (w : Packet E) (i : I) :
    MeasurableSet {x | Feas (R x) p w i} :=
  measurableSet_feasible (measurable_block hR p w) (fun _ => measurable_const)

omit [Countable E] in
lemma measurable_pivotPart (p : Fin d → I) (w : Packet E) (i : I) :
    Measurable fun x => pivotPart (R x) p w i :=
  measurable_pi_iff.mpr fun j => measurable_pi_iff.mp
    (measurable_solve (measurable_block hR p w) (fun l => (measurable_const :
      Measurable fun _ : Ω => δ i l))) (Fin.castAdd w.1 j)

lemma measurableSet_spans (p : Fin d → I) : MeasurableSet {x | Spans (R x) p} := by
  change MeasurableSet {x | ∀ i, ∃ c, Represents (R x) p i c}
  simp_rw [representable_iff_packet]
  exact msAll fun i => msEx fun w => measurableSet_feas hR p w i

def Locus (R : Ω → E → I →₀ ℝ) (d : ℕ) (x : Ω) : Prop :=
  FiniteDimensional ℝ (Y (R x)) ∧ finrank ℝ (Y (R x)) = d

omit hR [MeasurableSpace Ω] [Countable E] [Countable I] in
theorem locus_iff (x : Ω) : Locus R d x ↔ (∃ p : Fin d → I, Spans (R x) p) ∧
    ¬ ∃ (n : ℕ) (_ : n < d) (p : Fin n → I), Spans (R x) p := by
  constructor
  · rintro ⟨hx,hd⟩
    obtain ⟨p,hp⟩ := exists_isPivot_of_finrank_eq (R x) hd
    exact ⟨⟨p, (isPivot_iff_forall_exists_represents hd).mp hp⟩,
      fun ⟨n,hn,p,hp⟩ => (not_le_of_gt hn) (hd ▸ hp.finite_le.2)⟩
  · rintro ⟨⟨p, hp⟩, hmin⟩
    have := hp.finite_le.1
    obtain ⟨q, hq⟩ := exists_isPivot (R x)
    exact ⟨inferInstance, le_antisymm hp.finite_le.2 (le_of_not_gt fun h =>
      hmin ⟨_, h, q, (isPivot_iff_forall_exists_represents rfl).mp hq⟩)⟩

theorem measurableSet_locus (d : ℕ) : MeasurableSet {x | Locus R d x} := by
  simp_rw [locus_iff]
  exact (msEx (measurableSet_spans hR)).inter ((msEx fun n => msEx fun _ =>
    msEx fun p : Fin n → I => measurableSet_spans hR p).compl)

private theorem pickColumn (p : Fin d → I) (i : I) :
    ∃ f : Ω → Fin d → ℝ, Measurable f ∧ ∀ x, (∃ c, Represents (R x) p i c) →
      Represents (R x) p i (f x) := by
  obtain ⟨f,hf,h,-⟩ := exists_measurable_pick (0 : Fin d → ℝ)
    (measurableSet_feas hR p · i) (measurable_pivotPart hR p · i)
  refine ⟨f, hf, fun x hx => ?_⟩
  obtain ⟨w,hw,hfx⟩ := h x (representable_iff_packet.mp hx)
  rw [hfx]; exact represents_pivotPart hw

theorem exists_measurable_basisRows (d : ℕ) : ∃ Q : Ω → Fin d → I → ℝ, Measurable Q ∧
    ∀ x, Locus R d x → ∃ p : Fin d → I, ∃ hp : IsPivot (R x) p,
      Matrix.of (fun j => (hp.rowBasis j : I → ℝ)) = Q x := by
  classical
  choose f hf h using (fun (p : Fin d → I) i => pickColumn hR p i)
  let F (p : Fin d → I) (x : Ω) : Fin d → I → ℝ := fun j i => f p i x j
  have hF (p : Fin d → I) : Measurable (F p) :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun i => measurable_pi_iff.mp (hf p i) j
  obtain ⟨Q,hQ,hpick,-⟩ := exists_measurable_pick 0 (measurableSet_spans hR) hF
  refine ⟨Q,hQ,fun x hx => ?_⟩
  obtain ⟨p,hp,hQx⟩ := hpick x ((locus_iff x).mp hx).1
  have hB := (isPivot_iff_forall_exists_represents hx.2).mpr hp
  refine ⟨p,hB,hQx ▸ hB.basisRows_eq (fun i => h p i x (hp i))⟩

end
end Erdos101.BorelPresentation
