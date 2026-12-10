import FormalConjecturesUtil

/-! A binary test on projective rays distinguishing local lattice classes.
The unmarked local roster may have repeated rays, but its reduction must satisfy a
hyperplane occupancy bound. No hypothesis about the cardinality of the residue field.
-/

namespace E101ArithmeticCut

open Finset

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
  [Fintype ι] [Nonempty ι] (v : Valuation K Γ)

abbrev O := v.valuationSubring
abbrev k := IsLocalRing.ResidueField (O v)

noncomputable def red (x : O v) : k v := IsLocalRing.residue _ x

noncomputable def capacity (f : ι → K) : Γ :=
  univ.sup' univ_nonempty (fun i => v (f i))

noncomputable def evalVal (f : ι → K) (q : ι → O v) : Γ := v (∑ i, f i * (q i : K))

noncomputable def residueEval (r : ι → k v) (q : ι → O v) : k v :=
  ∑ i, r i * red v (q i)

private theorem exists_coord_max (f : ι → K) : ∃ j : ι,
    capacity v f = v (f j) ∧ ∀ i, v (f i) ≤ v (f j) := by
  obtain ⟨j, _, h⟩ := exists_mem_eq_sup' (s := (univ : Finset ι)) univ_nonempty (fun i => v (f i))
  refine ⟨j, h, fun i => ?_⟩
  rw [← h]
  exact le_sup' (fun i => v (f i)) (mem_univ i)

theorem saturates_off_hyperplane (f : ι → K) (hf : f ≠ 0) :
    ∃ r : ι → k v, r ≠ 0 ∧ ∀ q : ι → O v,
      residueEval v r q ≠ 0 → evalVal v f q = capacity v f := by
  obtain ⟨j, hj, hu⟩ := exists_coord_max v f
  have hn : f j ≠ 0 := by
    intro he
    apply hf
    ext i
    have h := hu i
    simpa [he] using h
  let g (i : ι) : O v := ⟨f i / f j, by
    rw [v.mem_valuationSubring_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (by simpa using hn))]
    exact hu i⟩
  refine ⟨fun i => red v (g i), ?_, ?_⟩
  · intro h
    have hgj : g j = 1 := Subtype.ext (by simp [g, hn])
    have h1 := congrFun h j
    change red v (g j) = 0 at h1
    simp [hgj, red] at h1
  · intro q hq
    let t : O v := ∑ i, g i * q i
    have ht : red v t ≠ 0 := by simpa [red, t, residueEval, map_sum, map_mul] using hq
    have hvt : v (t : K) = 1 := by
      refine le_antisymm ((v.mem_valuationSubring_iff t).mp t.property) (le_of_not_gt ?_)
      intro hz
      apply ht
      exact (IsLocalRing.residue_eq_zero_iff t).mpr ((v.mem_maximalIdeal_iff).mpr hz)
    have he : (∑ i, f i * (q i : K)) = f j * (t : K) := by
      change _ = f j * (((∑ i, g i * q i : O v) : O v) : K)
      push_cast
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      change f i * (q i : K) = f j * ((f i / f j) * (q i : K))
      field_simp
    rw [evalVal, he, map_mul, hvt, mul_one, hj]

theorem mismatch_card_le {α : Type*} (A : Finset α) (q : α → ι → O v)
    (b : ℕ) (f g : ι → K) (hf : f ≠ 0) (hg : g ≠ 0) (c : Γ)
    (hcap : ∀ r : ι → k v, r ≠ 0 →
      (by classical exact (A.filter fun a => residueEval v r (q a) = 0).card) ≤ b) :
    (by classical exact (A.filter fun a =>
        ¬ (evalVal v f (q a) ≤ c * evalVal v g (q a) ↔ capacity v f ≤ c * capacity v g)).card)
      ≤ 2 * b := by
  classical
  obtain ⟨rf, hrf, ef⟩ := saturates_off_hyperplane v f hf
  obtain ⟨rg, hrg, eg⟩ := saturates_off_hyperplane v g hg
  set Af := A.filter fun a => residueEval v rf (q a) = 0
  set Ag := A.filter fun a => residueEval v rg (q a) = 0
  have hsub : (A.filter fun a =>
      ¬ (evalVal v f (q a) ≤ c * evalVal v g (q a) ↔ capacity v f ≤ c * capacity v g)) ⊆ Af ∪ Ag := by
    intro a ha
    obtain ⟨ha, hbad⟩ := mem_filter.mp ha
    simp only [Af, Ag, mem_union, mem_filter, ha, true_and]
    by_contra! h
    apply hbad
    rw [ef _ h.1, eg _ h.2]
  have hfcard : Af.card ≤ b := hcap rf hrf
  have hgcard : Ag.card ≤ b := hcap rg hrg
  exact (card_le_card hsub).trans ((card_union_le Af Ag).trans (by omega))

section Basis
variable {V : Type*} [AddCommGroup V] [Module K V]

def InLattice (B : Module.Basis ι K V) (x : V) : Prop := ∀ i, v (B.repr x i) ≤ 1

noncomputable def dualCapacity (B : Module.Basis ι K V) (f : V →ₗ[K] K) : Γ :=
  capacity v (fun i => f (B i))

private theorem dualCapacity_coord (B : Module.Basis ι K V) (i : ι) :
    dualCapacity v B (B.coord i) = 1 := by
  classical
  refine le_antisymm (Finset.sup'_le univ_nonempty (fun j => v (B.coord i (B j))) ?_) ?_
  · intro j _
    rcases eq_or_ne j i with rfl | h
    · simp [Module.Basis.coord_apply]
    · simp [Module.Basis.coord_apply, Ne.symm h]
  · have h := Finset.le_sup' (s := (Finset.univ : Finset ι)) (fun j => v (B.coord i (B j))) (Finset.mem_univ i)
    simpa only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_one, dualCapacity, capacity] using h

theorem lattice_iff_dual (B : Module.Basis ι K V) (x : V) :
    InLattice v B x ↔ ∀ f : V →ₗ[K] K, v (f x) ≤ dualCapacity v B f := by
  constructor
  · intro hx f
    have hsum : f x = ∑ i, B.repr x i * f (B i) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using (congrArg (fun z => f z) (B.sum_repr x)).symm
    rw [hsum]
    apply v.map_sum_le
    intro i _
    rw [map_mul]
    calc
      _ ≤ 1 * v (f (B i)) := mul_le_mul_of_nonneg_right (hx i) zero_le
      _ ≤ dualCapacity v B f := by
        rw [one_mul]
        exact le_sup' (fun j => v (f (B j))) (mem_univ i)
  · intro h i
    simpa only [Module.Basis.coord_apply, dualCapacity_coord] using h (B.coord i)

theorem dualCapacity_ne_zero (B : Module.Basis ι K V) (f : V →ₗ[K] K) (hf : f ≠ 0) :
    dualCapacity v B f ≠ 0 := by
  intro h
  apply hf
  apply B.ext
  intro i
  have hi : v (f (B i)) ≤ dualCapacity v B f := le_sup' (fun j => v (f (B j))) (mem_univ i)
  simpa [h] using hi

theorem separating_dual_cut (B C : Module.Basis ι K V)
    (hne : ¬ ∃ u : Kˣ, ∀ x, InLattice v B x ↔ InLattice v C ((u : K) • x)) :
    ∃ f g : V →ₗ[K] K, f ≠ 0 ∧ g ≠ 0 ∧ ∃ c : Γ,
      ¬ (dualCapacity v B f ≤ c * dualCapacity v B g ↔
          dualCapacity v C f ≤ c * dualCapacity v C g) := by
  classical
  by_contra! h
  let i₀ : ι := Classical.arbitrary ι
  let g : V →ₗ[K] K := B.coord i₀
  have hg : g ≠ 0 := by
    intro e
    have ee := DFunLike.congr_fun e (B i₀)
    simp [g, Module.Basis.coord_apply] at ee
  have h1 : dualCapacity v B g = 1 := dualCapacity_coord _ _ _
  obtain ⟨j, hj, _⟩ := exists_coord_max v (fun i => g (C i))
  change dualCapacity v C g = v (g (C j)) at hj
  have hz : g (C j) ≠ 0 := by
    intro e
    exact dualCapacity_ne_zero v C g hg (hj.trans (by simp [e]))
  let u : Kˣ := Units.mk0 _ hz
  have hu : dualCapacity v C g = v (u : K) := hj
  have hpos : 0 < v (u : K) := pos_iff_ne_zero.mpr (by simp)
  have hscale (f : V →ₗ[K] K) : dualCapacity v C f = dualCapacity v B f * v (u : K) := by
    by_cases hf : f = 0
    · subst f
      simp only [dualCapacity, capacity, LinearMap.zero_apply, map_zero, sup'_const, zero_mul]
    · have hBC := h f g hf hg
      rw [h1, hu] at hBC
      apply le_antisymm
      · apply (hBC (dualCapacity v B f)).mp
        simp
      · have hh := (hBC (dualCapacity v C f / v (u : K))).mpr (by simp [hpos.ne'])
        exact (le_div_iff₀ hpos).mp (by simpa using hh)
  apply hne
  refine ⟨u, fun x => ?_⟩
  simp only [lattice_iff_dual, map_smul, smul_eq_mul, map_mul, hscale]
  constructor
  · intro hx f
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hx f) zero_le
  · intro hx f
    exact le_of_mul_le_mul_right (by simpa [mul_comm] using hx f) hpos

theorem cut_smul (f g : V →ₗ[K] K) (c : Γ) (s : Kˣ) (x : V) :
    v (f ((s : K) • x)) ≤ c * v (g ((s : K) • x)) ↔ v (f x) ≤ c * v (g x) := by
  simp only [map_smul, smul_eq_mul, map_mul, mul_left_comm c]
  exact mul_le_mul_iff_right₀ (pos_iff_ne_zero.mpr (by simp))

theorem label_mismatch_card_le {α : Type*} (A : Finset α) (P : α → V)
    (B : Module.Basis ι K V) (q : α → ι → O v)
    (hq : ∀ a ∈ A, ∃ u : Kˣ, (u : K) • P a = ∑ j, (q a j : K) • B j)
    (b : ℕ) (f g : V →ₗ[K] K) (hf : f ≠ 0) (hg : g ≠ 0) (c : Γ)
    (hcap : ∀ r : ι → k v, r ≠ 0 →
      (by classical exact (A.filter fun a => residueEval v r (q a) = 0).card) ≤ b) :
    (by classical exact (A.filter fun a =>
      ¬ (v (f (P a)) ≤ c * v (g (P a)) ↔ dualCapacity v B f ≤ c * dualCapacity v B g)).card)
        ≤ 2 * b := by
  classical
  have hform {F : V →ₗ[K] K} (hF : F ≠ 0) : (fun i => F (B i)) ≠ 0 := by
    intro he
    apply hF
    apply B.ext
    exact fun i => congrFun he i
  apply le_trans _ (mismatch_card_le v A q b _ _ (hform hf) (hform hg) c hcap)
  apply card_le_card
  intro a ha
  obtain ⟨ha, hm⟩ := mem_filter.mp ha
  obtain ⟨u, hu⟩ := hq a ha
  refine mem_filter.mpr ⟨ha, ?_⟩
  intro he
  apply hm
  rw [← cut_smul v f g c u, hu]
  simpa only [map_sum, map_smul, smul_eq_mul, evalVal, dualCapacity, mul_comm (f _) _, mul_comm (g _) _]
    using he

end Basis

end E101ArithmeticCut
