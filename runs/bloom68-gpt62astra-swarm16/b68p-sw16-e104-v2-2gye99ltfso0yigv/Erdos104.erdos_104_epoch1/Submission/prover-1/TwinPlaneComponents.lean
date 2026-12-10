import Submission.TwinPlaneTubes
import Submission.TwinPlaneCritical

/-! # Plane partition: TwinPlaneComponents -/
noncomputable section
open Set MvPolynomial Filter
open scoped BigOperators Topology
namespace Erdos104.TwinPlane
variable {σ τ α : Type*} [Fintype σ] [Fintype τ]
abbrev obs (P : τ → MvPolynomial σ ℝ) (j : τ) (y : σ → ℝ) : ℝ := eval y (P j)
private def guard (p : MvPolynomial σ ℝ) (d : ℝ) : MvPolynomial σ ℝ := (p-C d)*(p+C d)
omit [Fintype σ] in
private theorem guard_ne_iff (p : MvPolynomial σ ℝ) (d : ℝ) (y : σ → ℝ) :
    eval y (guard p d) ≠ 0 ↔ eval y p ≠ -d ∧ eval y p ≠ d := by
  simp [guard, sub_eq_zero, add_eq_zero_iff_eq_neg, and_comm]
omit [Fintype σ] in
private theorem degree_guard (p : MvPolynomial σ ℝ) (d : ℝ) : (guard p d).totalDegree ≤
    2*p.totalDegree := by
  have hs := totalDegree_sub p (C d)
  have ha := totalDegree_add p (C d)
  have hm := totalDegree_mul (p - C d) (p + C d)
  simp only [totalDegree_C, Nat.max_zero] at hs ha
  unfold guard
  omega
private def barrier (P : τ → MvPolynomial σ ℝ) (R d e : ℝ) : MvPolynomial σ ℝ :=
  (∏ i : σ, guard (X i) R) * ∏ j : τ, (guard (P j) d * guard (P j) e)
private theorem barrier_ne_iff (P : τ → MvPolynomial σ ℝ) (R d e : ℝ) (y : σ → ℝ) :
    eval y (barrier P R d e) ≠ 0 ↔
    (∀ i, y i ≠ -R ∧ y i ≠ R) ∧
    (∀ j, (obs P j y ≠ -d ∧ obs P j y ≠ d) ∧ (obs P j y ≠ -e ∧ obs P j y ≠ e)) := by
  simp [barrier, Finset.prod_ne_zero_iff, guard_ne_iff]
private theorem degree_barrier (P : τ → MvPolynomial σ ℝ) (R d e : ℝ) :
    (barrier P R d e).totalDegree ≤ 4 * ∑ j, (P j).totalDegree + 2 * Fintype.card σ := by
  have hbox : (∏ i : σ, guard (X i) R).totalDegree ≤ 2 * Fintype.card σ := calc
    _ ≤ ∑ i : σ, (guard (X i : MvPolynomial σ ℝ) R).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _i : σ, 2 := Finset.sum_le_sum fun i _ => by simpa using degree_guard (X i) R
    _ = _ := by simp [mul_comm]
  have htests : (∏ j : τ, (guard (P j) d * guard (P j) e)).totalDegree ≤
      4 * ∑ j, (P j).totalDegree := calc
    _ ≤ ∑ j : τ, (guard (P j) d * guard (P j) e).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ j, 4 * (P j).totalDegree := Finset.sum_le_sum fun j _ => by
      have h₁ := degree_guard (P j) d
      have h₂ := degree_guard (P j) e
      have h₃ := totalDegree_mul (guard (P j) d) (guard (P j) e)
      omega
    _ = _ := (Finset.mul_sum ..).symm
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add hbox htests).trans_eq (Nat.add_comm ..))
private theorem sample_ne {r d e : ℝ} (he : 0 < e) (hed : e < d) (hgap : r ≠ 0 → d < |r|) :
    (r ≠ -d ∧ r ≠ d) ∧ (r ≠ -e ∧ r ≠ e) := by
  have hd := he.trans hed
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · specialize hgap hr.ne
    rw [abs_of_neg hr] at hgap
    grind
  · grind
  · specialize hgap hr.ne'
    rw [abs_of_pos hr] at hgap
    grind
private theorem nhds_tube_of_ne (P : τ → MvPolynomial σ ℝ) (w : τ → SignType) (R d e : ℝ)
    (y : σ → ℝ) (hy : y ∈ tube (obs P) w R d e) (hp : eval y (barrier P R d e) ≠ 0) :
    tube (obs P) w R d e ∈ 𝓝 y := by
  rcases mem_tube.mp hy with ⟨hy₁,hy₂⟩
  rcases (barrier_ne_iff P R d e y).mp hp with ⟨hn₁,hn₂⟩
  have hb : ∀ᶠ z in 𝓝 y, ∀ i, z i ∈ Icc (-R) R := by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuousAt_apply i y).tendsto (Icc_mem_nhds (lt_of_le_of_ne (hy₁ i).1 (hn₁ i).1.symm)
      (lt_of_le_of_ne (hy₁ i).2 (hn₁ i).2))
  have ht : ∀ᶠ z in 𝓝 y, ∀ j, obs P j z ∈ band d e (w j) := by
    apply Filter.eventually_all.mpr
    intro j
    exact (P j).continuous_eval.continuousAt.tendsto
      (band_mem_nhds (hy₂ j) (hn₂ j).1.1 (hn₂ j).1.2 (hn₂ j).2.1 (hn₂ j).2.2)
  exact (hb.and ht).mono fun _ h => mem_tube.mpr h
theorem card_reps [Fintype α] (P : τ → MvPolynomial σ ℝ) (x : α → σ → ℝ)
    (hs : ∀ a b, a ≠ b → x b ∉ cell (obs P) (x a)) :
    Fintype.card α ≤ (8*(∑ j, (P j).totalDegree) + 4*Fintype.card σ + 1)^Fintype.card σ := by
  classical
  obtain ⟨R, -, hR⟩ := pos_bound (fun q : α × σ => |x q.1 q.2|)
  obtain ⟨V, hV, hg⟩ := pos_bound (fun q : α × τ => |obs P q.2 (x q.1)|⁻¹)
  let d := V⁻¹
  have hd : 0 < d := inv_pos.mpr hV
  have hgap (a j) (hn : obs P j (x a) ≠ 0) : d < |obs P j (x a)| :=
    inv_lt_of_inv_lt₀ (abs_pos.mpr hn) (hg (a,j))
  have hR' (a i) : |x a i| < R := hR (a,i)
  obtain ⟨n,hsep⟩ := separate_finite (obs P) (fun j => (P j).continuous_eval) x hR' hd hgap hs
  let e := thin d n
  have he : 0 < e := thin_pos hd n
  have hed : e < d := thin_lt hd n
  let T a := tube (obs P) (word (obs P) (x a)) R d e
  let K a := connectedComponentIn (T a) (x a)
  have hx a : x a ∈ T a := self_tube (obs P) he.le (hR' a) (hgap a)
  have hn a : eval (x a) (barrier P R d e) ≠ 0 := by
    apply (barrier_ne_iff ..).mpr
    exact ⟨fun i => ⟨(abs_lt.mp (hR' a i)).1.ne', (abs_lt.mp (hR' a i)).2.ne⟩,
      fun j => sample_ne he hed (hgap a j)⟩
  have hh := card_le_barrier K x (barrier P R d e) (fun a => mem_connectedComponentIn (hx a))
    hn (fun a => comp_compact (compact_tube (fun j => (P j).continuous_eval) _ _ _ _) (hx a)) hsep
    (fun a y hy hp => by
      change connectedComponentIn (T a) (x a) ∈ 𝓝 y
      rw [connectedComponentIn_eq hy]
      exact connectedComponentIn_mem_nhds (nhds_tube_of_ne P _ R d e y
        (connectedComponentIn_subset _ _ hy) hp))
  refine hh.trans (Nat.pow_le_pow_left ?_ _)
  have h := degree_barrier P R d e
  omega
theorem card_subrange (P : τ → MvPolynomial σ ℝ) (S : Finset (Set (σ → ℝ)))
    (hS : (S : Set _) ⊆ Set.range (cell (obs P))) :
    S.card ≤ (8*(∑ j, (P j).totalDegree) + 4*Fintype.card σ + 1)^Fintype.card σ := by
  classical
  have h (U : S) : ∃ x, cell (obs P) x = U.val := hS U.prop
  choose x hx using h
  have hh := card_reps P x (fun a b hab hmem => hab (Subtype.ext (by
    simpa [hx] using cell_eq_of_mem hmem)))
  simpa using hh
theorem finite_components (P : τ → MvPolynomial σ ℝ) :
    (Set.range (cell (obs P))).Finite ∧ (Set.range (cell (obs P))).ncard ≤
      (8*(∑ j, (P j).totalDegree) + 4*Fintype.card σ + 1)^Fintype.card σ := by
  let B := (8*(∑ j, (P j).totalDegree) + 4*Fintype.card σ + 1)^Fintype.card σ
  have hf : (Set.range (cell (obs P))).Finite := by
    by_contra hn
    obtain ⟨S,hS,hh⟩ := Set.Infinite.exists_subset_card_eq hn (B+1)
    have hle : S.card ≤ B := card_subrange P S hS
    omega
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact card_subrange P _ (by simp)
theorem plane_components (P : τ → MvPolynomial (Fin 2) ℝ) :
    (Set.range (cell (obs P))).Finite ∧ (Set.range (cell (obs P))).ncard ≤
      (8*(∑ j, (P j).totalDegree) + 9)^2 := by
  simpa [Nat.add_assoc] using finite_components P
end Erdos104.TwinPlane
