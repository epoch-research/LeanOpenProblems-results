import Submission.HeavyPatchFamily713
import Submission.HeavyBookSquare713
import Submission.HeavyDegreeTail713

/-! First half of the bounded-patch reduction. Except for a small set in
ordered codegree weight, the entire common neighborhood is an actual clique in
the auxiliary graph. We use only BookFree, even for bounded auxiliary degree.
All constants and thresholds below precede the order and the host. -/
namespace HeavyTag713
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

private theorem record_of_failed (G : SimpleGraph V) {t : ℝ} {x z : V}
    (hb : Failed G (gamma G t) x z) (hl : (cn G x z : ℝ) ≤ t) :
    ∃ r u, SmallPage G ⌊t⌋₊ x r u z := by
  obtain ⟨r,u,hn,hmiss⟩ := (not_isClique_iff _).mp hb.2
  have hru : r.val ≠ u.val := fun he => hn (Subtype.ext he)
  have ht : (cn G r.val u.val : ℝ) < t := lt_of_not_ge fun h => hmiss ⟨hru,h⟩
  obtain ⟨hxr,hzr⟩ := mem_joinSet.mp r.property
  obtain ⟨hxu,hzu⟩ := mem_joinSet.mp u.property
  exact ⟨r,u,⟨hxr,hxu,hzu.symm,hzr,hru.symm,hb.1.symm,Nat.le_floor hl,Nat.le_floor ht.le⟩⟩

private theorem one_le_mass_of (R : V → V → Prop) {r u : V} (h : R r u) : 1 ≤ mass R := calc
  1 = bit (R r u) := by simp [bit,h]
  _ ≤ ∑ v, bit (R r v) := single_le_sum (f := fun v => bit (R r v)) (fun _ _ => Nat.zero_le _) (mem_univ u)
  _ ≤ ∑ y, ∑ v, bit (R y v) := single_le_sum (f := fun y => ∑ v, bit (R y v)) (fun _ _ => Nat.zero_le _) (mem_univ r)

/-- Finite error estimate. High endpoint pairs pay their true codegree only
once. Each failed low pair has a witness among the bounded-diagonal square
records, with at most `2M+5` weight to charge to it. -/
theorem failedWeight_le_nat (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M)
    {t : ℝ} (ht : (bookCut M : ℝ) ≤ t) :
    failedWeight G (gamma G t) ≤ (M + bookCut M*(4*M*⌊t⌋₊))*(2*G.edgeFinset.card) := by
  classical
  let R (x z r u : V) := SmallPage G ⌊t⌋₊ x r u z
  calc
    _ ≤ ∑ x, ∑ z, ((if x ≠ z ∧ bookCut M ≤ cn G x z then cn G x z else 0) + bookCut M * mass (R x z)) := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro z _
      by_cases hb : Failed G (gamma G t) x z
      · rw [if_pos hb]
        by_cases hh : x ≠ z ∧ bookCut M ≤ cn G x z
        · simp [hh]
        · rw [if_neg hh,zero_add]
          have hl : cn G x z ≤ bookCut M := (lt_of_not_ge fun h => hh ⟨hb.1,h⟩).le
          have hl' : (cn G x z : ℝ) ≤ bookCut M := by exact_mod_cast hl
          obtain ⟨r,u,h⟩ := record_of_failed G hb (hl'.trans ht)
          have hm := Nat.mul_le_mul_left (bookCut M) (one_le_mass_of (R x z) h)
          exact hl.trans (by simpa only [Nat.mul_one] using hm)
      · simp [hb]
    _ = (∑ x, ∑ z, if x ≠ z ∧ bookCut M ≤ cn G x z then cn G x z else 0) +
          bookCut M * (∑ x, ∑ z, mass (R x z)) := by simp only [sum_add_distrib,← mul_sum]
    _ ≤ 2*M*G.edgeFinset.card + bookCut M * ((4*M*⌊t⌋₊)*(2*G.edgeFinset.card)) :=
      Nat.add_le_add (highWeight_le G M hf) (Nat.mul_le_mul_left _ (smallSquare_count G M ⌊t⌋₊ hf))
    _ = _ := by ring

/-- Convenient all-real version, linear in the *absolute* auxiliary threshold. -/
theorem failedWeight_le_budget (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M)
    {t : ℝ} (ht : (bookCut M : ℝ) ≤ t) :
    (failedWeight G (gamma G t) : ℝ) ≤ (M*(1+4*(bookCut M : ℝ))*t)*(2*G.edgeFinset.card) := by
  have hn : (failedWeight G (gamma G t) : ℝ) ≤
      ((M : ℝ) + (bookCut M : ℝ)*(4*M*(⌊t⌋₊ : ℝ)))*(2*G.edgeFinset.card) := by
    exact_mod_cast failedWeight_le_nat G M hf ht
  have h₁ : (1 : ℝ) ≤ (bookCut M : ℝ) := by exact_mod_cast (show 1 ≤ bookCut M by unfold bookCut; omega)
  have ht' := h₁.trans ht
  have hfl := Nat.floor_le (show 0 ≤ t by linarith)
  have hT : (M : ℝ) ≤ M*t := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg M)
  apply hn.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ M*t + (bookCut M : ℝ)*(4*M*t) := by gcongr
    _ = _ := by ring

/-- A real-valued degree-sum estimate convenient after trimming. -/
theorem edges_le_of_degree_bound (G : SimpleGraph V) (d : ℝ) (hΔ : ∀ x, (G.degree x : ℝ) ≤ d) :
    (2 : ℝ)*G.edgeFinset.card ≤ (Fintype.card V : ℝ)*d := calc
  _ = ∑ x, (G.degree x : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm
  _ ≤ ∑ _x : V, d := sum_le_sum fun x _ => hΔ x
  _ = _ := by simp

/-- The cutoffs can be fixed without knowing the graph *or* its order. This
strong version has no `H_s`-free assumption. -/
theorem exists_bounded_patches_of_bookFree (M : ℕ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∃ C N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      BookFree G M → (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) →
      let Γ := gamma G (η*Real.sqrt n)
      (∀ x, Γ.degree x ≤ C) ∧ (failedWeight G Γ : ℝ) ≤ ε*(n : ℝ)^2 := by
  let A : ℝ := (M : ℝ)*(1+4*(bookCut M : ℝ))*K
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let η := min (1/4 : ℝ) (ε/(A+1))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hcoef : A*η ≤ ε := by
    have ha := (le_div_iff₀ (show 0 < A+1 by linarith)).mp (show η ≤ ε/(A+1) from min_le_right ..)
    nlinarith only [ha,hη.le]
  obtain ⟨N,hN⟩ := exists_nat_gt (((bookCut M : ℝ)/η)^2)
  refine ⟨η,hη,min_le_left ..,⌈(M : ℝ)*K/η⌉₊,N,fun n hn G hf hΔ => ?_⟩
  let q := Real.sqrt n
  have hN' : ((bookCut M : ℝ)/η)^2 < n := hN.trans_le (by exact_mod_cast hn)
  have hq : 0 < q := Real.sqrt_pos.2 ((sq_nonneg _).trans_lt hN')
  have ht : (bookCut M : ℝ) ≤ η*q := by
    rw [mul_comm]; apply (div_le_iff₀ hη).mp
    exact Real.le_sqrt_of_sq_le hN'.le
  refine ⟨gamma_degree_le_ceil G M hf hη hq ht hΔ,?_⟩
  have he : (2 : ℝ)*G.edgeFinset.card ≤ (n : ℝ)*(K*q) := by
    simpa only [Fintype.card_fin] using edges_le_of_degree_bound G (K*q) hΔ
  calc
    _ ≤ _ := failedWeight_le_budget G M hf ht
    _ ≤ (M*(1+4*(bookCut M : ℝ))*(η*q))*((n : ℝ)*(K*q)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = A*η*(n : ℝ)*q^2 := by dsimp only [A]; ring
    _ = A*η*(n : ℝ)^2 := by dsimp only [q]; rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- The requested `H_s`-free patch existential. -/
theorem exists_bounded_patches (s M : ℕ) (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∃ C N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      (H s).Free G → BookFree G M → (∀ x, (G.degree x : ℝ) ≤ K*Real.sqrt n) →
      let Γ := gamma G (η*Real.sqrt n)
      (∀ x, Γ.degree x ≤ C) ∧ (failedWeight G Γ : ℝ) ≤ ε*(n : ℝ)^2 := by
  obtain ⟨η,hη,hquarter,C,N,h⟩ := exists_bounded_patches_of_bookFree M K ε hK hε
  exact ⟨η,hη,hquarter,C,N,fun n hn G _ => h n hn G⟩

/-- Literal max-degree variant, for an arbitrary real `K`. -/
theorem exists_bounded_patches_maxDegree (s M : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∃ C N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
      (H s).Free G → BookFree G M → (G.maxDegree : ℝ) ≤ K*Real.sqrt n →
      let Γ := gamma G (η*Real.sqrt n)
      Γ.maxDegree ≤ C ∧ (failedWeight G Γ : ℝ) ≤ ε*(n : ℝ)^2 := by
  obtain ⟨η,hη,hquarter,C,N,h⟩ := exists_bounded_patches s M (max K 0) ε (le_max_right _ _) hε
  refine ⟨η,hη,hquarter,C,N,fun n hn G hH hf hD => ?_⟩
  have hΔ := hD.trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.sqrt_nonneg _))
  obtain ⟨hΓ,hW⟩ := h n hn G hH hf (fun x => (Nat.cast_le.mpr (G.degree_le_maxDegree x)).trans hΔ)
  exact ⟨maxDegree_le_of_forall_degree_le _ _ hΓ,hW⟩

/-- Composable trim-and-patch form. The deleted edges are paid for in the
original graph, codegrees for constructing Γ are evaluated in the trimmed
one, and the exception guarantee holds in *every* further subgraph for that
same Γ. -/
theorem exists_trim_and_patches (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let K := 3*(M : ℝ)+6
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∃ C N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n), BookFree G M →
      let I := trimAt G (K*Real.sqrt n)
      let Γ := gamma I (η*Real.sqrt n)
      I ≤ G ∧ BookFree I M ∧ (∀ x, (I.degree x : ℝ) ≤ K*Real.sqrt n) ∧
        (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + (n : ℝ)*Real.sqrt n ∧
        Γ.maxDegree ≤ C ∧ ∀ J ≤ I, (failedWeight J Γ : ℝ) ≤ ε*(n : ℝ)^2 := by
  dsimp only
  let K := 3*(M : ℝ)+6
  obtain ⟨η,hη,hquarter,C,N,h⟩ := exists_bounded_patches_of_bookFree M K ε (by dsimp [K]; positivity) hε
  refine ⟨η,hη,hquarter,C,N,fun n hn G hf => ?_⟩
  let I := trimAt G (K*Real.sqrt n)
  let Γ := gamma I (η*Real.sqrt n)
  have ht := bookFree_trim G M hf
  rw [Fintype.card_fin] at ht
  obtain ⟨hi,hf',hΔ,hloss⟩ := ht
  obtain ⟨hΓ,hW⟩ := h n hn I hf' hΔ
  exact ⟨hi,hf',hΔ,hloss,maxDegree_le_of_forall_degree_le Γ C hΓ,fun _ hj =>
    (Nat.cast_le.mpr (failedWeight_mono hj Γ)).trans hW⟩

end HeavyTag713
