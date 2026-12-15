import Submission.LiftStep

/-!
# Tracking a finite block of predictions

On a compact set where the base determines the trajectory, finitely many
base tests control a whole block. A common subdivision lets us carry these
tests along the trajectory using `tight_step`.
-/

open Set
noncomputable section
namespace HN.Harm

/-- The bad pairs are compact, so finitely many open base tests detect them.
Use the product of the test denominators and the smallest test tolerance. -/
private lemma finite_prediction {K : Set X} (hK : IsCompact K) (hp : Predicts K) (L : ℕ) :
    ∃ D : Den, ∃ ε : ℝ, 0 < ε ∧ ∀ χ ∈ K, ∀ ψ ∈ K,
      (∀ d : Den, d.val ∣ D.val → dist (base χ d) (base ψ d) ≤ ε) →
      ∀ i : ℕ, i ≤ L → dist (traj χ i) (traj ψ i) < 1 / 100 := by
  let good := ⋂ i : Fin (L + 1),
    {p : X × X | dist (traj p.1 i.val) (traj p.2 i.val) < 1 / 100}
  have hgood : IsOpen good := isOpen_iInter_of_finite fun i =>
    isOpen_lt (by fun_prop) continuous_const
  let U (j : Den × ℕ) := {p : X × X |
    1 / (j.2 + 1 : ℝ) < dist (base p.1 j.1) (base p.2 j.1)}
  have hU : ∀ j, IsOpen (U j) := fun j => isOpen_lt continuous_const (by fun_prop)
  have hcover : (K ×ˢ K) \ good ⊆ ⋃ j, U j := by
    intro p h
    have hne : base p.1 ≠ base p.2 := by
      intro he
      apply h.2
      refine mem_iInter.mpr fun i => ?_
      change dist (traj p.1 i.val) (traj p.2 i.val) < 1 / 100
      rw [hp p.1 h.1.1 p.2 h.1.2 he, dist_self]
      norm_num
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr hd)
    exact mem_iUnion.mpr ⟨(d, n), hn⟩
  obtain ⟨s, hs⟩ := ((hK.prod hK).diff hgood).elim_finite_subcover U hU hcover
  let D : Den := ⟨∏ j ∈ s, j.1.val, Nat.Coprime.prod_left fun j _ => j.1.property⟩
  refine ⟨D, 1 / (↑(s.sup Prod.snd) + 1 : ℝ), by positivity, ?_⟩
  intro χ hχ ψ hψ hbase i hi
  have hg : (χ, ψ) ∈ good := by
    by_contra hbad
    obtain ⟨j, hj, htest⟩ := mem_iUnion₂.mp (hs (a := (χ, ψ)) ⟨⟨hχ, hψ⟩, hbad⟩)
    have hd : j.1.val ∣ D.val := Finset.dvd_prod_of_mem (fun k => k.1.val) hj
    have hn : (j.2 : ℝ) ≤ ↑(s.sup Prod.snd) :=
      Nat.cast_le.mpr (Finset.le_sup (f := Prod.snd) hj)
    exact (hbase j.1 hd).not_gt (lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (add_le_add hn le_rfl)) htest)
  exact mem_iInter.mp hg ⟨i, Nat.lt_succ_of_le hi⟩

private lemma dist_obs_div (z : A) (χ ψ : X) :
    dist (obs z χ) (obs z ψ) = dist (obs z (χ / ψ)) (1, 1) := by
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [obs, ev, AddChar.div_apply', Circle.coe_div, dist_eq_norm,
    div_sub_one (Circle.coe_ne_zero _), norm_div, Circle.norm_coe, div_one]

private lemma den_pos (d : Den) : 0 < d.val := Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp (den_ne d))

private lemma den_real_pos (d : Den) : (0 : ℝ) < d.val := Nat.cast_pos.mpr (den_pos d)

private lemma tight_divisor {z : A} {χ ψ : X} {r : ℝ} (hr : 0 < r) {D : Den}
    (h : Tight (z / (D.val : A)) (χ / ψ) (r / (D.val : ℝ))) (d : Den) (hd : d.val ∣ D.val) :
    dist (obs (z / (d.val : A)) χ) (obs (z / (d.val : A)) ψ) ≤ r := by
  have h' := h.scale (D.val / d.val)
  rw [Nat.cast_div hd (den_ne d), Nat.cast_div hd (den_real_pos d).ne',
    div_mul_div_cancel₀' (den_ne D), div_mul_div_cancel₀' (den_real_pos D).ne'] at h'
  rw [dist_obs_div]
  exact (h'.dist_le (by positivity)).trans (div_le_self hr.le (Nat.one_le_cast.mpr (den_pos d)))

/-- Track the evaluations by a single subdivided observation. At times when
both characters are in `K`, prediction supplies the next `L` steps. -/
theorem track_block {K : Set X} (hK : IsCompact K) (hp : Predicts K) (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℕ → X → X → Prop) (z : A) (s : ℝ), 0 < s ∧
      (∀ χ ψ, dist (obs z χ) (obs z ψ) < s → P 0 χ ψ) ∧
      (∀ t χ ψ, P t χ ψ → dist (ev (rho^t) χ) (ev (rho^t) ψ) ≤ δ) ∧
      (∀ t χ ψ, P t χ ψ → dist (obs (rho^(t+1)) χ) (obs (rho^(t+1)) ψ) < 1/100 → P (t+1) χ ψ) ∧
      (∀ t χ ψ, P t χ ψ → act (rho^t) χ ∈ K → act (rho^t) ψ ∈ K → ∀ i : ℕ, i ≤ L → P (t+i) χ ψ) := by
  obtain ⟨D, ε, hε, hpredict⟩ := finite_prediction hK hp L
  let r := min ε (min δ (1 / 100))
  have hr : 0 < r := lt_min hε (lt_min hδ (by norm_num))
  have hrε : r ≤ ε := min_le_left _ _
  have hrδ : r ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ 1 / 100 := (min_le_right _ _).trans (min_le_right _ _)
  let P (t : ℕ) (χ ψ : X) := Tight (rho^t / (D.val : A)) (χ / ψ) (r / (D.val : ℝ))
  obtain ⟨s, hs, hstart⟩ := tight_small (1 / (D.val : A)) (div_pos hr (den_real_pos D))
  have step (t : ℕ) (χ ψ : X) (ht : P t χ ψ)
      (hn : dist (obs (rho^(t+1)) χ) (obs (rho^(t+1)) ψ) < 1 / 100) : P (t+1) χ ψ := by
    rw [pow_succ', dist_obs_div] at hn
    simpa only [P, pow_succ'] using tight_step D hr hr₁ ht hn
  refine ⟨P, 1 / (D.val : A), s, hs, ?_, ?_, step, ?_⟩
  · intro χ ψ h
    rw [dist_obs_div] at h
    simpa only [P, pow_zero] using hstart (χ / ψ) h
  · intro t χ ψ ht
    unfold P at ht
    have h := ht.scale D.val
    rw [mul_div_cancel₀ _ (den_ne D), mul_div_cancel₀ _ (den_real_pos D).ne'] at h
    have hdist := (h.dist_le hr.le).trans hrδ
    rw [← dist_obs_div, Prod.dist_eq] at hdist
    exact (max_le_iff.mp hdist).1
  · intro t χ ψ ht hχ hψ
    have hblock := hpredict _ hχ _ hψ (fun d hd => by
      simpa only [base, obs_act, ← mul_div_assoc, mul_one] using
        (tight_divisor hr ht d hd).trans hrε)
    intro i hi
    induction i with
    | zero => exact ht
    | succ i ih =>
      apply step (t+i) χ ψ (ih (Nat.le_of_succ_le hi))
      simpa only [traj, obs_act, ← pow_add, Nat.add_assoc] using hblock (i+1) hi

end HN.Harm
