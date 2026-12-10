import Submission.Erdos713.RegularInputs
import Submission.Erdos713.FineMatrix

/-! # Strong-cell bridge to the ordered-chain interface -/
namespace E713.Wedge
open Finset
open scoped Classical
noncomputable section
universe m n
variable {V W : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma strongM_eq_mass (D : SimpleGraph V) (K : ℕ) (Δ : ℝ) (pin : V → V → Finset W) (near : W → Finset V) :
    RunKernel.mass (strongRecord D K Δ pin near) = strongM D K Δ pin near := rfl

omit [DecidableEq V] in
lemma total_eq_mTotal (A : Matrix V V ℝ) : RunKernel.total A = mTotal A := rfl

omit [DecidableEq V] in
lemma adj_bi (D : SimpleGraph V) {Δ : ℝ} (hd : ∀ u, (D.degree u:ℝ) ≤ Δ) (hpos : 0 < Δ) :
    RunKernel.Bi (adjM D Δ) := by
  refine ⟨adjM_nonneg D hpos.le,?_,?_⟩
  · intro i; rw [adjM_row]; exact (div_le_one hpos).mpr (hd i)
  · intro j; rw [adjM_col]; exact (div_le_one hpos).mpr (hd j)

omit [DecidableEq V] in
lemma strong_Bi (D : SimpleGraph V) (K : ℕ) {Δ : ℝ} (pin : V → V → Finset W) (near : W → Finset V)
    (hd : ∀ u, (D.degree u:ℝ) ≤ Δ) (hpos : 0 < Δ) : RunKernel.Bi (RunKernel.mass (strongRecord D K Δ pin near)) := by
  have hS := adj_bi D hd hpos
  refine ⟨(fun _ _ => mass_strong_nonneg ..),?_,?_⟩
  · intro a
    calc
      _ ≤ ∑ j, ∑ z, adjM D Δ a z * adjM D Δ z j := sum_le_sum fun j _ => strongPair_le D K Δ pin near a j
      _ = ∑ z, ∑ j, adjM D Δ a z * adjM D Δ z j := sum_comm
      _ = ∑ z, adjM D Δ a z * ∑ j, adjM D Δ z j := by simp only [mul_sum]
      _ ≤ ∑ z, adjM D Δ a z := sum_le_sum fun z _ => by
        simpa using mul_le_mul_of_nonneg_left (hS.rows z) (hS.nn a z)
      _ ≤ _ := hS.rows a
  · intro j
    calc
      _ ≤ ∑ a, ∑ z, adjM D Δ a z * adjM D Δ z j := sum_le_sum fun a _ => strongPair_le D K Δ pin near a j
      _ = ∑ z, ∑ a, adjM D Δ a z * adjM D Δ z j := sum_comm
      _ = ∑ z, (∑ a, adjM D Δ a z) * adjM D Δ z j := by simp only [sum_mul]
      _ ≤ ∑ z, adjM D Δ z j := sum_le_sum fun z _ => by
        simpa using mul_le_mul_of_nonneg_right (hS.cols z) (hS.nn z j)
      _ ≤ _ := hS.cols j

/-- The graph hypotheses packaged directly as `RunKernel` inputs. -/
lemma C_regular_inputs (D : SimpleGraph V) (K : ℕ) {Δ a : ℝ} (pin : V → V → Finset W) (near : W → Finset V)
    (hd : ∀ u, (D.degree u:ℝ) ≤ Δ) (hd' : ∀ u, a*Δ ≤ (D.degree u:ℝ)) (hpos : 0 < Δ) :
    let S := adjM D Δ; let T := RunKernel.mass (strongRecord D K Δ pin near)
    RunKernel.Bi S ∧ RunKernel.Bi T ∧ RunKernel.Dom T (S^2) ∧
      (∀ i, a ≤ ∑ j,S i j) ∧ (∀ j, a ≤ ∑ i,S i j) ∧
      (∀ i j, S i j ≤ 1/Δ) ∧ (∀ i j,S i j=S j i) ∧ (∀ i j,T i j=T j i) := by
  refine ⟨adj_bi D hd hpos,strong_Bi D K pin near hd hpos,strongM_le_sq D K Δ pin near,?_,?_,
    adjM_bound D hpos.le,adjM_swap D Δ,mass_strong_swap D K Δ pin near⟩
  · intro i; rw [adjM_row]; exact (le_div_iff₀ hpos).mpr (hd' i)
  · intro j; rw [adjM_col]; exact (le_div_iff₀ hpos).mpr (hd' j)

/-- Both sides of the native endpoint estimate: all walks retain weight at
    least `a^L` per initial point, and every good chain is dominated by the
    native adjacency power. -/
lemma native (D : SimpleGraph V) (K : ℕ) {Δ a : ℝ} (pin : V → V → Finset W) (near : W → Finset V)
    (hmax : ∀ u, (D.degree u:ℝ) ≤ Δ) (hmin : ∀ u, a*Δ ≤ (D.degree u:ℝ)) (hpos : 0 < Δ) (ha : 0 ≤ a) (k : ℕ) :
    let S := adjM D Δ; let T := RunKernel.mass (strongRecord D K Δ pin near)
    Fintype.card V * a^(2*k+1) ≤ RunKernel.total (S^(2*k+1)) ∧
      RunKernel.Dom (T^k*S) (S^(2*k+1)) := by
  dsimp only []
  have hlo (i) : a ≤ ∑ j, adjM D Δ i j := by rw [adjM_row]; exact (le_div_iff₀ hpos).mpr (hmin i)
  refine ⟨?_,RunKernel.cell_chain_dom (fun _ _ => mass_strong_nonneg ..) (adj_bi D hmax hpos) (strongM_le_sq D K Δ pin near) k⟩
  simpa [RunKernel.total] using sum_le_sum (s := univ) fun i _ =>
    row_pow_lower (adjM D Δ) ha (adjM_nonneg D hpos.le) hlo (2*k+1) i

/-- Effective normalized mean lower bound for the actual endpoint kernel. -/
lemma strong_endpoint_density [Nonempty V] (D : SimpleGraph V) {r K J : ℕ} {Δ a : ℝ}
    (H : HasBoundedCovers D r) (hK : r+1 ≤ K) (pin : V → V → Finset W) (near : W → Finset V)
    {ℓ B : ℕ} (hp : ∀ x u, (pin x u).card ≤ ℓ) (hn : ∀ w, (near w).card ≤ B)
    (hmax : ∀ u, (D.degree u : ℝ) ≤ Δ) (hmin : ∀ u, a*Δ ≤ (D.degree u:ℝ)) (hpos : 0 < Δ) (ha : 0 ≤ a)
    (k : ℕ) :
    let S := adjM D Δ; let T := RunKernel.mass (strongRecord D K Δ pin near)
    a^(2*k+1)-k*clipErr (Fintype.card V) r K J ℓ B Δ ≤ RunKernel.total (T^k*S)/Fintype.card V := by
  dsimp only []
  apply matrix_density_of_chain_loss _ _ k ha (adjM_nonneg D hpos.le)
  · intro i; rw [adjM_row]; exact (le_div_iff₀ hpos).mpr (hmin i)
  · exact strongM_defect D H hK pin near hp hn hmax hpos
  · exact RunKernel.cell_chain_loss (fun _ _ => mass_strong_nonneg D K Δ pin near _ _)
      (adj_bi D hmax hpos) (strongM_le_sq D K Δ pin near) k

/-- Final finite hierarchy: irrespective of subsequent local cover, mark,
    and near-set bounds, at large enough blowup and vertex counts the
    endpoint mean is bounded below by half its all-walk lower bound. -/
lemma strong_endpoint_scales (k : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∀ r : ℕ, ∀ K ℓ B : ℕ, ∃ N : ℕ, 0 < N ∧
      ∀ (V : Type m) (W : Type n) [Fintype V] [DecidableEq V] [Nonempty V] (D : SimpleGraph V),
      N ≤ Fintype.card V → ∀ Δ : ℝ, c*Real.sqrt ((t:ℝ)*Fintype.card V) ≤ Δ →
      HasBoundedCovers D r → r+1 ≤ K → ∀ (pin : V → V → Finset W) (near : W → Finset V),
      (∀ x u, (pin x u).card ≤ ℓ) → (∀ w, (near w).card ≤ B) →
      (∀ u, (D.degree u:ℝ) ≤ Δ) → (∀ u, a*Δ ≤ (D.degree u:ℝ)) →
      a^(2*k+1)/2 ≤ RunKernel.total (RunKernel.mass (strongRecord D K Δ pin near)^k * adjM D Δ) / Fintype.card V := by
  set ε := a^(2*k+1)/(2*((k:ℝ)+1)) with heq
  have he : 0 < ε := by rw [heq]; positivity
  obtain ⟨t₀,ht₀,h⟩ := clipErr_scales he hc
  refine ⟨t₀,ht₀,?_⟩; intro t ht r K ℓ B
  obtain ⟨J,hJ⟩ := h t ht r
  obtain ⟨N,hN,hcut⟩ := hJ K ℓ B
  refine ⟨N,hN,?_⟩; intro V W _ _ _ D hn Δ hscale H hK pin near hp hnear hmax hmin
  have htp : (0:ℝ) < t := by exact_mod_cast (lt_of_lt_of_le ht₀ ht)
  have hnp : (0:ℝ) < Fintype.card V := by positivity
  have hΔ : 0 < Δ := lt_of_lt_of_le (by positivity) hscale
  exact chain_slack k ha (hcut _ hn Δ hscale)
    (strong_endpoint_density (a:=a) D H hK pin near hp hnear hmax hmin hΔ ha.le k)

end
end E713.Wedge
