import Submission.E713.PortProbe

/-! # The other side of the coarse probe budget and the wedge truncation split

An arbitrary submatching need not cover many labels. Its exact deficit is kept
as a residual second moment. The chosen maximum matchings then have the required
absolute moment estimate from `PortMatch`. -/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem MatchingFamily.two_card_le_C (P : MatchingFamily G) (y z : V) :
    2*(P.M y z).card ≤ C G y z := by
  classical
  have hm : PairMatching (MatchRel G y z) (P.M y z) :=
    ⟨fun _ h => by obtain ⟨h1,h2,h3⟩ := P.spec h; exact ⟨h2,h1,h3⟩, fun _ h _ h' => P.unique h h'⟩
  rw [← hm.card_matchedEnds]
  apply card_le_card (t := matchCommon G y z)
  intro v hv
  rcases mem_union.mp hv with h|h <;> obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h <;>
    obtain ⟨_,_,hya,hza,hyb,hzb,_⟩ := P.spec hp
  · exact mem_matchCommon.mpr ⟨hya,hza⟩
  · exact mem_matchCommon.mpr ⟨hyb,hzb⟩

/-- Number of common neighbors outside a directed matching. -/
def MatchingFamily.residual (P : MatchingFamily G) (y z : V) : ℕ := C G y z - 2*(P.M y z).card

theorem MatchingFamily.residual_split (P : MatchingFamily G) (y z : V) :
    P.residual y z + 2*(P.M y z).card = C G y z := Nat.sub_add_cancel (P.two_card_le_C y z)

@[simp] theorem probeMatching_residual (G : SimpleGraph V) (y z : V) :
    (probeMatching G).residual y z = unmatched G y z := (unmatched_eq_sub G y z).symm

/-- Ordered, off-diagonal codegree mass, with isolated vertices allowed. -/
theorem probe_wedge_sum (G : SimpleGraph V) :
    (∑ q ∈ (univ : Finset V).offDiag, C G q.1 q.2) = ∑ v, G.degree v * (G.degree v - 1) := by
  classical
  let D := (univ : Finset V).offDiag
  let F (q : V×V) := matchCommon G q.1 q.2
  let H (v : V) := (G.neighborFinset v).offDiag
  have h1 := match_card_swap_le D univ F H (by
    intro q hq v hv
    obtain ⟨ha,hb⟩ := mem_matchCommon.mp hv
    exact ⟨mem_univ _,mem_offDiag.mpr ⟨(G.mem_neighborFinset ..).mpr ha.symm,
      (G.mem_neighborFinset ..).mpr hb.symm,(mem_offDiag.mp hq).2.2⟩⟩)
  have h2 := match_card_swap_le univ D H F (by
    intro v _ q hq
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hq
    exact ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩,mem_matchCommon.mpr
      ⟨((G.mem_neighborFinset ..).mp ha).symm,((G.mem_neighborFinset ..).mp hb).symm⟩⟩)
  simpa only [D,F,H,offDiag_card,← Nat.mul_sub_one,card_neighborFinset_eq_degree,card_matchCommon]
    using h1.antisymm h2

theorem MatchingFamily.wedge_split (P : MatchingFamily G) :
    (∑ v, G.degree v * (G.degree v - 1)) =
      (∑ q ∈ (univ : Finset V).offDiag, P.residual q.1 q.2) + 2*P.mass := by
  rw [← probe_wedge_sum, MatchingFamily.mass, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => (P.residual_split ..).symm

/-- No positive universal lower bound on the size of an arbitrary submatching is
possible without the residual term. -/
theorem probe_budget_lower_residual (P : MatchingFamily G) {lo : ℝ}
    (hd : ∀ v, G.degree v = 0 ∨ lo ≤ (G.degree v : ℝ)) :
    (lo-1)*Darts G ≤ 2*(P.mass : ℝ) + Fintype.card V*Real.sqrt
      ((∑ q ∈ (univ : Finset V).offDiag, P.residual q.1 q.2 ^ 2 : ℕ) : ℝ) := by
  classical
  let D := (univ : Finset V).offDiag
  let r (q : V×V) := P.residual q.1 q.2
  have nD : D.card ≤ (Fintype.card V)^2 := by simpa only [Fintype.card_prod,sq] using card_le_univ D
  have hroot : Real.sqrt (D.card : ℝ) ≤ Fintype.card V := Real.sqrt_le_iff.mpr
    ⟨Nat.cast_nonneg _,by exact_mod_cast nD⟩
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt D (fun _ => 1) (fun q => (r q : ℝ))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hCS
  have hr : ((∑ q ∈ D, r q : ℕ) : ℝ) ≤ (Fintype.card V : ℝ)*Real.sqrt ((∑ q ∈ D, r q^2 : ℕ) : ℝ) := by
    push_cast
    exact hCS.trans (mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _))
  have hw : (lo-1)*Darts G ≤ ((∑ v, G.degree v * (G.degree v-1) : ℕ) : ℝ) := by
    simp only [Darts,Nat.cast_sum,mul_sum,Nat.cast_mul]
    apply sum_le_sum
    intro v _
    by_cases hv : G.degree v = 0
    · simp [hv]
    · rw [Nat.cast_pred (Nat.pos_of_ne_zero hv), mul_comm (G.degree v : ℝ)]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right ((hd v).resolve_left hv) _) (Nat.cast_nonneg _)
  rw [P.wedge_split, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hw
  exact hw.trans ((add_le_add_left hr _).trans_eq (add_comm ..))

/-- Explicit residual second-moment budget from the blocked-pair count. -/
def probeMomentBound (G : SimpleGraph V) (Δ : ℕ) : ℕ :=
  (Fintype.card V)^2 + 2*((4*bigK+4)^2*(Fintype.card V)^2 + (4*bigK*Darts G)*Δ)

/-- Canonical lower matched-mass budget used together with `probe_budget_crude`. -/
theorem probe_budget_lower (G : SimpleGraph V) (Δ : ℕ) {lo : ℝ}
    (hd : ∀ v, G.degree v = 0 ∨ lo ≤ (G.degree v : ℝ)) (hΔ : ∀ v, G.degree v ≤ Δ) :
    (lo-1)*Darts G ≤ 2*((probeMatching G).mass : ℝ) + Fintype.card V*Real.sqrt (probeMomentBound G Δ) := by
  have h := probe_budget_lower_residual (probeMatching G) hd
  simp only [probeMatching_residual] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast sum_unmatched_sq_le G Δ hΔ)) (Nat.cast_nonneg _)) _)

/-- Finite truncation splitting, without division and valid even at threshold zero.
When `t < s = r+2m`, either `s ≤ 4m`, or `s ≤ 2r` and `t*s ≤ 4r²`. -/
theorem tailW_probe_split (P : MatchingFamily G) (t : ℕ) :
    t*tailW G t ≤ 4*(∑ q ∈ (univ : Finset V).offDiag, P.residual q.1 q.2 ^ 2) + 4*t*P.mass := by
  classical
  let S := univ.filter (fun q : V×V => q.1 ≠ q.2 ∧ t < C G q.1 q.2)
  have sub : S ⊆ (univ : Finset V).offDiag := fun q hq =>
    mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_filter.mp hq).2.1⟩
  have bound (s r m : ℕ) (hs : r+2*m = s) (ht : t < s) : t*s ≤ 4*r^2 + 4*t*m := by
    by_cases h : s ≤ 4*m
    · have h' := Nat.mul_le_mul_left t h
      nlinarith
    · have h' : s ≤ 2*r := by omega
      have hh := Nat.mul_le_mul (ht.le.trans h') h'
      nlinarith
  calc
    _ = ∑ q ∈ S, t*C G q.1 q.2 := by rw [tailW,mul_sum]
    _ ≤ ∑ q ∈ S, (4*P.residual q.1 q.2 ^ 2 + 4*t*(P.M q.1 q.2).card) := by
      exact sum_le_sum fun q hq => bound _ _ _ (P.residual_split ..) (mem_filter.mp hq).2.2
    _ ≤ ∑ q ∈ (univ : Finset V).offDiag, (4*P.residual q.1 q.2 ^ 2 + 4*t*(P.M q.1 q.2).card) :=
      sum_le_sum_of_subset sub
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, MatchingFamily.mass]

/-- The canonical tail bound needing no future list or stability assumptions. -/
theorem tailW_probe_le (G : SimpleGraph V) (t Δ : ℕ) (hΔ : ∀ v, G.degree v ≤ Δ) :
    t*tailW G t ≤ 4*probeMomentBound G Δ + 4*t*(probeMatching G).mass := by
  have h := tailW_probe_split (probeMatching G) t
  simp only [probeMatching_residual] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (sum_unmatched_sq_le G Δ hΔ)) _)

end E713.Port
