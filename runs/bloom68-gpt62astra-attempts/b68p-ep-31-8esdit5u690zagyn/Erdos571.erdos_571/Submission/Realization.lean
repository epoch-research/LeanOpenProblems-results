import Submission.UpperTransfer
import Submission.Fields

/-! # Realization of rational Turán exponents

For a pattern with `a` private vertices and `e` edges the field construction
supplies the lower exponent `2-a/e` for a sufficiently large power. We
maintain a matching upper bound for *every* power. The two-hub transform
changes the surplus `σ = 1-a/e` to `1/(k+2-σ)`. The backward Euclidean
recursion for this transform decreases the denominator until the surplus
vanishes. The initial pattern is just an edge rooted at one endpoint.
-/

namespace Erdos571.Work
open SimpleGraph Asymptotics Filter

/-- All powers of an edge rooted at one end have at most a linear extremal number. -/
private theorem star_bound (t n : ℕ) : extremalNumber n (Pattern.rootedEdge.graph t) ≤ n*t := by
  classical
  have hsub : Pattern.rootedEdge.graph t ⊑ completeBipartiteGraph Unit (Fin t × Unit) := by
    apply IsContained.of_le
    rintro u v ⟨j, i, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ <;> simp [Pattern.rootedEdge, Pattern.loc]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff _ _).mpr
  intro G _ hG
  have hd (v : Fin n) : G.degree v ≤ t := by
    by_contra! hh
    apply hG
    apply hsub.trans
    apply completeBipartiteGraph_isContained_iff.mpr
    obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (s := G.neighborFinset v)
      (show t ≤ _ from hh.le)
    refine ⟨{v},s,by simp, by simpa using hc, ?_⟩
    intro u hu w hw
    have : u = v := by simpa using hu
    exact this ▸ (G.mem_neighborFinset v w).mp (hs hw)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (g := fun _ => t) (fun v _ => hd v)
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  simp only [Nat.cast_id] at hsum
  omega

private def Realized (σ : ℝ) : Prop :=
  ∃ P : Pattern, 0 < Fintype.card P.A ∧ Fintype.card P.A ≤ Fintype.card P.E ∧
    (Fintype.card P.A : ℝ) = (1-σ) * Fintype.card P.E ∧
    ∀ t : ℕ, P.HasCore t ∧ (fun n : ℕ => (extremalNumber n (P.graph t) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1+σ))

private theorem realized_zero : Realized 0 := by
  refine ⟨Pattern.rootedEdge, by exact Fintype.card_pos (α := Unit), le_rfl, by simp only [sub_zero,one_mul]; rfl, ?_⟩
  intro t
  refine ⟨Pattern.rootedEdge_hasCore t, isBigO_iff.mpr ⟨t, Eventually.of_forall fun n => ?_⟩⟩
  simpa [Real.norm_eq_abs, mul_comm] using (show (extremalNumber n (Pattern.rootedEdge.graph t) : ℝ) ≤ (n:ℝ)*t by exact_mod_cast star_bound t n)

private theorem realized_step {σ : ℝ} (hσ : Realized σ) (h0 : 0 ≤ σ) (h1 : σ < 1) (k : ℕ) :
    Realized (1 / ((k:ℝ)+2-σ)) := by
  obtain ⟨P, ha, hae, hratio, hP⟩ := hσ
  refine ⟨P.transform k, ?_, ?_, ?_, fun t => ⟨((hP t).1).transform k, Pattern.transfer_upper (hP t).1 k h0 h1 (hP t).2⟩⟩
  · rw [Pattern.card_transform_A]; omega
  · rw [Pattern.card_transform_A, Pattern.card_transform_E, Nat.add_mul, Nat.one_mul]; omega
  · rw [Pattern.card_transform_A, Pattern.card_transform_E]
    push_cast
    rw [hratio]
    have hne : (k:ℝ)+2-σ ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    field_simp
    ring

/-- `q + r` is the least multiple of `p` at least `q`. -/
private theorem next_params {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    ∃ k r : ℕ, r < p ∧ q + r = (k+2)*p := by
  let u := (q-1) / p
  let w := (q-1) % p
  have hu : 1 ≤ u := (Nat.le_div_iff_mul_le hp).mpr (by simpa using (show p ≤ q-1 by omega))
  have hw : w < p := Nat.mod_lt _ hp
  have hq : u * p + w = q - 1 := (Nat.mul_comm u p) ▸ Nat.div_add_mod (q-1) p
  refine ⟨u-1,p-(w+1),by omega,?_⟩
  rw [show u-1+2=u+1 by omega, Nat.add_mul, one_mul]
  omega

private theorem realized_fraction (q p : ℕ) (hpq : p < q) : Realized ((p:ℝ)/q) := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hz : p = 0
    · simpa [hz] using realized_zero
    have hp : 0 < p := Nat.pos_of_ne_zero hz
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hp.trans hpq
    obtain ⟨k,r,hr,heq⟩ := next_params hp hpq
    have heq' : (q:ℝ) + r = ((k:ℝ)+2)*p := by exact_mod_cast heq
    have h := realized_step (ih p hpq r hr) (by positivity) ((div_lt_one hp').mpr (by exact_mod_cast hr)) k
    have hden : (k:ℝ)+2-(r:ℝ)/p = (q:ℝ)/p := by field_simp; linarith
    rwa [hden, one_div_div] at h

/-- A light-path upper estimate and a polynomial-graph lower estimate hold for the
same power, which can then be relabelled on `Fin q`. -/
theorem rational_realization (α : ℚ) (h1 : 1 ≤ α) (h2 : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ) ^ (α:ℝ)) := by
  let s := α-1
  have hs₀ : 0 ≤ s := by dsimp [s]; linarith
  have hs₁ : s < 1 := by dsimp [s]; linarith
  have hnum : (s.num.toNat : ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hs₀)
  have hpq : s.num.toNat < s.den := by
    have h := hs₁
    rw [← s.num_div_den] at h
    have := (div_lt_one (by exact_mod_cast s.den_pos)).mp h
    have hi : s.num < (s.den : ℤ) := by exact_mod_cast this
    omega
  have hsr : (s : ℝ) = (s.num.toNat : ℝ)/s.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hnum.symm
  have hh := realized_fraction s.den s.num.toNat hpq
  rw [← hsr] at hh
  obtain ⟨P, ha, hae, iden, hP⟩ := hh
  obtain ⟨t, _, hlow⟩ := P.fields_lower ha hae
  have he : (Fintype.card P.E : ℝ) ≠ 0 := by exact_mod_cast (ha.trans_le hae).ne'
  have hsup : 1 + (s:ℝ) = (α:ℝ) := by dsimp [s]; push_cast; ring
  have hexp : 2 - (Fintype.card P.A : ℝ) / Fintype.card P.E = (α:ℝ) := by
    rw [iden, mul_div_cancel_right₀ _ he]; linarith
  rw [hexp] at hlow
  have hu := (hP t).2
  rw [hsup] at hu
  let e := Fintype.equivFin (P.V t)
  let iso := Iso.map e (P.graph t)
  refine ⟨_, (P.graph t).map e, Colorable.of_hom iso.symm.toHom (P.graph_isBipartite t), ?_⟩
  simpa only [← extremalNumber_congr_right iso] using (show IsTheta atTop _ _ from ⟨hu,hlow⟩)

end Erdos571.Work
