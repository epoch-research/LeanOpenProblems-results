import Mathlib

/-!
# Passing from the path-counting alternative to a Turán bound

The bounded-degree counting argument takes place in an almost regular subgraph.  Here we
absorb its numerical constants and pass from the minimum degree back to the extremal number.
-/

namespace Erdos571

open SimpleGraph Filter
open scoped Classical Asymptotics

/-- A global upper estimate with degree exponent `β` (edge exponent `1 + β`). -/
def EdgeBound {V : Type*} (F : SimpleGraph V) (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n F : ℝ) ≤ C * (n : ℝ) ^ (1 + β)

theorem EdgeBound.bigO {V : Type*} {F : SimpleGraph V} {β : ℝ} (h : EdgeBound F β) :
    (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 + β) := by
  obtain ⟨C, hC, h⟩ := h
  apply Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall ?_)
  intro n
  simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using h n

/-- Regularization input for a given target exponent. -/
def Regularizes (γ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C : ℝ, 0 < C → ∃ A : ℝ, 0 < A ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), A * (n : ℝ)^(1+γ) < (G.edgeFinset.card : ℝ) →
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), 0 < m ∧ H ⊑ G ∧ H.IsBipartite ∧
      (∀ u : Fin m, C * (m : ℝ)^γ ≤ (H.degree u : ℝ)) ∧
      ∀ u v : Fin m, (H.degree u : ℝ) ≤ K * H.degree v

/-- Numerical output of the path-counting argument when there is no copy of the
anchored subdivision. -/
def RegAlternative {V W : Type*} (F : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ K : ℕ, 0 < K → ∃ A D : ℕ, ∀ n : ℕ, 0 < n → ∀ (G : SimpleGraph (Fin n)) (d : ℕ),
    G.IsBipartite → D ≤ d → 0 < d →
    (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
    H ⊑ G ∨ ∃ m : ℕ, m ≤ 2*K*d ∧ d^(k+2) ≤ A*n*extremalNumber m F

/-- An inequality between ordinary integral powers and a previous extremal bound
forbids an arbitrarily large minimum-degree constant at the new exponent. -/
private lemma path_count_bound {β : ℝ} {k K A n d m : ℕ} (hβ : 0 ≤ β) (hk : β < k+1)
    (hn : 0 < n) (hd : 0 < d) {C : ℝ} (hC : 0 ≤ C)
    (hm : m ≤ 2*K*d)
    (h : (d : ℝ)^(k+2) ≤ A*n*(C*(m : ℝ)^(1+β))) :
    (d : ℝ) ≤ (((A : ℝ)*C*(2*K : ℝ)^(1+β))^(1 / ((k:ℝ)+1-β))) *
        (n : ℝ)^(1 / ((k:ℝ)+1-β)) := by
  let z : ℝ := (k : ℝ) + 1 - β
  have hz : 0 < z := sub_pos.mpr hk
  have hz' : 1/z*z = 1 := by field_simp
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h' : (d : ℝ)^(k+2) ≤ A*n*(C*((2 * (K : ℝ) * d)^(1+β))) := by
    refine h.trans ?_
    gcongr
    exact_mod_cast hm
  have hh : (d : ℝ)^z ≤ (A : ℝ) * C * (2*K : ℝ)^(1+β) * n := by
    apply le_of_mul_le_mul_right (a := (d:ℝ)^(1+β)) _ (Real.rpow_pos_of_pos hd' _)
    rw [← Real.rpow_add hd', show z + (1 + β) = ((k+2:ℕ):ℝ) by dsimp [z]; push_cast; ring,
      Real.rpow_natCast]
    rw [Real.mul_rpow (show 0 ≤ 2*(K:ℝ) by positivity) hd'.le] at h'
    convert! h' using 1 <;> ring
  have he := Real.rpow_le_rpow (Real.rpow_nonneg hd'.le _) hh (by positivity : 0 ≤ 1 / z)
  rw [← Real.rpow_mul hd'.le, show z * (1/z) = 1 by rwa [mul_comm], Real.rpow_one,
    Real.mul_rpow (by positivity) (by positivity)] at he
  exact he

/-- The exponent increment obtained from a `k`-edge replacement with two anchor
vertices is `1/(k+1-β)`. -/
theorem edgeBound_transfer {V W : Type*} {F : SimpleGraph V} {H : SimpleGraph W}
    {β : ℝ} {k : ℕ} (hβ : 0 ≤ β) (hb : β < 1) (hk : 0 < k)
    (old : EdgeBound F β) (alt : RegAlternative F H k)
    (reg : Regularizes (1 / ((k : ℝ) + 1 - β))) :
    EdgeBound H (1 / ((k : ℝ) + 1 - β)) := by
  classical
  let γ : ℝ := 1 / ((k : ℝ) + 1 - β)
  have hkβ : β < (k:ℝ)+1 := by
    have : (0:ℝ) ≤ k := by positivity
    linarith
  have hγ : 0 < γ := one_div_pos.mpr (sub_pos.mpr hkβ)
  obtain ⟨C, hC, hOld⟩ := old
  obtain ⟨K', hK', hr⟩ := reg
  let K := ⌈K'⌉₊
  have hK : 0 < K := Nat.ceil_pos.mpr hK'
  obtain ⟨A,D,hAlt⟩ := alt K hK
  let B : ℝ := ((A:ℝ)*C*(2*K:ℝ)^(1+β))^γ
  have hB : 0 ≤ B := by positivity
  let L : ℝ := B + D + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨M,hM,hreg⟩ := hr L hL
  refine ⟨M,hM,fun n => ?_⟩
  have hM' : 0 ≤ M*(n:ℝ)^(1+γ) := by positivity
  change (extremalNumber n H : ℝ) ≤ M * (n:ℝ)^(1+γ)
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by simpa only [Fintype.card_fin] using hM')).2
  intro G inst hfree
  rw [Subsingleton.elim inst (fun a b => Classical.propDecidable (G.Adj a b))]
  clear inst
  by_contra! large
  have hl : M * (n:ℝ)^(1+γ) < (G.edgeFinset.card : ℝ) := by simpa using large
  obtain ⟨s,S,hs,hSG,hbip,hmin,hmax⟩ := hreg n G hl
  letI : Nonempty (Fin s) := ⟨⟨0,hs⟩⟩
  obtain ⟨v,hv⟩ := S.exists_minimal_degree_vertex
  let d := S.degree v
  have hs₁ : 1 ≤ (s:ℝ)^γ := Real.one_le_rpow (by exact_mod_cast hs) hγ.le
  have hdL : L ≤ d := (le_mul_of_one_le_right hL.le hs₁).trans (hmin v)
  have hd : 0 < d := by exact_mod_cast hL.trans_le hdL
  have hD : D ≤ d := by exact_mod_cast (show (D : ℝ) ≤ d by dsimp [L] at hdL; linarith)
  obtain hcopy | ⟨m,hm,hm'⟩ := hAlt s hs S d hbip hD hd (fun u => hv.ge.trans (S.minDegree_le_degree u))
    (fun u => by exact_mod_cast (hmax u v).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil K') (by positivity)))
  · exact hfree (hcopy.trans hSG)
  · have he : (d : ℝ)^(k+2) ≤ (A:ℝ)*s*(C*(m:ℝ)^(1+β)) := calc
      _ ≤ (A:ℝ)*s*extremalNumber m F := by exact_mod_cast hm'
      _ ≤ _ := by gcongr; exact hOld m
    have hle : (d:ℝ) ≤ B * (s:ℝ)^γ := path_count_bound hβ hkβ hs hd hC.le hm he
    have hlt : B < L := by
      dsimp [L]
      have : 0 ≤ (D:ℝ) := by positivity
      linarith
    exact (not_lt_of_ge ((hmin v).trans hle))
      (mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hs) _))

end Erdos571
