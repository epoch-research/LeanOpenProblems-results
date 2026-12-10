import Submission.LiftGraph
import Submission.LiftMaps

/-! # The two-neighborhood lift

From nice paths and the upper bound for the old pattern, deduce the degree
bound for the anchored replacement. Here `k` counts the private interior
vertices, so the paths between anchors have `k+3` edges. -/

namespace E571
noncomputable section
open SimpleGraph Finset Lift
open scoped Classical

/-- Divide out the edge exponent and take the positive root. -/
private theorem degree_from_count {d n M a γ : ℝ} (hd : 0 < d) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (ht : 0 < a-γ) (h : d^a ≤ n*M*d^γ) : d ≤ M^(1/(a-γ)) * n^(1/(a-γ)) := by
  rw [← Real.mul_rpow hM hn, one_div]
  apply (Real.le_rpow_inv_iff_of_pos hd.le (mul_nonneg hM hn) ht).2
  rw [Real.rpow_sub hd, div_le_iff₀ (Real.rpow_pos_of_pos hd _), mul_comm M n]
  exact h

/-- A clean branch-pair graph is free of `P` if its lifted host is free of the
anchored replacement. In particular it has at most order `d^γ` edges. -/
theorem regJ {V E : Type} [Fintype V] [Fintype E] (P : Pat V E) (k : ℕ) (γ : ℝ)
    (hγ : 1 ≤ γ) (h₂ : γ < 2) : NicePaths P k → P.Upper γ →
      RegJ P k (1 / ((k : ℝ)+3-γ)) := by
  classical
  intro nice upper K
  obtain ⟨C,d₀,_,hnice⟩ := nice K
  obtain ⟨H,hH,hupper⟩ := upper
  let D := C * loss k C
  let M : ℝ := (D : ℝ) * H * ((2*K : ℕ) : ℝ)^γ
  let t := (k : ℝ)+3-γ
  have ht : 0 < t := by dsimp only [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let A : ℝ := max ((d₀+1 : ℕ) : ℝ) (M^(1/t))
  have hA : 0 ≤ A := (Nat.cast_nonneg _).trans (le_max_left ..)
  refine ⟨A,hA,?_⟩
  intro W _ _ G c d hc hdeg hfree
  change (d : ℝ) ≤ A * (Fintype.card W : ℝ)^(1/t)
  by_cases hd : d₀+1 ≤ d
  · have hdpos : 0 < d := by omega
    obtain ⟨u,v,S,hvol,hpath,hpair,hinner⟩ := hnice W G c d (by omega) hc hdeg hfree
    obtain ⟨g,T,hTS,hkeep,hclean⟩ := select S (fun p hp => (hpath p hp).1.1) hpair hinner
    have hn : d^(k+3) ≤ Fintype.card W * D * T.card := hvol.trans (calc
      _ ≤ Fintype.card W * C * (loss k C * T.card) := Nat.mul_le_mul_left _ hkeep
      _ = _ := by dsimp only [D]; ring)
    have hne : T.Nonempty := by
      apply card_pos.mp
      by_contra hz
      have h0 : T.card = 0 := by omega
      rw [h0, Nat.mul_zero] at hn
      exact (Nat.not_lt_of_ge hn) (Nat.pow_pos hdpos)
    obtain ⟨Q,hJ,hsize⟩ := auxiliary hclean hne (fun p hp => hpath p (hTS hp)) hdeg
    have hmiss : ¬ P.Occ Q.graph Q.side := fun h => hfree (found_of_occ h hJ)
    have hT : (T.card : ℝ) ≤ H * (((2*K : ℕ) : ℝ) * (d : ℝ))^γ := calc
      _ = (Fintype.card T : ℝ) := by rw [Fintype.card_coe]
      _ ≤ (Q.graph.edgeFinset.card : ℝ) := by exact_mod_cast card_edges Q
      _ ≤ H * (Fintype.card (Vertices T) : ℝ)^γ := hupper _ _ _ (proper_graph Q) hmiss
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsize)
        (zero_le_one.trans hγ)) hH
    have hcount : (d : ℝ)^((k : ℝ)+3) ≤ (Fintype.card W : ℝ)*M*(d : ℝ)^γ := calc
      _ = (d : ℝ)^(k+3) := by rw [← Real.rpow_natCast _ (k+3), Nat.cast_add, Nat.cast_ofNat]
      _ ≤ (Fintype.card W : ℝ)*D*T.card := by exact_mod_cast hn
      _ ≤ ((Fintype.card W : ℝ)*D) * (H * (((2*K : ℕ) : ℝ) * (d : ℝ))^γ) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; dsimp only [M]; ring
    have hb := degree_from_count (show 0 < (d : ℝ) by exact_mod_cast hdpos) (Nat.cast_nonneg _) hM ht hcount
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · have hsmall : (d : ℝ) ≤ ((d₀+1 : ℕ) : ℝ) := by exact_mod_cast (show d ≤ d₀+1 by omega)
    have hn : 1 ≤ (Fintype.card W : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    exact (hsmall.trans (le_max_left ..)).trans
      (le_mul_of_one_le_right hA (Real.one_le_rpow hn (one_div_nonneg.mpr ht.le)))

end
end E571
