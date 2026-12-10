import Submission.PathShadow
/-! # Combinatorial upper recurrence on almost-regular hosts

No regularization theorem or lower-bound input is used. -/
namespace E571
open Function Finset SimpleGraph
namespace Route

lemma edges_le_degree_cap {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {D : ℕ} (h : ∀ w, G.degree w ≤ D) : edges G ≤ Fintype.card W * D := by
  classical
  have hsum : ∑ w, G.degree w = 2 * edges G := by
    rw [G.sum_degrees_eq_twice_card_edges,Shape.edges]; congr 2; ext e; simp
  have hh : ∑ w, G.degree w ≤ Fintype.card W * D := by simpa using sum_le_sum (fun w (_ : w ∈ univ) => h w)
  omega

noncomputable def coefficient (K J : ℕ) (C x : ℝ) := (J:ℝ)*C*(2*(K:ℝ))^(1+x)+1

lemma shadow_degree (m K J n d : ℕ) {C x : ℝ} (hC : 0 < C) (hx : 0 ≤ x) (hx' : x < 1)
    (hd : 0 < d) (A : Shape) (hnum : d^(m+3) ≤ J*n*edges A.graph)
    (hsize : Fintype.card A.V ≤ 2*K*d) (hup : (edges A.graph : ℝ) ≤ C*(Fintype.card A.V : ℝ)^(1+x)) :
    (d:ℝ) ≤ (coefficient K J C x)^(1/((m:ℝ)+2-x))*(n:ℝ)^(1/((m:ℝ)+2-x)) := by
  let z : ℝ := (m:ℝ)+2-x
  have hz : 0 < z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hpow : 0 < (d:ℝ)^(1+x) := Real.rpow_pos_of_pos hd' _
  have hs : (Fintype.card A.V : ℝ) ≤ (2*(K:ℝ))*(d:ℝ) := by exact_mod_cast hsize
  have hc : 0 < coefficient K J C x := by unfold coefficient; positivity
  have haux : (d:ℝ)^z ≤ coefficient K J C x*(n:ℝ) := by
    apply le_of_mul_le_mul_right _ hpow
    calc (d:ℝ)^z*(d:ℝ)^(1+x) = (d:ℝ)^(m+3 : ℕ) := by rw [← Real.rpow_add hd',← Real.rpow_natCast]; congr 1; dsimp [z]; push_cast; ring
         _ ≤ (J:ℝ)*n*(edges A.graph:ℝ) := by exact_mod_cast hnum
         _ ≤ (J:ℝ)*n*(C*((2*(K:ℝ))*(d:ℝ))^(1+x)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity); apply hup.trans; gcongr
         _ = ((J:ℝ)*C*(2*(K:ℝ))^(1+x))*(n:ℝ)*(d:ℝ)^(1+x) := by rw [Real.mul_rpow (by positivity) hd'.le]; ring
         _ ≤ _ := by unfold coefficient; gcongr; linarith
  calc (d:ℝ) ≤ (coefficient K J C x*(n:ℝ))^z⁻¹ := (Real.le_rpow_inv_iff_of_pos hd'.le (by positivity) hz).mpr haux
       _ = _ := by rw [Real.mul_rpow hc.le (by positivity)]; simp [z,one_div]
end Route

/-- The two-hub upper transformation on almost-regular bipartite hosts. -/
theorem routeBound (H : Shape) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (hH : H.Upper x) :
    ∀ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (c : W → Bool) (d : ℕ), (∀ ⦃u v⦄, G.Adj u v → c u ≠ c v) →
      (∀ w, d ≤ G.degree w ∧ G.degree w ≤ K*d) → ¬Routed H m G →
      (edges G : ℝ) ≤ C * (Fintype.card W : ℝ) ^ (1 + 1 / ((m:ℝ)+2-x)) := by
  classical
  intro K
  obtain ⟨D,J,h⟩ := Route.shadow_bound H m K
  obtain ⟨C,hC,hu⟩ := hH
  let β : ℝ := 1/((m:ℝ)+2-x)
  let B := Route.coefficient K J C x
  have hβ : 0 < β := by dsimp [β]; apply one_div_pos.mpr; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hB : 0 < B := by dsimp [B,Route.coefficient]; positivity
  let L : ℝ := D+B^β+1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨((K:ℝ)+1)*L,by positivity,?_⟩
  intro W _ G _ _ d _ hdeg hfree
  have hn : (edges G : ℝ) ≤ (Fintype.card W : ℝ)*((K:ℝ)*(d:ℝ)) := by exact_mod_cast Route.edges_le_degree_cap G (fun w => (hdeg w).2)
  cases isEmpty_or_nonempty W with
  | inl hW =>
    simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul] at hn
    exact hn.trans (by positivity)
  | inr hW =>
    have h1 : 1 ≤ (Fintype.card W : ℝ) := by exact_mod_cast (Fintype.card_pos (α := W))
    have hnβ := Real.one_le_rpow h1 hβ.le
    have hdL : (d:ℝ) ≤ L*(Fintype.card W:ℝ)^β := by
      by_cases hd : D < d
      · obtain ⟨A,hrt,hsize,hnum⟩ := h W G d hd hdeg hfree
        have hupper := hu A.V A.graph A.side (Route.shape_bipartite A) (fun hh => hfree (Route.routed_fits hh hrt))
        apply (Route.shadow_degree m K J _ d hC hx hx' (by omega) A hnum hsize hupper).trans
        apply mul_le_mul_of_nonneg_right _ (by positivity); change B^β ≤ L; dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) D]
      · have hd' : (d:ℝ) ≤ (D:ℝ) := by exact_mod_cast (le_of_not_gt hd)
        exact hd'.trans ((show (D:ℝ) ≤ L by dsimp [L]; linarith [Real.rpow_nonneg hB.le β]).trans (le_mul_of_one_le_right hL.le hnβ))
    change _ ≤ ((K:ℝ)+1)*L*(Fintype.card W:ℝ)^(1+β)
    rw [Real.rpow_add (by linarith : 0 < (Fintype.card W:ℝ)),Real.rpow_one]
    calc (edges G:ℝ) ≤ (Fintype.card W : ℝ)*((K:ℝ)*(d:ℝ)) := hn
         _ ≤ (Fintype.card W:ℝ)*(((K:ℝ)+1)*(L*(Fintype.card W:ℝ)^β)) := by gcongr <;> linarith
         _ = _ := by ring

end E571
