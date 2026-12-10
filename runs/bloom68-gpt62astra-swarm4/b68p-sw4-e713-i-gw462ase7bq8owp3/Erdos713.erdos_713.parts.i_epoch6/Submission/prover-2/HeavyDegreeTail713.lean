import Submission.HeavyBookCount713

/-! Isolate the vertices strictly above a real degree cutoff. This uses just the
second moment on the original graph, not a hereditary extremal estimate. -/
namespace HeavyTag713
open SimpleGraph Finset Core
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Keep the original physical labels, dropping exactly the edges with a high endpoint. -/
noncomputable def trimAt (G : SimpleGraph V) (D : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (G.degree x : ℝ) ≤ D ∧ (G.degree y : ℝ) ≤ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem trimAt_le (G : SimpleGraph V) (D : ℝ) : trimAt G D ≤ G := fun _ _ h => h.1

theorem trimAt_degree (G : SimpleGraph V) {D : ℝ} (hD : 0 ≤ D) (x : V) :
    ((trimAt G D).degree x : ℝ) ≤ D := by
  classical
  by_cases hx : (G.degree x : ℝ) ≤ D
  · exact le_trans (by exact_mod_cast degree_le_of_le (v := x) (trimAt_le G D)) hx
  · have h : (trimAt G D).IsIsolated x := fun _ e => hx e.2.1
    rw [h.degree_eq_zero,Nat.cast_zero]; exact hD

omit [Fintype V] in
/-- Passing to a smaller graph cannot create the forbidden ordinary book. -/
theorem bookFree_of_le {G I : SimpleGraph V} (h : I ≤ G) {M : ℕ} (hf : BookFree G M) : BookFree I M := by
  intro x y hxy
  rintro ⟨u,v,hi,hw⟩
  apply hf (h hxy)
  refine ⟨u,v,hi,fun i => ?_⟩
  obtain ⟨a,b,c,d,e,f,g⟩ := hw i
  exact ⟨a,b,c,d,h e,h f,h g⟩

/-- The edge cost is at most the sum of the original high degrees. -/
theorem trimAt_edge_accounting (G : SimpleGraph V) (D : ℝ) :
    G.edgeFinset.card ≤ (trimAt G D).edgeFinset.card +
      ∑ x, if D < (G.degree x : ℝ) then G.degree x else 0 := by
  classical
  let high x y := D < (G.degree x : ℝ) ∧ G.Adj x y
  have hh : mass high = ∑ x, if D < (G.degree x : ℝ) then G.degree x else 0 := by
    apply sum_congr rfl; intro x _
    by_cases h : D < (G.degree x : ℝ) <;> simp [high,h,bit_degree]
  have cov : mass G.Adj ≤ mass (trimAt G D).Adj + (mass high + mass high) := calc
    _ ≤ mass (fun x y => (trimAt G D).Adj x y ∨ high x y ∨ high y x) := mass_mono (by
      intro x y e
      by_cases hx : D < (G.degree x : ℝ)
      · exact Or.inr (Or.inl ⟨hx,e⟩)
      by_cases hy : D < (G.degree y : ℝ)
      · exact Or.inr (Or.inr ⟨hy,e.symm⟩)
      exact Or.inl ⟨e,le_of_not_gt hx,le_of_not_gt hy⟩)
    _ ≤ _ := (mass_or_le ..).trans (Nat.add_le_add_left ((mass_or_le high _).trans_eq (by rw [mass_swap high])) _)
  rw [mass_adj,mass_adj,hh] at cov
  omega

/-- First-moment tail from the second moment. All strictly high vertices of the
original graph together have degree-sum at most `n√n` at `K_M=3M+6`. -/
theorem bookFree_degree_tail (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    let n : ℝ := Fintype.card V
    (∑ x, if (3*(M : ℝ)+6)*Real.sqrt n < (G.degree x : ℝ) then (G.degree x : ℝ) else 0) ≤ n*Real.sqrt n := by
  classical
  dsimp only
  let n : ℝ := Fintype.card V
  let K : ℝ := 3*(M : ℝ)+6
  change (∑ x, if K*Real.sqrt n < (G.degree x : ℝ) then (G.degree x : ℝ) else 0) ≤ n*Real.sqrt n
  have hn : 0 ≤ n := Nat.cast_nonneg _
  rcases hn.eq_or_lt with hz | hp
  · have hz' : (Fintype.card V : ℝ) = 0 := hz.symm
    have hv : Fintype.card V = 0 := by exact_mod_cast hz'
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hv
    simp [n]
  have hK : 0 < K := by dsimp only [K]; positivity
  apply (mul_le_mul_iff_of_pos_right (mul_pos hK (Real.sqrt_pos.2 hp))).mp
  calc
    _ = ∑ x, (if K*Real.sqrt n < (G.degree x : ℝ) then (G.degree x : ℝ) else 0) * (K*Real.sqrt n) := sum_mul ..
    _ ≤ ∑ x, (G.degree x : ℝ)^2 := by
      apply sum_le_sum; intro x _
      by_cases hx : K*Real.sqrt n < (G.degree x : ℝ)
      · rw [if_pos hx,sq]; exact mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)
      · rw [if_neg hx,zero_mul]; positivity
    _ ≤ K*n^2 := by dsimp only [K,n]; exact_mod_cast bookFree_moment_uniform G M hf
    _ = _ := by rw [show n*Real.sqrt n*(K*Real.sqrt n) = K*n*(Real.sqrt n)^2 by ring, Real.sq_sqrt hn]; ring

/-- Simultaneous, explicit trimming and cost bound, also at order zero. -/
theorem bookFree_trim (G : SimpleGraph V) (M : ℕ) (hf : BookFree G M) :
    let n : ℝ := Fintype.card V
    let D := (3*(M : ℝ)+6)*Real.sqrt n
    let I := trimAt G D
    I ≤ G ∧ BookFree I M ∧ (∀ x, (I.degree x : ℝ) ≤ D) ∧
      (G.edgeFinset.card : ℝ) ≤ I.edgeFinset.card + n*Real.sqrt n := by
  classical
  dsimp only
  let n : ℝ := Fintype.card V
  let D := (3*(M : ℝ)+6)*Real.sqrt n
  refine ⟨trimAt_le G D,bookFree_of_le (trimAt_le G D) hf,trimAt_degree G (D := D) (by dsimp only [D,n]; positivity),?_⟩
  have ht : (G.edgeFinset.card : ℝ) ≤ (trimAt G D).edgeFinset.card +
      (∑ x, if D < (G.degree x : ℝ) then (G.degree x : ℝ) else 0) := by
    exact_mod_cast trimAt_edge_accounting G D
  exact ht.trans (add_le_add_right (bookFree_degree_tail G M hf) _)

end HeavyTag713
