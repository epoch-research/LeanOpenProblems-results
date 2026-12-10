import Submission.NormalizeSharp

/-! # Choosing layouts with slowly varying trimming parameters

For each accuracy the degree trim is chosen first; its threshold is fixed
when applying `LayoutBound`. Only after this finite estimate do we send the
accuracy to zero. No uniformity in the trim parameter is required.
-/
namespace E713.Normalize
open Finset SimpleGraph Filter Topology
open scoped Classical
noncomputable section

lemma free_sub {V : Type*} {B G : SimpleGraph V} (h : B ≤ G) (free : H.Free G) : H.Free B :=
  fun ⟨f⟩ => free ⟨(Copy.ofLE _ _ h).comp f⟩

lemma ec_mono {V : Type*} [Fintype V] {B G : SimpleGraph V} (h : B ≤ G) : ec B ≤ ec G :=
  Nat.cast_le.mpr (card_le_card (edgeFinset_mono h))

/-- Fixed accuracy: trim, then clean, at a total cost of two edge errors. -/
theorem approximate (hL : LayoutBound) (hT : TrimBound) (η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G → N ≤ Fintype.card V →
      ∃ B ≤ G, ∃ L : Layout B, ec G ≤ ec B + 2*η*size32 (Fintype.card V) ∧
        (layoutErr L : ℝ) ≤ η * (Fintype.card V : ℝ)^2 := by
  obtain ⟨D,hD,trim⟩ := hT η hη
  obtain ⟨N,clean⟩ := hL D η hD hη
  refine ⟨N,?_⟩
  intro V _ G free hn
  obtain ⟨A,subA,deg,lossA⟩ := trim G free
  obtain ⟨B,subB,L,lossB,err⟩ := clean A (free_sub subA free) hn deg
  exact ⟨B,subB.trans subA,L,by linarith only [lossA,lossB],err⟩

/-- The §5 upper bound on arbitrary free hosts: the leading coefficient of
`n √n` is at most one, including the cost of trimming and cleaning. -/
theorem sharp_edge_upper (hL : LayoutBound) (hT : TrimBound) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V), H.Free G → N ≤ Fintype.card V →
      ec G ≤ (1+ε)*size32 (Fintype.card V) := by
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N,ok⟩ := approximate hL hT η hη
  refine ⟨N,?_⟩
  intro V _ G free hn
  obtain ⟨B,_,L,loss,err⟩ := ok G free hn
  let n : ℝ := Fintype.card V
  let m := size32 (Fintype.card V)
  have hm : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have mm : m^2 = n*n^2 := by
    change (n*Real.sqrt n)^2 = n*n^2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have eb : ec B ≤ (1+η)*m := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith only [hη]) hm)
    calc
      (ec B)^2 ≤ n*(n^2+layoutErr L) := edge_sq_bound L
      _ ≤ n*(n^2+η*n^2) := by gcongr
      _ = (1+η)*m^2 := by rw [mm]; ring
      _ ≤ (1+η)^2*m^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        nlinarith only [sq_nonneg η,hη]
      _ = _ := (mul_pow ..).symm
  change ec G ≤ ec B + 2*η*m at loss
  change ec G ≤ (1+ε)*m
  dsimp only [η] at loss eb
  linarith only [loss,eb]

private def emptyLayout (V : Type*) [Fintype V] : Layout (⊥ : SimpleGraph V) where
  chunk _ _ := ∅
  sub _ _ := empty_subset _
  self _ _ h := h.elim
  same _ _ _ _ := rfl
  bound _ _ _ := by simp

/-- Choose the greatest available level at most `i`. Each fixed level is
available eventually, so the chosen level tends to infinity on the original
index set (not merely on a subsequence). -/
private lemma slow_levels (P : ℕ → ℕ → Prop) (event : ∀ k, ∀ᶠ i in atTop, P k i) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ i in atTop, P (j i) i := by
  let j (i : ℕ) := Nat.findGreatest (fun k => P k i) i
  refine ⟨j,tendsto_atTop.mpr (fun k => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop k,event k] with i hi hok
    exact Nat.le_findGreatest hi hok
  · filter_upwards [event 0] with i hok
    exact Nat.findGreatest_spec (P := fun k => P k i) (Nat.zero_le i) hok

/-- Intermediate sequence: the degree caps at the approximation stages can
diverge, but the two normalized errors vanish. -/
theorem diagonal_layout (hL : LayoutBound) (hT : TrimBound) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (G : ∀ i, SimpleGraph (Fin (n i)))
    (free : ∀ i, H.Free (G i)) (e : EdgeLimit n G) :
    ∃ (B : ∀ i, SimpleGraph (Fin (n i))) (L : ∀ i, Layout (B i)), (∀ i, B i ≤ G i) ∧
      EdgeLimit n B ∧ Tendsto (fun i => (layoutErr (L i) : ℝ)/(n i : ℝ)^2) atTop (𝓝 0) := by
  let δ (k : ℕ) := 1 / ((k:ℝ)+1)
  choose N get using (fun k => approximate hL hT (δ k) (by dsimp [δ]; positivity))
  obtain ⟨j,hj,valid⟩ := slow_levels (fun k i => N k ≤ n i) (fun k => hn.eventually_ge_atTop (N k))
  -- At unavailable (initial) indices only the spanning-subgraph condition matters.
  let quality (i : ℕ) (B : SimpleGraph (Fin (n i))) (L : Layout B) : Prop := N (j i) ≤ n i →
    ec (G i) ≤ ec B + 2*δ (j i)*size32 (n i) ∧ (layoutErr L : ℝ) ≤ δ (j i)*(n i : ℝ)^2
  have pick (i : ℕ) : ∃ B ≤ G i, ∃ L : Layout B, quality i B L := by
    by_cases ok : N (j i) ≤ n i
    · obtain ⟨B,sub,L,loss,err⟩ := get (j i) (G i) (free i) (by simpa only [Fintype.card_fin] using ok)
      exact ⟨B,sub,L,fun _ => by simpa only [Fintype.card_fin] using And.intro loss err⟩
    · exact ⟨⊥,bot_le,emptyLayout _,fun h => (ok h).elim⟩
  choose B sub L good using pick
  have hδ : Tendsto (fun i => δ (j i)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  have hG : Tendsto (fun i => ec (G i) / size32 (n i)) atTop (𝓝 1) := e
  refine ⟨B,L,sub,?_,?_⟩
  · have low : Tendsto (fun i => ec (G i) / size32 (n i) - 2 * δ (j i)) atTop (𝓝 1) := by
      simpa only [mul_zero,sub_zero] using hG.sub (tendsto_const_nhds.mul hδ :
        Tendsto (fun i => 2 * δ (j i)) atTop (𝓝 (2*0)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low hG
    · filter_upwards [valid,hn.eventually_gt_atTop 0] with i ok pos
      have np : 0 < (n i : ℝ) := Nat.cast_pos.mpr pos
      have hp : 0 < size32 (n i) := mul_pos np (Real.sqrt_pos.mpr np)
      have loss := (good i ok).1
      apply (le_div_iff₀ hp).mpr
      rw [sub_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [loss]
    · exact Eventually.of_forall fun i => div_le_div_of_nonneg_right (ec_mono (sub i)) (by positivity)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
    · exact Eventually.of_forall fun i => by positivity
    · filter_upwards [valid,hn.eventually_gt_atTop 0] with i ok pos
      exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr pos : 0 < (n i : ℝ)))).mpr (good i ok).2

end
end E713.Normalize
