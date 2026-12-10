import Submission.Framework
import Submission.HeavyDensity
import Submission.HeavyCleaning
import Submission.HeavyPlacement

/-! # Frequent heavy paths force the two-apex lift

Write the heavy path length as `k+1`, and the remaining length to the right
branch as `ell`. After pinning the second vertex, first choose distinct common
rich partners, preserving many rich *pairs*. Clean the last edges of all paths
for these pairs with a two-sided, weighted peeling argument. The two parts may
be tagged copies of host vertices: tree planting and subsequent private path
choices enforce injectivity in the host itself.
-/

namespace E571
namespace Heavy

private theorem forces_succ (H : Diagram) (k ell K Q f : ℕ) (hk : 0 < k) (hK : 0 < K) (hQ : 0 < Q) :
    ∃ L D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool),
      Proper G c → 0 < Fintype.card V → ∀ d : ℕ, D ≤ d →
      (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ∀ A : Finset (Seq V (k+1)),
      A ⊆ paths G (k+1) → SegBound A k f →
      Fintype.card V * d^(k+1) ≤ Q * (heavy A L).card → Lift H (k+ell) G := by
  classical
  let h := Fintype.card H.V
  let P := Q*(f+1)                    -- pin multiplicity and initial loss
  let B := K^(k+1)*P                  -- reciprocal density in X × Y
  let C := P*(2*(4*B)^h)              -- loss through the common-partner selection
  let M := width H ell
  let W := M*K^(k+1)*(f+1)            -- peeling cost in units of d^(k+1)
  let L := max (W*C+1) (bypass H k ell f)
  let D := 4*B*h+1
  have hB : 0 < B := by dsimp [B,P]; positivity
  refine ⟨L,D, ?_⟩
  intro V _ G _ _ _ hn d hd hdeg A hA hb hheavy
  let Δ := K*d
  have hmax (v : V) : G.degree v ≤ Δ := (hdeg v).2
  have hpow : Δ*Δ^k = K^(k+1)*d^(k+1) := by rw [← pow_succ']; exact mul_pow ..
  obtain ⟨w,Y,R,hY,hR,hrich,hcnt⟩ := pin_rich G hk hn hmax A hA hb hheavy
  let X := G.neighborFinset w
  have hX : X.card ≤ Δ := (hdeg w).2
  have hden : X.card * Y.card ≤ B * R.card := calc
    _ ≤ Δ*Δ^k := Nat.mul_le_mul hX hY
    _ = _ := hpow
    _ ≤ K^(k+1)*(P*R.card) := Nat.mul_le_mul_left _ hcnt
    _ = _ := (mul_assoc ..).symm
  have hsize : 4*B*h < X.card := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) hd) (hdeg w).1
  obtain ⟨S,hSX,hSc,T,hTR,hcommon,hret⟩ := common_partners X Y R h B hR hB hden hsize
  have hmass : d^(k+1) ≤ C*T.card := (hcnt.trans (Nat.mul_le_mul_left P hret)).trans_eq (mul_assoc ..).symm
  have hTpos : 0 < T.card := by
    have hdpos : 0 < d := lt_of_lt_of_le (Nat.zero_lt_succ _) hd
    have hh := lt_of_lt_of_le (Nat.pow_pos (n := k+1) hdpos) hmass
    by_contra he
    simp [Nat.eq_zero_of_not_pos he] at hh
  let Ystar := T.image Prod.snd
  have hYS : Ystar ⊆ Y := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_product.mp (hR (hTR hp))).2
  have hT : T ⊆ X ×ˢ Ystar := fun p hp => Finset.mem_product.mpr
    ⟨(Finset.mem_product.mp (hR (hTR hp))).1,Finset.mem_image_of_mem _ hp⟩
  have hbudget : M*(Ystar.card*(X.card*f)+X.card*Δ^k) < L*T.card := calc
    _ ≤ M*(Δ^k*(Δ*f)+Δ*Δ^k) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul ((Finset.card_le_card hYS).trans hY) (Nat.mul_le_mul_right _ hX)) (Nat.mul_le_mul_right _ hX))
    _ = M*(Δ*Δ^k)*(f+1) := by ring
    _ = W*d^(k+1) := by rw [hpow]; dsimp [W]; ac_rfl
    _ ≤ W*(C*T.card) := Nat.mul_le_mul_left _ hmass
    _ = W*C*T.card := (mul_assoc ..).symm
    _ < L*T.card := Nat.mul_lt_mul_of_pos_right ((Nat.lt_succ_self _).trans_le (le_max_left ..)) hTpos
  obtain ⟨J⟩ := terminal_core hk hmax X Ystar A hA hb T hT (fun p hp => (hrich p (hTR hp)).le) hbudget
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le (α := H.V) (β := ↥S) (by simp only [Fintype.card_coe,hSc,h]; rfl)
  let x : H.V ↪ V := pick.trans (Function.Embedding.subtype _)
  have hx (v) : x v ∈ S := (pick v).property
  apply core_lift H k ell f A hA hb w x (fun v => (G.mem_neighborFinset _ _).mp (hSX (hx v))) Ystar J
  intro v y hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
  exact (le_max_right ..).trans_lt (hrich _ (hcommon p hp _ (hx v)))

end Heavy

/-- Frequent heavy `j`-paths force the entire edge-indexed two-apex lift, with
 host-independent thresholds and no simplicity assumption on the diagram. -/
theorem heavy_forces (H : Diagram) (s K Q f j : ℕ) (hj : 2 ≤ j) (hjs : j ≤ s+1) (hK : 0 < K) (hQ : 0 < Q) :
  ∃ L D : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool),
    Proper G c → 0 < Fintype.card V → ∀ d : ℕ, D ≤ d →
    (∀ x, d ≤ G.degree x ∧ G.degree x ≤ K*d) → ∀ A : Finset (Seq V j),
    A ⊆ paths G j → SegBound A (j-1) f → Fintype.card V * d^j ≤ Q * (heavy A L).card → Lift H s G := by
  cases j with
  | zero => omega
  | succ k =>
    simpa only [Nat.add_sub_of_le (show k ≤ s by omega), show k+1-1 = k by omega] using
      Heavy.forces_succ H k (s-k) K Q f (by omega) hK hQ

end E571
