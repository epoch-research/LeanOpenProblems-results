import Submission.WindowDichotomy
import Submission.ManyPaths

/-! Almost-regular specialization of the finite light/rich dichotomy. -/

namespace Erdos571.Anchor
universe u

/-- For any fixed positive length `k`, either a patch exists or a positive
fraction of all long walks can be retained with every window of length at
most `k` light. The `force` parameter is exactly the routing theorem
`fun j hj hjk => rectangle_forces_patch hj hjk h m`. -/
theorem patch_or_light_batch (k h m K : ℕ) (hk : 0 < k) (hK : 0 < K)
    (force : Window.RectForces.{u} k h m) :
    ∃ c L d₀ : ℕ, 0 < c ∧ 0 < L ∧ 0 < d₀ ∧ ∀ {V : Type u} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d →
      (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → Patch G k h m ∨
        ∃ P : Finset (Seq V (k+2)), LightBatch G k L P ∧ Fintype.card V*d^(k+2) ≤ c*P.card := by
  let l := k+2
  let c₀ := (2*K)^l
  have hc : 0 < c₀ := by dsimp [c₀]; positivity
  obtain ⟨L,N,hL,prune⟩ := Window.light_of_initial k h m c₀ hk hc force
  refine ⟨c₀*2^(k-1),L,max N (2*l),by positivity,hL,lt_of_lt_of_le (by dsimp [l]; omega : 0 < 2*l)
    (le_max_right ..),?_⟩
  intro V _ _ G _ d hd lo hi
  let P₀ := simpleBatch G l
  have hlen : 2*l ≤ d := (le_max_right ..).trans hd
  have mass : Fintype.card V*(K*d)^l ≤ c₀*P₀.card := by
    calc
      _ = K^l*(Fintype.card V*d^l) := by rw [mul_pow]; ac_rfl
      _ ≤ K^l*(2^l*P₀.card) := Nat.mul_le_mul_left _ (many_simple_paths G l d hlen lo)
      _ = _ := by dsimp only [c₀]; rw [mul_pow]; ac_rfl
  have hd' : 0 < d := (show 0 < 2*l by dsimp [l]; omega).trans_le hlen
  rcases prune V G (K*d) (Nat.mul_pos hK hd') hi (fun z ↦ (le_max_left ..).trans (hd.trans (lo z)))
    P₀ (fun p h ↦ ((mem_simpleBatch G p).mp h).1) (fun p h ↦ ((mem_simpleBatch G p).mp h).2) mass with
      done|⟨P,_,hl,hcard⟩
  · exact .inl done
  · exact .inr ⟨P,hl,(Nat.mul_le_mul_left (Fintype.card V)
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left d hK) (k+2))).trans hcard⟩

end Erdos571.Anchor
