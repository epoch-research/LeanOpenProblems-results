import Submission.TidyInitial
import Submission.TidyPrune
import Submission.TidyReservoir
import Submission.TidyFinish

/-! Short-path cleanup in an almost regular graph. At each length impose an
endpoint cap on all intervals of that length. The reservoir alternative rules
out losing even half our current lower bound for the long-path count. -/

namespace E571
namespace TidyProof

private theorem retain {N A old kept lost : ℕ} (hn : N ≤ A*old) (ho : old ≤ kept+lost)
    (hl : 2*A*lost ≤ N) : N ≤ 2*A*kept := by
  have h := Nat.mul_le_mul_left A ho
  linarith only [h,hn,hl]

/-- In a model-free host we may cap all endpoint fibers up to `t`, while still
keeping a constant fraction of the natural length-`k+2` path count. The path
system depends on the host, but its bounds and degree cutoff do not. -/
private theorem cleanup (F : Pattern) {k K : ℕ} (hK : 0 < K)
    (hr : ∀ j, 2 ≤ j → j ≤ k → RichForces F k K j) (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ k) :
    ∃ D A L : ℕ, 0 < A ∧ 0 < L ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (d : ℕ), D ≤ d → 0 < Fintype.card V →
      (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) → ¬HubModel F k G →
      ∃ B : System G, B.Bounded t L ∧ Fintype.card V*d^(k+2) ≤ A*(B.pool (k+2)).card := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h₀ : t = 0
    · subst t
      refine ⟨2*(k+2),2^(k+2),1,by positivity,by decide,?_⟩
      intro V _ G _ d hd _ hdeg _
      exact ⟨initial G, initial_bound G, initial_many G _ d hd (fun v ↦ (hdeg v).1)⟩
    let n := k+2
    let j := t+1
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjn : j ≤ n := by dsimp [j,n]; omega
    obtain ⟨D,A,L,hA,hL,hprev⟩ := ih (by omega) (by omega)
    -- Fix the tolerated failure density from the cost of extending a short path.
    let E := 2*A*(n+1)*K^(n-j)
    have hE : 0 < E := by dsimp only [E]; positivity
    obtain ⟨s,hforce⟩ := hr j hj htk
    obtain ⟨Q,D₀,hres⟩ := many_failing K E L j s hK hE hL hj
    -- Q uses the old cap L, never the new multiplicity M or degree threshold D₁.
    obtain ⟨M,D₁,hmodel⟩ := hforce Q
    let H := threshold M j L
    refine ⟨max D (max D₀ D₁),2*A,max L H,by positivity,hL.trans_le (le_max_left ..),?_⟩
    intro V _ G _ d hd hm hdeg hfree
    have hmax (v) : G.degree v ≤ K*d := (hdeg v).2
    obtain ⟨B,hb,hmany⟩ := hprev G d (by omega) hm hdeg hfree
    have hb' : B.Bounded (j-1) L := by simpa only [j,Nat.add_sub_cancel] using hb
    let bad := failing B j H
    have hfew : E*bad.card < Fintype.card V*d^j := by
      by_contra! hh
      exact hfree (hmodel G d (by omega) hmax (hres G B M d (by omega) hm hmax hb' hh))
    refine ⟨prune B j H,prune_bounded B hb',retain hmany (prune_loss B hmax j H n hjn) ?_⟩
    calc
      2*A*((n+1)*((K*d)^(n-j)*bad.card)) = (E*bad.card)*d^(n-j) := by dsimp only [E]; rw [mul_pow]; ring
      _ ≤ (Fintype.card V*d^j)*d^(n-j) := Nat.mul_le_mul_right _ hfew.le
      _ = Fintype.card V*d^n := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hjn]

end TidyProof

/-- Either the rich-reservoir hypothesis produces a two-hub model, or there is
a large color-pinned family of long paths with bounded tag and interior fibers. -/
theorem tidy_or_model (F : Pattern) {k K : ℕ} (hk : 0<k) (hK : 0<K)
    (hr : ∀ j, 2 ≤ j → j ≤ k → RichForces F k K j) :
    ∃ D A L : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), D ≤ d → 0 < Fintype.card V → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      HubModel F k G ∨ Tidy G k d A L := by
  classical
  obtain ⟨D,A,L,-,-,h⟩ := TidyProof.cleanup F hK hr k hk le_rfl
  refine ⟨D,A*(k+3)^(k+3),max L (L*L),?_⟩
  intro V _ G _ d hd hm hdeg
  by_cases hf : HubModel F k G
  · exact Or.inl hf
  · obtain ⟨B,hb,hmany⟩ := h G d hd hm hdeg hf
    exact Or.inr (TidyProof.system_tidy B k d A L hm hb hmany)

end E571
