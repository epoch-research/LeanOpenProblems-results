import Submission.CleanPack

/-! # Packing light routes and bounding the degree of the host -/

namespace Erdos571.LightCap
open Clean6 SimpleGraph
open scoped Classical

/-- For fixed `a,b`, all left endpoints lie in `N(a)` and all right endpoints
lie in `N(b)`, so that the full shadow uses at most `deg a + deg b` vertices. -/
theorem shadow_order_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (a b : V) (Q : Finset (Tup V (k+2)))
    (hw : ∀ p ∈ Q, ∀ u : Fin (k+2), G.Adj (p u.castSucc) (p u.succ))
    (hab : ∀ p ∈ Q, p 0 = a ∧ p (Fin.last (k+2)) = b) :
    (Q.image Left).card + (Q.image Right).card ≤ G.degree a + G.degree b := by
  classical
  have hl : Q.image Left ⊆ G.neighborFinset a := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    apply (G.mem_neighborFinset _ _).mpr
    rw [← (hab p hp).1]
    exact hw p hp 0
  have hr : Q.image Right ⊆ G.neighborFinset b := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    apply (G.mem_neighborFinset _ _).mpr
    rw [← (hab p hp).2]
    have h := (hw p hp (Fin.last (k+1))).symm
    have hidx : (Fin.last (k+1)).castSucc = rightIx k := Fin.ext (by change k+1=1+k; omega)
    simpa only [Right, hidx, Fin.succ_last] using h
  simpa using Nat.add_le_add (Finset.card_le_card hl) (Finset.card_le_card hr)

/-- Receives the extremal inequality for each geometrically valid packed
shadow. Then one large uniformly capped family gives the finite degree bound. -/
theorem regular_light_bound {W V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (F : SimpleGraph W)
    (k C A K d : ℕ) (hk : 1 ≤ k) (hmax : ∀ v, G.degree v ≤ K*d)
    (S : Finset (Tup V (k+2))) (hcap : Capped S k C)
    (hw : ∀ p ∈ S, (∀ u : Fin (k+2), G.Adj (p u.castSucc) (p u.succ)) ∧ Function.Injective p)
    (hmass : Fintype.card V * d^(k+2) ≤ A * S.card)
    (hshadow : ∀ (a b : V) (Q : Finset (Tup V (k+2))),
      (∀ p ∈ Q, ∀ u : Fin (k+2), G.Adj (p u.castSucc) (p u.succ)) →
      (∀ p ∈ Q, Function.Injective p) → (∀ p ∈ Q, p 0 = a ∧ p (Fin.last (k+2)) = b) →
      ∀ χ : V → Fin 3, (∀ p ∈ Q, χ (Left p) = 0 ∧ χ (Right p) = 1 ∧ ∀ v ∈ Mid p, χ v = 2) →
      (Q : Set (Tup V (k+2))).InjOn (fun p => (Left p,Right p)) →
      (Q : Set (Tup V (k+2))).Pairwise (fun p q => Disjoint (Mid p) (Mid q)) →
      Q.card ≤ extremalNumber ((Q.image Left).card + (Q.image Right).card) F) :
    ∃ m : ℕ, m ≤ 2*K*d ∧ d^(k+2) ≤ (A*loss k C)*(Fintype.card V)*extremalNumber m F := by
  obtain ⟨a,b,Q,hQ,c,hcnt,hcol,hpair,hdisj⟩ := pack_clean hk hcap (fun p hp => (hw p hp).2)
  have hs {p} (hp : p ∈ Q) := (mem_fibers.mp <| hQ hp).1
  have hwp p (hp : p ∈ Q) := (hw p (hs hp)).1
  have hab p (hp : p ∈ Q) := (mem_fibers.mp <| hQ hp).2
  have he := hshadow a b Q hwp (fun p hp => (hw p (hs hp)).2) hab c hcol hpair hdisj
  let m := (Q.image Left).card + (Q.image Right).card
  refine ⟨m, ?_, ?_⟩
  · have h := shadow_order_le G k a b Q hwp hab
    exact h.trans (by nlinarith [hmax a, hmax b])
  · apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos : 0 < Fintype.card V)
    calc Fintype.card V * d ^ (k+2) ≤ _ := hmass.trans (Nat.mul_le_mul_left _ hcnt)
         _ = Fintype.card V * (A * loss k C * Fintype.card V * Q.card) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)

end Erdos571.LightCap
