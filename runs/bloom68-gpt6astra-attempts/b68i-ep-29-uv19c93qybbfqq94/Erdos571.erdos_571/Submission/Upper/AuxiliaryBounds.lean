import Submission.Upper.AuxiliaryGraph

/-! Lifting auxiliary copies, and the quantitative endpoint estimate. -/
set_option backward.isDefEq.respectTransparency false
namespace Erdos571.Upper
open Finset Function SimpleGraph
open scoped Classical

/-- A uniform extremal estimate applies to any finite vertex type. -/
theorem HasUpper.card_edges_le {W V : Type*} [Fintype V]
    {H : SimpleGraph W} {r : ℝ} (hH : HasUpper H r) :
    ∃ A : ℝ, 0 < A ∧ ∀ (J : SimpleGraph V) [DecidableRel J.Adj], H.Free J →
      (J.edgeFinset.card : ℝ) ≤ A * (Fintype.card V : ℝ)^r := by
  obtain ⟨A, hA, hbound⟩ := hH
  exact ⟨A, hA, fun J _ hfree => (Nat.cast_le.mpr (card_edgeFinset_le_extremalNumber hfree)).trans (hbound _)⟩

namespace Auxiliary
/-- The actual auxiliary graph is H-free, because any H-copy gives a globally
oriented path system and hence a copy of the forbidden new target. -/
theorem free {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {sideH : W → Bool} {k n : ℕ} {G : SimpleGraph (Fin n)}
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → sideH x ≠ sideH y)
    (hcopy : ApexSubdivision.CopyProperty F H sideH k) (hfree : F.Free G)
    (t : Finset (FPath G ((k+1)+2))) (c : Fin n → Fin 3)
    (hr : ∀ p ∈ t, FPath.Rainbow c p) (u v : Fin n) (huv : u ≠ v)
    (hend : ∀ p ∈ t, p.val.start = u ∧ p.val.finish = v)
    (hdisj : (t : Set (FPath G ((k+1)+2))).Pairwise
      (fun p q => Disjoint p.middle.interior q.middle.interior)) : H.Free (graph t) := by
  rintro ⟨f⟩
  exact hfree (hcopy n G ((pathSystem t c hr u v huv hend hdisj).of_connected_copy f hH hside))
end Auxiliary

/-- The exact finite loss in the role-colouring and keyed packing steps. -/
def cleanPackingConstant (C : ℕ → ℕ) (ell : ℕ) : ℕ :=
  3^(ell+1) * (C ell + (ell-1)*FPath.middleCollision C ell)

/-- Every fixed-endpoint clean family has the required `Delta^(1+beta)` bound.
The auxiliary graph, its freeness, and its order bound are all constructed
inside the proof. -/
theorem clean_endpoint_bound {W T : Type*} {H : SimpleGraph W} {F : SimpleGraph T}
    {sideH : W → Bool} {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hH : H.Connected) (hside : ∀ ⦃x y⦄, H.Adj x y → sideH x ≠ sideH y)
    (hcopy : ApexSubdivision.CopyProperty F H sideH k) (hfree : F.Free G)
    (C : ℕ → ℕ) (Δ : ℕ) (hΔ : ∀ w, G.degree w ≤ Δ)
    (β A : ℝ) (hβ : 0 ≤ β) (hA : 0 < A)
    (hupper : ∀ m : ℕ, (extremalNumber m H : ℝ) ≤ A*(m : ℝ)^(1+β))
    (u v : Fin n) (s : Finset (FPath G ((k+1)+2)))
    (hs : ∀ p ∈ s, FPath.Clean C (k+1) p ∧ p.val.start = u ∧ p.val.finish = v) :
    (s.card : ℝ) ≤ (cleanPackingConstant C (k+1) : ℝ) * A * (2*(Δ : ℝ))^(1+β) := by
  by_cases huv : u = v
  · have hempty : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have he : p.val.start = p.val.finish := (hs p hp).2.1.trans (huv.trans (hs p hp).2.2.symm)
      have hi := congrArg Fin.val (p.property he)
      change 0 = (k+1)+2 at hi
      omega
    simp only [hempty, card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨c, t, hts, hr, hpair, hcount⟩ := FPath.clean_endpoint_packing C (by omega) u v s hs
    have hend (p) (hp : p ∈ t) : p.val.start = u ∧ p.val.finish = v := (hs p (hts hp)).2
    have hdisj : (t : Set (FPath G ((k+1)+2))).Pairwise
        (fun p q => Disjoint p.middle.interior q.middle.interior) :=
      fun _ hp _ hq hpq => (hpair hp hq hpq).2
    have hauxfree := Auxiliary.free hH hside hcopy hfree t c hr u v huv hend hdisj
    have he := Auxiliary.card_edges_ge t c hr (fun p hp q hq hpq => (hpair hp hq hpq).1)
    have hv := Auxiliary.card_vertices_le t u v Δ hend hΔ
    have hext := card_edgeFinset_le_extremalNumber hauxfree
    have ht : (t.card : ℝ) ≤ A * (2*(Δ : ℝ))^(1+β) := by
      calc
        _ ≤ ((Auxiliary.graph t).edgeFinset.card : ℝ) := Nat.cast_le.mpr he
        _ ≤ (extremalNumber (Fintype.card (Auxiliary.branches t)) H : ℝ) := Nat.cast_le.mpr hext
        _ ≤ A * (Fintype.card (Auxiliary.branches t) : ℝ)^(1+β) := hupper _
        _ ≤ A * (2*(Δ : ℝ))^(1+β) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hv) (by linarith)) hA.le
    calc
      _ ≤ (cleanPackingConstant C (k+1) : ℝ) * (t.card : ℝ) := by exact_mod_cast hcount
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht
          (Nat.cast_nonneg (cleanPackingConstant C (k+1)))

end Erdos571.Upper
