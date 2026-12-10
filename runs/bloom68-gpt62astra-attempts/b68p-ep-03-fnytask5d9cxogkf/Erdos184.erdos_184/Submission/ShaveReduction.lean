import Submission.ShavePieces

/-!
# One budget improvement

First pay for all circuits of length at least the density budget, at a cost
of at most `|S|`. Apply the order saving to the remaining small pieces. For
an input budget `|S| * t^p` this leaves `O(|S| * t^(p-1))` edges.
-/

namespace EG.ShaveTools
open Finset
universe u
variable {V : Type u} [DecidableEq V]

/-- Compose successive payments on a decreasing sequence of edge sets. -/
theorem pay_chain {E G F : Ed V} {a b : ℕ} (hg : G ⊆ E) (hf : F ⊆ G)
    (h : Pay (E \ G) a) (h' : Pay (G \ F) b) : Pay (E \ F) (a+b) := by
  rw [← sdiff_union_sdiff_cancel hg hf]
  exact h.add h' (sdiff_disjoint.mono_right sdiff_subset)

/-- Greedily paying for long circuits amortizes at least `d` edges per unit. -/
theorem delete_long (d : ℕ) (hd : 0 < d) (E : Ed V) :
    ∃ F ⊆ E, ∃ k, Pay (E \ F) k ∧ k*d ≤ E.card ∧ Short F d := by
  classical
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : Short E d
    · exact ⟨E,Subset.rfl,0,by simpa using (Pay.empty (V := V)),by simp,h⟩
    have hex : ∃ H ⊆ E, Circuit H ∧ d ≤ H.card := by
      by_contra! hn
      exact h (fun H hH hc => hn H hH hc)
    obtain ⟨H,hH,hc,hlen⟩ := hex
    have hcard := card_sdiff_add_card_eq_card hH
    have hlt : E \ H ⊂ E := ssubset_of_subset_of_ne sdiff_subset (fun hh => by rw [hh] at hcard; omega)
    obtain ⟨F,hF,k,hpay,hk,hs⟩ := ih _ hlt
    have hfirst : Pay (E \ (E \ H)) 1 := by rw [Finset.sdiff_sdiff_eq_self hH]; exact Pay.cycle hc
    exact ⟨F,hF.trans sdiff_subset,1+k,pay_chain sdiff_subset hF hfirst hpay,
      by rw [Nat.add_mul,one_mul]; omega,hs⟩

variable [Fintype V]

/-- Pay on every leaf of a small-piece certificate. The order-weighted cost
and remainder bounds add, because the edge sets (not necessarily supports)
are disjoint. -/
theorem Pieces.shave {p C z k m : ℕ} (hord : OrderShave.{u} p C) (hz : 2 ≤ z)
    (hk : k ≤ z^p) {E : Ed V} (h : Pieces k E m) (hs : Simple E) :
    ∃ F ⊆ E, Pay (E \ F) (C*m) ∧ F.card ≤ C*m*z^(p-1) := by
  induction h with
  | single S E hon hsize => exact hord S E z hz hs hon (hsize.trans hk)
  | @join G H a b hG hH hd ihG ihH =>
    obtain ⟨A,hA,pa,ca⟩ := ihG (fun v h => hs v (mem_union_left _ h))
    obtain ⟨B,hB,pb,cb⟩ := ihH (fun v h => hs v (mem_union_right _ h))
    refine ⟨A ∪ B,union_subset_union hA hB,?_,?_⟩
    · have eq : (G ∪ H) \ (A ∪ B) = (G \ A) ∪ (H \ B) := by
        ext e
        have hh : e ∈ G → e ∉ H := fun hg => Finset.disjoint_left.mp hd hg
        have ha : e ∈ A → e ∈ G := fun h => hA h
        have hb : e ∈ B → e ∈ H := fun h => hB h
        simp only [mem_sdiff,mem_union,not_or]; tauto
      rw [eq,Nat.mul_add]
      exact pa.add pb (hd.mono sdiff_subset sdiff_subset)
    · exact (card_union_le ..).trans ((Nat.add_le_add ca cb).trans_eq (by ring))

/-- Uniform one-step exponent saving in the edge budget, independent of order. -/
theorem budget_step {p C t : ℕ} (hp : 1 ≤ p) (hord : OrderShave.{u} p C) (ht : 2 ≤ t)
    (S : Finset V) (E : Ed V) (hs : Simple E) (hon : On E S) (hb : E.card ≤ S.card*t^p) :
    ∃ F ⊆ E, Pay (E \ F) ((2*C+1)*S.card) ∧
      F.card ≤ S.card * (2*C*3^(p-1) * t^(p-1)) := by
  have hd : 2 ≤ t^p := ht.trans (Nat.le_pow (by omega))
  obtain ⟨G,hG,k,pk,hk,hshort⟩ := delete_long (t^p) (by omega) E
  have hk' : k ≤ S.card := Nat.le_of_mul_le_mul_right (hk.trans hb) (by omega)
  obtain ⟨m,hm,hpieces⟩ := short_pieces hd S G hshort (fun v w he => hon v w (hG he))
  have hsize : 3*t^p ≤ (3*t)^p := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_pow (by omega))
  obtain ⟨F,hF,pf,hc⟩ := hpieces.shave hord (by omega : 2 ≤ 3*t) hsize (fun v he => hs v (hG he))
  refine ⟨F,hF.trans hG,(pay_chain hG hF pk pf).mono ?_,?_⟩
  · exact (Nat.add_le_add hk' (Nat.mul_le_mul_left C hm)).trans_eq (by ring)
  · calc
      F.card ≤ C*m*(3*t)^(p-1) := hc
      _ ≤ C*(2*S.card)*(3*t)^(p-1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hm)
      _ = _ := by rw [mul_pow]; ring

end EG.ShaveTools
