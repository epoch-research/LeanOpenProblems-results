import Submission.HeavyCounting
import Submission.HeavyCore

/-! # Terminal-edge cleaning for the common-rich terminals -/

namespace E571.Heavy

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Collect the *whole* fiber of every indicated pair. For a fixed last edge,
charge either to a light prefix with a specified start, or to a distinct prefix
ending at the penultimate vertex. -/
theorem terminal_core {k f M Δ L : ℕ} (hk : 0 < k) (hmax : ∀ x, G.degree x ≤ Δ)
    (X Y : Finset V) (A : Finset (Seq V (k+1))) (hA : A ⊆ paths G (k+1)) (hb : SegBound A k f)
    (T : Finset (V × V)) (hT : T ⊆ X ×ˢ Y) (hrich : ∀ a ∈ T, L ≤ (endsFiber A a.1 a.2).card)
    (hbudget : M*(Y.card*(X.card*f) + X.card*Δ^k) < L*T.card) : Nonempty (Core G Y M) := by
  classical
  let key (p : Seq V (k+1)) := (first p,last p)
  let P := A.filter fun p => key p ∈ T
  have ha {p} (hp : p ∈ P) := (Finset.mem_filter.mp hp).1
  have hxy {p} (hp : p ∈ P) : first p ∈ X ∧ last p ∈ Y := Finset.mem_product.mp (hT (Finset.mem_filter.mp hp).2)
  have pathP {p} (hp : p ∈ P) : IsPath G p := (Finset.mem_filter.mp (hA (ha hp))).2
  have hmass : L*T.card ≤ P.card := calc
    L*T.card = ∑ _a ∈ T, L := by simp [mul_comm]
    _ ≤ ∑ a ∈ T, (P.filter fun p => key p = a).card := by
      apply Finset.sum_le_sum
      intro a hmem
      apply (hrich a hmem).trans
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hp,hx,hy⟩ := Finset.mem_filter.mp hp
      have he : key p = a := Prod.ext hx hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp,he.symm ▸ hmem⟩,he⟩
    _ = _ := (Finset.card_eq_sum_card_fiberwise fun p hp => (Finset.mem_filter.mp hp).2).symm
  let B := P.image pref
  let cz (z : V) := (B.filter fun q => last q = z).card
  have htotal : ∑ z, cz z ≤ X.card*Δ^k := by
    have he : B.card = ∑ z, cz z := Finset.card_eq_sum_card_fiberwise (f := last) fun _ _ => Finset.mem_univ _
    rw [← he]
    apply from_bound hmax
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨pref_path (pathP hp), (hxy hp).1⟩
  let Py (y : V) := P.filter fun p => last p = y
  let E (y z : V) := (Py y).filter fun p => last (pref p) = z
  let a (y z : V) := (E y z).card
  have spec {y z p} (hp : p ∈ E y z) : p ∈ P ∧ last p = y ∧ last (pref p) = z := by
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, hz⟩
  have hy (y z) : a y z ≤ X.card*f := by
    apply count_by (E y z) X first fun p hp => (hxy (spec hp).1).1
    intro x _
    apply le_trans _ (hb 0 k (by omega) hk le_rfl x z)
    apply Finset.card_le_card_of_injOn pref
    · intro p hp
      obtain ⟨hp,hx⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp,_,hz⟩ := spec hp
      exact Finset.mem_filter.mpr ⟨pref_mem (ha hp),hx,hz⟩
    · intro p hp q hq he
      exact pref_last_ext he ((spec (Finset.mem_filter.mp hp).1).2.1.trans (spec (Finset.mem_filter.mp hq).1).2.1.symm)
  have hz (y z) : a y z ≤ cz z := by
    apply Finset.card_le_card_of_injOn pref
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (spec hp).1,(spec hp).2.2⟩
    · intro p hp q hq he
      exact pref_last_ext he ((spec hp).2.1.trans (spec hq).2.1.symm)
  have h0 (y z) (hn : ¬G.Adj y z) : a y z = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hmem,hy,hz⟩ := spec hp
    rw [← hy, ← hz] at hn
    exact hn ((pathP hmem).2 (Fin.last k)).symm
  have he : P.card = ∑ y ∈ Y, ∑ z, a y z := calc
    _ = ∑ y ∈ Y, (Py y).card := Finset.card_eq_sum_card_fiberwise (f := last) fun p hp => (hxy hp).2
    _ = _ := Finset.sum_congr rfl fun y _ => Finset.card_eq_sum_card_fiberwise (f := fun p => last (pref p))
      fun _ _ => Finset.mem_univ _
  apply core_of_weight a (fun _ => X.card*f) cz M hy hz h0 Y Finset.univ
  rw [← he]
  apply lt_of_le_of_lt _ (hbudget.trans_le hmass)
  simp only [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left htotal _)

end E571.Heavy
