import Submission.E713.TransportParents
import Submission.E713.TransportShield

/-! # Conditional loads of the shielded top supply -/
namespace E713.Pack.Transport
open SimpleGraph Finset Gadget
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K A : ℕ}

noncomputable def supply (G : SimpleGraph V) (E : Bottom G) (R A : ℕ) (pos : 0 < R) : TopSupply G where
  rel := kept G E R A
  shield := shield G E
  ends q hq := by
    obtain ⟨t,ht⟩ := card_pos.mp (good_pos pos hq)
    exact ⟨mem_insert_self ..,mem_insert_of_mem (mem_insert_self ..),(mem_filter.mp ht).2.1⟩
  buildPlus _ hq := avoid_shield (good_pos pos hq)

/-- For a fixed terminal `d`, remove the at most one pair whose opposite
terminal is `z`. For every remaining pair counted by the load, `z` must be
frequent among its successful triples. -/
theorem shield_load (win : Window G R K) {E : Bottom G} (load : E.Loaded G R K) (pos : 0 < R)
    (A : ℕ) (e : Bool) (d z : V) (hzd : z ≠ d) :
    ((kept G E R A).filter fun q => coord e q = d ∧ z ∈ shield G E q).card ≤ (60000*A*K^6+1)*R := by
  classical
  let S := (kept G E R A).filter fun q => coord e q = d ∧ z ∈ shield G E q
  let pair : V × V := if e then (z,d) else (d,z)
  let U := S.erase pair
  have inS (q : V × V) (hq : q ∈ U) : q ∈ S := (mem_erase.mp hq).2
  have fixd (q : V × V) (hq : q ∈ U) : coord e q = d := (mem_filter.mp (inS q hq)).2.1
  have ne (q : V × V) (hq : q ∈ U) : z ≠ q.1 ∧ z ≠ q.2 := by
    have he := (mem_erase.mp hq).1
    have hd := fixd q hq
    cases e
    · change q.1 = d at hd
      exact ⟨fun h => hzd (h.trans hd),fun h => he (Prod.ext hd h.symm)⟩
    · change q.2 = d at hd
      exact ⟨fun h => he (Prod.ext h.symm hd),fun h => hzd (h.trans hd)⟩
  have pt (q : V × V) (hq : q ∈ U) : R^6 ≤ (60000*A*(K*R)^4)*(users G E z q).card := by
    obtain ⟨hk,_,hz⟩ := mem_filter.mp (inS q hq)
    have lo : R^6 ≤ A*(good G E q).card := (mem_filter.mp hk).2
    have hh := (mem_insert.mp hz).resolve_left (ne q hq).1
    have freq : (good G E q).card ≤ 20000*(usingLabel G E q z).card :=
      (mem_filter.mp ((mem_insert.mp hh).resolve_left (ne q hq).2)).2
    nlinarith only [lo,Nat.mul_le_mul_left A freq,Nat.mul_le_mul_left (20000*A) (using_bound win E q z)]
  have upper : U.card*R^6 ≤ (60000*A*(K*R)^4)*(∑ q ∈ U, (users G E z q).card) := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] using sum_le_sum pt
  have bound : U.card ≤ 60000*A*K^6*R := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 6)
    nlinarith only [upper,Nat.mul_le_mul_left (60000*A*(K*R)^4) (fixed_users win load e d z U fixd)]
  have cardU : S.card-1 ≤ U.card := pred_card_le_card_erase
  change S.card ≤ _
  rw [add_mul,one_mul]; omega

end E713.Pack.Transport
