import Submission.LocalDefs
import Mathlib.Combinatorics.Pigeonhole

/-! A small vertex reserve simultaneously rich in a polynomial family of sets.
Use iid colors, require **every** color to hit every preassigned group, and take
the smallest color class. This avoids any tail bound for the size of the reserve. -/

open Finset
namespace Weighted184.Rough

open Classical in
private noncomputable def miss {V : Type*} [Fintype V] {q : ℕ} (S : Finset V) (a : Fin q) :=
  Fintype.piFinset (fun v => if v ∈ S then univ.erase a else univ)

open Classical in
private theorem dens_miss {V : Type*} [Fintype V] {q : ℕ} [NeZero q] (S : Finset V) (a : Fin q) :
    (miss S a).dens = (((q-1 : ℕ) : ℚ≥0) / q)^S.card := by
  classical
  have h (f : V → Finset (Fin q)) : (Fintype.piFinset f).dens = ∏ v, (f v).dens := by
    simp [Finset.dens, Finset.prod_div_distrib]
  rw [miss, h]
  have hd : ((univ : Finset (Fin q)).erase a).dens = ((q-1 : ℕ) : ℚ≥0) / q := by
    simp [Finset.dens, Finset.card_erase_of_mem]
  simp [apply_ite Finset.dens, hd, div_pow]

private theorem many_draws {k q : ℕ} (hk : 0 < k) (hq : 0 < q) :
    k * (q-1)^(k*q) ≤ q^(k*q) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk (Nat.succ_pos a)).ne'
  simp only [Nat.succ_sub_one, hb]
  calc
    k * a^(b+1) = (k*a)*a^b := by rw [pow_succ]; ac_rfl
    _ ≤ (b+1)*a^b := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left k (Nat.le_succ a)).trans_eq hb)
    _ ≤ a^(b+1)+(b+1)*a^b := Nat.le_add_left ..
    _ ≤ (a+1)^(b+1) := by
      simpa using pow_add_mul_le_add_pow (R := ℕ) (a := a) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (b+1)

open Classical in
/-- If `n ≤ k^31`, a reserve of size at most `k^29` has `k^21`
representatives in each prescribed set of size at least `k^25`. -/
theorem sample_sets {V I : Type*} [Fintype V] [Fintype I] (S : I → Finset V) {k : ℕ}
    (hk : 200 ≤ k) (hn : Fintype.card V ≤ k^31) (hI : Fintype.card I ≤ k^100) :
    ∃ U : Finset V, U.card ≤ k^29 ∧ ∀ i, k^25 ≤ (S i).card → k^21 ≤ (S i ∩ U).card := by
  classical
  let q := k^2
  let d := k^21
  let m := k*q*200
  have hk0 : 0 < k := by omega
  have hq : 0 < q := pow_pos hk0 _
  let : NeZero q := ⟨hq.ne'⟩
  let J := {i : I // k^25 ≤ (S i).card}
  let : Fintype J := Fintype.ofFinite _
  have room (i : J) : Nonempty (Fin d × Fin m ↪ S i.val) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    calc
      _ ≤ k^21 * (k*k^2*k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
      _ = k^25 := by ring
      _ ≤ _ := i.property
  let f (i : J) := (room i).some
  let B (p : J × Fin d) := univ.image (fun j : Fin m => (f p.1 (p.2,j)).val)
  have size (p : J × Fin d) : (B p).card = m := by
    apply (card_image_of_injective _ ?_).trans (card_univ.trans (Fintype.card_fin _))
    intro x y he
    exact congrArg Prod.snd ((f p.1).injective (Subtype.ext he))
  let bad := univ.biUnion fun e : (J × Fin d) × Fin q => miss (B e.1) e.2
  have count : Fintype.card ((J × Fin d) × Fin q) < k^200 := calc
    _ = Fintype.card J * d * q := by simp
    _ ≤ k^100 * k^21 * k^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun i => k^25 ≤ (S i).card))).trans hI))
    _ = k^123 := by ring
    _ < _ := Nat.pow_lt_pow_right (by omega) (by decide)
  have gap : (Fintype.card ((J × Fin d) × Fin q) : ℚ≥0) * (((q-1 : ℕ) : ℚ≥0)/q)^m < 1 := by
    have hb := Nat.pow_le_pow_left (many_draws hk0 hq) 200
    rw [mul_pow, ← pow_mul, ← pow_mul] at hb
    rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
    exact_mod_cast ((Nat.mul_lt_mul_of_pos_right count (pow_pos (by have h : 200^2 ≤ q := Nat.pow_le_pow_left hk 2; omega : 0 < q-1) m)).trans_le hb)
  have hbad : bad.dens < 1 := Finset.dens_biUnion_le.trans_lt (by simpa [dens_miss, size] using gap)
  obtain ⟨c, hc⟩ : ∃ c : V → Fin q, c ∉ bad := by
    by_contra! hh
    have he : bad = univ := eq_univ_of_forall hh
    simp [he] at hbad
  have hit (p : J × Fin d) (a : Fin q) : ∃ v ∈ B p, c v = a := by
    by_contra! hh
    apply hc (mem_biUnion.mpr ⟨(p,a), mem_univ _, Fintype.mem_piFinset.mpr ?_⟩)
    intro v
    by_cases hv : v ∈ B p <;> simp [hv, hh]
  obtain ⟨a, ha⟩ := Fintype.exists_card_fiber_le_of_card_le_mul c (n := k^29) (by
    rw [Fintype.card_fin]; exact hn.trans_eq (by dsimp [q]; ring))
  let U := univ.filter fun v => c v = a
  refine ⟨U, ha, ?_⟩
  intro i hi
  let j : J := ⟨i,hi⟩
  have get (t : Fin d) : ∃ l : Fin m, c (f j (t,l)).val = a := by
    obtain ⟨_,hv,hc⟩ := hit (j,t) a
    obtain ⟨l,_,rfl⟩ := mem_image.mp hv
    exact ⟨l,hc⟩
  choose pick hp using get
  let g (t : Fin d) : ↥(S i ∩ U) := ⟨(f j (t,pick t)).val,
    mem_inter.mpr ⟨(f j (t,pick t)).property, mem_filter.mpr ⟨mem_univ _, hp t⟩⟩⟩
  have hg : Function.Injective g := fun t l he => congrArg Prod.fst <|
    (f j).injective (Subtype.ext (show (g t).val = (g l).val from congrArg Subtype.val he))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g hg

end Weighted184.Rough
