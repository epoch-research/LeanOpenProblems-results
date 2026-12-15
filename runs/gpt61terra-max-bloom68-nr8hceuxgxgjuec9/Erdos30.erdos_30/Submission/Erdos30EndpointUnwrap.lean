import Submission.Erdos30Lower

/-!
# One extra mark from a cyclic Sidon set

A single cyclic Sidon set can be unwrapped with both endpoints included.
This supplies one additional integer mark, but only at the cyclic construction's
parameter sizes; it does not prove the all-cardinality Erdős 30 estimate.
-/

namespace Erdos30Endpoint

open Erdos30Partial

/-- Two integers in the closed fundamental interval with the same residue are
    equal, except for the two endpoints. -/
lemma endpoint_cast_cases {v a b : ℕ} (_hv : 0 < v) (ha : a ≤ v) (hb : b ≤ v)
    (h : (a : ZMod v) = (b : ZMod v)) :
    a = b ∨ (a = 0 ∧ b = v) ∨ (a = v ∧ b = 0) := by
  let : NeZero v := ⟨_hv.ne'⟩
  by_cases hav : a = v
  · by_cases hbv : b = v
    · exact Or.inl (hav.trans hbv.symm)
    · have hblt : b < v := by omega
      have hzero : (b : ZMod v) = 0 := by simpa [hav] using h.symm
      have hv' := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt hblt] at hv'
      have hb0 : b = 0 := by simpa using hv'
      exact Or.inr (Or.inr ⟨hav, hb0⟩)
  · have halt : a < v := by omega
    by_cases hbv : b = v
    · have hzero : (a : ZMod v) = 0 := by simpa [hbv] using h
      have hv' := congrArg ZMod.val hzero
      rw [ZMod.val_natCast_of_lt halt] at hv'
      have ha0 : a = 0 := by simpa using hv'
      exact Or.inr (Or.inl ⟨ha0, hbv⟩)
    · have hblt : b < v := by omega
      have hv' := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at hv'
      exact Or.inl hv'

lemma endpoint_pair_uniqueness {v a b c d : ℕ} (hv : 0 < v)
    (ha : a ≤ v) (hb : b ≤ v) (hc : c ≤ v) (hd : d ≤ v)
    (hsum : a + b = c + d) (hac : (a : ZMod v) = (c : ZMod v))
    (hbd : (b : ZMod v) = (d : ZMod v)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h1 := endpoint_cast_cases hv ha hc hac
  have h2 := endpoint_cast_cases hv hb hd hbd
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> omega

/-- Integer representatives in a closed period are Sidon when their cyclic
    residue set is Sidon. This remains true when both endpoints are present. -/
theorem sidon_of_closed_period {v : ℕ} (hv : 0 < v) (A : Finset ℕ)
    (hbound : ∀ a ∈ A, a ≤ v)
    (hcyc : IsSidon ((A.image (fun a : ℕ => (a : ZMod v)) : Finset (ZMod v)) : Set (ZMod v))) :
    IsSidon (A : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  have ham : (a : ZMod v) ∈ A.image (fun x : ℕ => (x : ZMod v)) :=
    Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have hbm : (b : ZMod v) ∈ A.image (fun x : ℕ => (x : ZMod v)) :=
    Finset.mem_image.mpr ⟨b, hb, rfl⟩
  have hcm : (c : ZMod v) ∈ A.image (fun x : ℕ => (x : ZMod v)) :=
    Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have hdm : (d : ZMod v) ∈ A.image (fun x : ℕ => (x : ZMod v)) :=
    Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hm : (a : ZMod v) + (b : ZMod v) = (c : ZMod v) + (d : ZMod v) := by
    simpa only [Nat.cast_add] using congrArg (fun t : ℕ => (t : ZMod v)) hsum
  rcases hcyc _ ham _ hcm _ hbm _ hdm hm with h | h
  · exact endpoint_pair_uniqueness hv (hbound a ha) (hbound b hb) (hbound c hc)
      (hbound d hd) hsum h.1 h.2
  · have hh := endpoint_pair_uniqueness hv (hbound a ha) (hbound b hb)
        (hbound d hd) (hbound c hc) (by omega) h.1 h.2
    rcases hh with hh | hh
    · exact Or.inr hh
    · exact Or.inl hh

/-- Representatives of a cyclic set, together with the other copy of zero. -/
noncomputable def endpointUnwrap {v : ℕ} (D : Finset (ZMod v)) : Finset ℕ :=
  insert v (D.image ZMod.val)

lemma endpointUnwrap_bound {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v)) :
    ∀ a ∈ endpointUnwrap D, a ≤ v := by
  let : NeZero v := ⟨hv.ne'⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | ha
  · exact le_rfl
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact le_of_lt (ZMod.val_lt x)

lemma endpointUnwrap_mod_image {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v)) (hzero : 0 ∈ D) :
    (endpointUnwrap D).image (fun a : ℕ => (a : ZMod v)) = D := by
  let : NeZero v := ⟨hv.ne'⟩
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha, hcast⟩ := Finset.mem_image.mp hx
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp only [ZMod.natCast_self] at hcast
      simpa [← hcast] using hzero
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      rw [ZMod.natCast_zmod_val] at hcast
      simpa [← hcast] using hz
  · intro hx
    refine Finset.mem_image.mpr ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma endpointUnwrap_card {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v)) :
    (endpointUnwrap D).card = D.card + 1 := by
  let : NeZero v := ⟨hv.ne'⟩
  have hn : v ∉ D.image ZMod.val := by
    intro h
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp h
    have hlt := ZMod.val_lt x
    omega
  rw [endpointUnwrap, Finset.card_insert_of_notMem hn,
    Finset.card_image_of_injective _ (ZMod.val_injective v)]

/-- The endpoint-duplicated cyclic ruler is still an integer Sidon set. -/
theorem endpointUnwrap_sidon {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hzero : 0 ∈ D) (hs : IsSidon (D : Set (ZMod v))) :
    IsSidon (endpointUnwrap D : Set ℕ) := by
  apply sidon_of_closed_period hv (endpointUnwrap D) (endpointUnwrap_bound hv D)
  rw [endpointUnwrap_mod_image hv D hzero]
  exact hs

/-- Translate a natural-number Sidon set by one. -/
lemma translate_one_sidon (A : Finset ℕ) (hs : IsSidon (A : Set ℕ)) :
    IsSidon ((A.image (fun x : ℕ => x + 1) : Finset ℕ) : Set ℕ) := by
  intro a ha c hc b hb d hd hsum
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  have hs' : a' + b' = c' + d' := by omega
  rcases hs a' ha' c' hc' b' hb' d' hd' hs' with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

/-- If the cyclic set contains zero, its doubled endpoint gives one extra
    mark in an interval of `v + 1` positions. -/
theorem endpoint_lower_zero {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hzero : 0 ∈ D) (hs : IsSidon (D : Set (ZMod v))) :
    D.card + 1 ≤ htest (v + 1) := by
  let A := endpointUnwrap D
  let B : Finset ℕ := A.image (fun x : ℕ => x + 1)
  have hb : B ⊆ Finset.Icc 1 (v + 1) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    have hle := endpointUnwrap_bound hv D a ha
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsid : IsSidon (B : Set ℕ) := translate_one_sidon A (endpointUnwrap_sidon hv D hzero hs)
  have hc : B.card = D.card + 1 := by
    change (A.image (fun x : ℕ => x + 1)).card = D.card + 1
    rw [Finset.card_image_of_injective _ (by intro x y h; dsimp only at h; omega)]
    exact endpointUnwrap_card hv D
  have hl := sidon_card_le_max hb hsid
  rw [hc] at hl
  exact hl

/-- Translating a cyclic Sidon set preserves its Sidon property. -/
lemma shift_sidon {v : ℕ} (D : Finset (ZMod v)) (s : ZMod v)
    (hs : IsSidon (D : Set (ZMod v))) :
    IsSidon ((D.image (fun a => a - s) : Finset (ZMod v)) : Set (ZMod v)) := by
  intro a ha c hc b hb d hd hsum
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hd
  have heq : a' + b' = c' + d' := by
    have h := congrArg (fun x : ZMod v => x + (s + s)) hsum
    calc
      a' + b' = (a' - s + (b' - s)) + (s + s) := by abel
      _ = (c' - s + (d' - s)) + (s + s) := h
      _ = c' + d' := by abel
  rcases hs a' ha' c' hc' b' hb' d' hd' heq with hh | hh
  · left; simp [hh.1, hh.2]
  · right; simp [hh.1, hh.2]

/-- Every nonempty cyclic Sidon set yields one extra ordinary mark. -/
theorem cyclic_sidon_endpoint_lower {v : ℕ} (hv : 0 < v) (D : Finset (ZMod v))
    (hne : D.Nonempty) (hs : IsSidon (D : Set (ZMod v))) :
    D.card + 1 ≤ htest (v + 1) := by
  obtain ⟨s, hsD⟩ := hne
  let D' := D.image (fun a => a - s)
  have hz : (0 : ZMod v) ∈ D' := by
    exact Finset.mem_image.mpr ⟨s, hsD, sub_self s⟩
  have hc : D'.card = D.card := by
    apply Finset.card_image_of_injective
    intro a b h
    dsimp only at h
    have h' := congrArg (fun x : ZMod v => x + s) h
    simpa only [sub_add_cancel] using h'
  have h := endpoint_lower_zero hv D' hz (shift_sidon D s hs)
  rw [hc] at h
  exact h

/-- Specialization to the Ruzsa construction: `p` marks in `p²-p+1`
    positions for each prime `p`. -/
theorem ruzsa_endpoint_lower {p : ℕ} (hp : p.Prime) :
    p ≤ htest (p ^ 2 - p + 1) := by
  have hm : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hc : (p - 1).Coprime p := by
    apply (Nat.coprime_self_sub_left (by omega : 1 ≤ p)).mpr
    exact Nat.coprime_one_left p
  obtain ⟨g, hg⟩ := exists_mod_prime_generator hp
  let D := ruzsaModSet (p - 1) p hc g
  have hcard : D.card = p - 1 := ruzsaModSet_card hm hc hp g hg
  have hne : D.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hm)
  have hsid : IsSidon (D : Set (ZMod ((p - 1) * p))) := ruzsaModSet_sidon hc hp g hg
  have h := cyclic_sidon_endpoint_lower (Nat.mul_pos hm hp.pos) D hne hsid
  rw [hcard] at h
  have hperiod : (p - 1) * p = p ^ 2 - p := by simp [Nat.sub_mul, pow_two]
  rw [hperiod] at h
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel (by omega)
  simpa only [hp'] using h

#print axioms cyclic_sidon_endpoint_lower
#print axioms ruzsa_endpoint_lower

end Erdos30Endpoint
