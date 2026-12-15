import Submission.Anchors

/-! # Removing a bounded mismatch between two families of digital sets

Here the numbers on the two sides have long blocks of zero *trailing* digits.
No relation between the size of the numbers and the size of the blocks is required.
The bound on the mismatch, in contrast, must be uniform.
-/

namespace Erdos376

/-- Low words supported on positions `k` and higher, in all the indicated bases. -/
def High (P : Set ℕ) (k x : ℕ) : Prop :=
  ∀ p ∈ P, 1 < p ∧ Low p x ∧ p ^ k ∣ x

theorem High.weaken {P : Set ℕ} {k j x : ℕ} (h : High P k x) (e : j ≤ k) :
    High P j x := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := h p hp
  exact ⟨ha,hb,dvd_trans (Nat.pow_dvd_pow p e) hc⟩

theorem High.append {P : Set ℕ} {k j x y : ℕ} (hx : High P k x) (hy : High P j y)
    (h : k ≤ j) (b : x ≤ j) : High P k (x+y) := by
  intro p hp
  obtain ⟨ha,hb,hc⟩ := hx p hp
  obtain ⟨_,hy',hd⟩ := hy p hp
  refine ⟨ha,?_,dvd_add hc ((hy.weaken h) p hp).2.2⟩
  obtain ⟨c,rfl⟩ := hd
  have hcl : Low p c := by
    intro i
    have := hy' (j+i)
    rwa [pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (by positivity)] at this
  exact low_append (by omega) hcl hb (lt_of_le_of_lt b (Nat.lt_pow_self ha))

private theorem cofinal_color {α : Type} [Finite α] (f : ℕ → α) :
    ∃ a, ∀ N : ℕ, ∃ n > N, f n = a := by
  obtain ⟨a,ha⟩ := Finite.exists_infinite_fiber f
  have h : (f ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha
  refine ⟨a,fun N => ?_⟩
  obtain ⟨n,hn,hn'⟩ := Set.infinite_iff_exists_gt.mp h N
  exact ⟨n,hn',hn⟩

/-- A fixed offset attainable with arbitrarily long zero guards. -/
def Row (P Q : Set ℕ) (d : ℕ) : Prop := ∀ k : ℕ, ∃ x > k,
  High P k x ∧ High Q k (x+d)

theorem Row.repeat {P Q : Set ℕ} {d : ℕ} (h : Row P Q d) (a : ℕ) :
    Row P Q ((a+1)*d) := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    intro k
    obtain ⟨x,hx,hp,hq⟩ := ih k
    obtain ⟨y,hy,hp',hq'⟩ := h (x+(a+1)*d)
    refine ⟨x+y, by omega, hp.append hp' (by omega) (by omega),?_⟩
    rw [show x+y+(a+1+1)*d = x+(a+1)*d+(y+d) by ring]
    exact hq.append hq' (by omega) (by omega)

/-- Pick two different occurrences in the same residue class. Crossing their
smaller and larger entries produces an offset of the opposite sign, divisible
by the original offset. Append sufficiently many fresh blocks to cancel it. -/
theorem Row.cancel {P Q : Set ℕ} {d : ℕ} (h : Row P Q d) (k : ℕ) :
    ∃ z > k, High P k z ∧ High Q k z := by
  by_cases hd : d = 0
  · subst d
    simpa using h k
  choose x hx hp hq using fun j => h j
  obtain ⟨r,hr⟩ := cofinal_color (fun i => (⟨x i % d, Nat.mod_lt _ (by omega)⟩ : Fin d))
  obtain ⟨i,hi,e⟩ := hr k
  obtain ⟨j,hj,e'⟩ := hr (x i+d)
  have hi' := hx i
  have hj' := hx j
  have hm : x i ≡ x j [MOD d] := congrArg Fin.val (e.trans e'.symm)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' (by omega : x i ≤ x j)).mp hm
  have ht' : x j = x i + t*d := by rw [mul_comm]; omega
  have ht2 : 2 ≤ t := by
    by_contra! h'
    have := Nat.mul_le_mul_right d (show t ≤ 1 by omega)
    omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ht2
  obtain ⟨u,hu,hpu,hqu⟩ := h.repeat a (x j)
  have eq : x j + u = x i + d + (u + (a+1)*d) := by rw [ht',ha]; ring
  refine ⟨x j+u,by omega,((hp j).weaken (by omega)).append hpu (by omega) le_rfl,?_⟩
  rw [eq]
  exact ((hq i).weaken (by omega)).append hqu (by omega) (by omega)

/-- The guard length may tend to infinity arbitrarily slowly. -/
def NearRows (P Q : Set ℕ) : Prop := ∃ C : ℕ, ∀ k : ℕ, ∃ x > k, ∃ y > k,
  High P k x ∧ High Q k y ∧ x ≤ y + C ∧ y ≤ x + C

theorem NearRows.fixed {P Q : Set ℕ} (h : NearRows P Q) :
    ∃ d : ℕ, Row P Q d ∨ Row Q P d := by
  obtain ⟨C,h⟩ := h
  choose x hx y hy hp hq hxy hyx using h
  let f (i : ℕ) : Fin (C+1) × Fin (C+1) :=
    (⟨y i-x i, by have := hyx i; omega⟩,⟨x i-y i, by have := hxy i; omega⟩)
  obtain ⟨r,hr⟩ := cofinal_color f
  have he (i : ℕ) (hi : f i = r) : y i-x i = r.1.val ∧ x i-y i = r.2.val :=
    ⟨congrArg (fun u => u.1.val) hi,congrArg (fun u => u.2.val) hi⟩
  by_cases h0 : r.2.val = 0
  · refine ⟨r.1.val,Or.inl ?_⟩
    intro k
    obtain ⟨i,hi,ei⟩ := hr k
    have := he i ei
    exact ⟨x i,hi.trans (hx i),(hp i).weaken hi.le,
      by rw [show x i+r.1.val = y i by omega]; exact (hq i).weaken hi.le⟩
  · refine ⟨r.2.val,Or.inr ?_⟩
    intro k
    obtain ⟨i,hi,ei⟩ := hr k
    have := he i ei
    exact ⟨y i,hi.trans (hy i),(hq i).weaken hi.le,
      by rw [show y i+r.2.val = x i by omega]; exact (hp i).weaken hi.le⟩

theorem nearRows_iff {P Q : Set ℕ} :
    NearRows P Q ↔ ∀ k : ℕ, ∃ z > k, High P k z ∧ High Q k z := by
  constructor
  · intro h k
    obtain ⟨d,h'|h'⟩ := h.fixed
    · exact h'.cancel k
    obtain ⟨z,hz,hq,hp⟩ := h'.cancel k
    exact ⟨z,hz,hp,hq⟩
  · intro h
    refine ⟨0,fun k => ?_⟩
    obtain ⟨z,hz,hp,hq⟩ := h k
    exact ⟨z,hz,z,hz,hp,hq,le_rfl,le_rfl⟩

/-- For Erdős 376 it would suffice to obtain a bounded discrepancy between a
3–5 witness and a 7-witness, with both supported above arbitrary digit cuts. -/
theorem infinite_of_guarded_pair (h : NearRows {3,5} {7}) :
    {n : ℕ | n.centralBinom.Coprime 105}.Infinite := by
  apply infinite_iff_low.mpr
  intro k
  obtain ⟨z,hz,hp,hq⟩ := nearRows_iff.mp h k
  exact ⟨z,hz,(hp 3 (by simp)).2.1,(hp 5 (by simp)).2.1,(hq 7 (by simp)).2.1⟩

end Erdos376
