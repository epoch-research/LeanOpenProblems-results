import FormalConjecturesUtil

/-! # Counting coarse integer-orbit label templates

A word of the form `⌊A + t * β⌋ mod S` on `0 ≤ t < k` has a short descriptor:
the index `j` minimizing the fractional part, the residue of `⌊A + j * β⌋`, and a
single integer tag recording the order type of the slope.  Once `j` is chosen,
`⌊A + t * β⌋ = ⌊A + j * β⌋ + ⌊(t - j) * β⌋`.  The last floor, for signed `t-j`,
is determined by the floors and ceilings of `r * β` on nonnegative indices. All
of these are monotone in `β`, so their sum tags the whole profile. -/

namespace Erdos138.OrbitTemplates

private noncomputable def tag (k : ℕ) (b : ℝ) : ℤ :=
  ∑ t : Fin k, (⌊((t:ℕ):ℝ)*b⌋ + ⌈((t:ℕ):ℝ)*b⌉)

private theorem tag_bounds {k S : ℕ} {b : ℝ} (hb0 : 0 ≤ b) (hbS : b ≤ S) :
    0 ≤ tag k b ∧ tag k b ≤ (2*k*k*S:ℕ) := by
  have hbound (v : Fin k) : ((v:ℕ):ℝ)*b ≤ ((k*S:ℕ):ℝ) := by
    simpa only [Nat.cast_mul] using mul_le_mul (show ((v:ℕ):ℝ) ≤ k by exact_mod_cast v.isLt.le) hbS hb0 (by positivity)
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have hi0 : 0 ≤ ((i:ℕ):ℝ)*b := by positivity
    exact add_nonneg (Int.floor_nonneg.mpr hi0) (Int.ceil_nonneg hi0)
  · unfold tag
    calc
      _ ≤ ∑ _i : Fin k, (((k*S:ℕ):ℤ) + ((k*S:ℕ):ℤ)) := by
        apply Finset.sum_le_sum
        intro i _
        have f := Int.floor_mono (hbound i)
        have c := Int.ceil_mono (hbound i)
        exact add_le_add (by simpa only [Int.floor_natCast] using f) (by simpa only [Int.ceil_natCast] using c)
      _ = ((2*k*k*S:ℕ):ℤ) := by simp; ring

private theorem tag_same_ordered {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (heq : tag k a = tag k b) (t : Fin k) :
    ⌊((t:ℕ):ℝ)*a⌋ = ⌊((t:ℕ):ℝ)*b⌋ ∧ ⌈((t:ℕ):ℝ)*a⌉ = ⌈((t:ℕ):ℝ)*b⌉ := by
  have hv (r:Fin k) : ((r:ℕ):ℝ)*a ≤ ((r:ℕ):ℝ)*b := mul_le_mul_of_nonneg_left hab (by positivity)
  have h0 (r:Fin k) : ⌊((r:ℕ):ℝ)*a⌋ ≤ ⌊((r:ℕ):ℝ)*b⌋ := Int.floor_mono (hv r)
  have h1 (r:Fin k) : ⌈((r:ℕ):ℝ)*a⌉ ≤ ⌈((r:ℕ):ℝ)*b⌉ := Int.ceil_mono (hv r)
  have hs : ⌊((t:ℕ):ℝ)*a⌋ + ⌈((t:ℕ):ℝ)*a⌉ = ⌊((t:ℕ):ℝ)*b⌋ + ⌈((t:ℕ):ℝ)*b⌉ := by
    apply le_antisymm (add_le_add (h0 t) (h1 t))
    by_contra! h
    exact (ne_of_lt (Finset.sum_lt_sum
      (s:=Finset.univ) (fun i _ => add_le_add (h0 i) (h1 i)) ⟨t, Finset.mem_univ _, h⟩)) heq
  have := h0 t; have := h1 t; omega

private theorem tag_same {k : ℕ} {a b : ℝ} (heq : tag k a = tag k b) (t : Fin k) :
    ⌊((t:ℕ):ℝ)*a⌋ = ⌊((t:ℕ):ℝ)*b⌋ ∧ ⌈((t:ℕ):ℝ)*a⌉ = ⌈((t:ℕ):ℝ)*b⌉ := by
  rcases le_total a b with h|h
  · exact tag_same_ordered h heq t
  · have hh := tag_same_ordered h heq.symm t
    exact ⟨hh.1.symm, hh.2.symm⟩

private theorem tag_diff {k : ℕ} {a b : ℝ} (heq : tag k a = tag k b) (i j : Fin k) :
    ⌊(((i:ℕ):ℝ)-((j:ℕ):ℝ))*a⌋ = ⌊(((i:ℕ):ℝ)-((j:ℕ):ℝ))*b⌋ := by
  by_cases h:(j:ℕ) ≤ i
  · let r : Fin k := ⟨(i:ℕ)-j, by have := i.isLt; omega⟩
    simpa only [r, Nat.cast_sub h] using (tag_same heq r).1
  · have h' : (i:ℕ) ≤ j := by omega
    let r : Fin k := ⟨(j:ℕ)-i, by have := j.isLt; omega⟩
    have hh : ⌈(((j:ℕ):ℝ)-((i:ℕ):ℝ))*a⌉ = ⌈(((j:ℕ):ℝ)-((i:ℕ):ℝ))*b⌉ := by
      simpa only [r, Nat.cast_sub h'] using (tag_same heq r).2
    rw [← neg_sub ((j:ℕ):ℝ) ((i:ℕ):ℝ), neg_mul, Int.floor_neg, neg_mul, Int.floor_neg, hh]

private theorem pin_intercept {k : ℕ} (hk : 0<k) (A b : ℝ) : ∃ j : Fin k, ∀ t : Fin k,
    ⌊A+((t:ℕ):ℝ)*b⌋=⌊A+((j:ℕ):ℝ)*b⌋+⌊(((t:ℕ):ℝ)-((j:ℕ):ℝ))*b⌋ := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k))
    (fun t => ((⌊A+((t:ℕ):ℝ)*b⌋:ℤ):ℝ) - ((t:ℕ):ℝ)*b) Finset.univ_nonempty
  refine ⟨j, fun t => ?_⟩
  have hlt := Int.lt_floor_add_one (A+((t:ℕ):ℝ)*b)
  have hj := Int.floor_le (A+((j:ℕ):ℝ)*b)
  have hle := hmax t (Finset.mem_univ t)
  have hh : ⌊(((t:ℕ):ℝ)-((j:ℕ):ℝ))*b⌋=⌊A+((t:ℕ):ℝ)*b⌋-⌊A+((j:ℕ):ℝ)*b⌋ := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  omega

end Erdos138.OrbitTemplates

namespace Erdos138.OrbitTemplates

private noncomputable def representative (k : ℕ) (v : ℤ) : ℝ := by
  classical
  exact if h : ∃ b : ℝ, tag k b = v then h.choose else 0

private theorem rep_spec (k : ℕ) (b : ℝ) : tag k (representative k (tag k b)) = tag k b := by
  have h : ∃ b' : ℝ, tag k b' = tag k b := ⟨b,rfl⟩
  simpa only [representative, dif_pos h] using h.choose_spec

/-- A single-place sawtooth word on `k` terms, with any real intercept and slope, reduced mod `S`. -/
noncomputable def sawWord (k S : ℕ) (A B : ℝ) : Fin k → ℕ :=
  fun t => (⌊A + ((t:ℕ):ℝ)*B⌋ % (S:ℤ)).toNat

private theorem reduce_saw {k S : ℕ} (hs : 0 < S) (A B : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ S ∧ sawWord k S A B = sawWord k S A b := by
  let n := ⌊B/(S:ℝ)⌋
  let b := B - S*(n:ℝ)
  have hs' : (0:ℝ) < S := by exact_mod_cast hs
  have hlow := (le_div_iff₀ hs').mp (Int.floor_le (B/(S:ℝ)))
  have hhi := (div_lt_iff₀ hs').mp (Int.lt_floor_add_one (B/(S:ℝ)))
  refine ⟨b, ?_, ?_, ?_⟩
  · dsimp [b,n]; linarith
  · dsimp [b,n]; linarith
  funext t
  have he : A + ((t:ℕ):ℝ)*B = A + ((t:ℕ):ℝ)*b + (((((t:ℕ):ℤ)*n)*(S:ℤ):ℤ):ℝ) := by
    dsimp only [b]; push_cast; ring
  unfold sawWord
  simp only [he, Int.floor_add_intCast, Int.add_mul_emod_self_right]

private abbrev Code (k S : ℕ) := Fin k × Fin S × Fin (2*k*k*S+1)

private noncomputable def decode {k S : ℕ} (c : Code k S) (t : Fin k) : ℕ :=
  ((((c.2.1:ℕ):ℤ) + ⌊(((t:ℕ):ℝ)-((c.1:ℕ):ℝ))*representative k ((c.2.2:ℕ):ℤ)⌋) % (S:ℤ)).toNat

/-- At most `k S (2 k² S + 1)` different sawtooth words are possible. -/
theorem saw_templates (k S : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ W : Finset (Fin k → ℕ), W.card ≤ k*S*(2*k*k*S+1) ∧
      ∀ A B : ℝ, sawWord k S A B ∈ W := by
  classical
  refine ⟨Finset.univ.image (@decode k S), ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp [Code, mul_assoc])
  intro A B
  obtain ⟨b,hb0,hbS,hwb⟩ := reduce_saw (k:=k) hs A B
  rw [hwb]
  obtain ⟨j, hj⟩ := pin_intercept hk A b
  let u := ⌊A+((j:ℕ):ℝ)*b⌋%(S:ℤ)
  have hs' : 0 < (S:ℤ) := by exact_mod_cast hs
  have hu0 : 0 ≤ u := Int.emod_nonneg _ hs'.ne'
  have hus : u < (S:ℤ) := Int.emod_lt_of_pos _ hs'
  let v := tag k b
  have hv := tag_bounds (k:=k) hb0 hbS
  change 0 ≤ v ∧ v ≤ (2*k*k*S:ℕ) at hv
  let c : Code k S := (j,⟨u.toNat,by omega⟩,⟨v.toNat,by omega⟩)
  refine Finset.mem_image.mpr ⟨c, Finset.mem_univ _, ?_⟩
  funext t
  dsimp only [decode,c,sawWord]
  rw [Int.toNat_of_nonneg hu0, Int.toNat_of_nonneg hv.1]
  rw [tag_diff (a:=representative k v) (b:=b) (rep_spec k b) t j]
  dsimp [u]
  rw [Int.emod_add_emod, hj t]

/-- The joint trajectories of `m` places belong to a common fixed menu. -/
theorem real_vector_templates (k S m : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ W : Finset (Fin k → Fin m → ℕ), W.card ≤ (k*S*(2*k*k*S+1))^m ∧
      ∀ (A B : Fin m → ℝ), (fun (t:Fin k) (i:Fin m) => sawWord k S (A i) (B i) t) ∈ W := by
  classical
  obtain ⟨W,hW,hAll⟩ := saw_templates k S hk hs
  refine ⟨(Fintype.piFinset (fun _ : Fin m => W)).image (fun fs (t:Fin k) (i:Fin m) => fs i t),
    Finset.card_image_le.trans ?_, ?_⟩
  · simpa using (Nat.pow_le_pow_left hW m)
  · intro A B
    exact Finset.mem_image.mpr ⟨fun i => sawWord k S (A i) (B i),
      Fintype.mem_piFinset.mpr (fun i => hAll _ _), rfl⟩

/-- Integer quotient form.  All divisors `Q i`, starts, and steps may vary. -/
theorem quotient_templates (k S m : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ W : Finset (Fin k → Fin m → ℕ), W.card ≤ (k*S*(2*k*k*S+1))^m ∧
      ∀ (a d : ℕ) (Q : Fin m → ℕ), (fun (t:Fin k) (i:Fin m) => (a + (t:ℕ)*d) / (Q i) % S) ∈ W := by
  obtain ⟨W,hW,hT⟩ := real_vector_templates k S m hk hs
  refine ⟨W,hW,fun a d Q => ?_⟩
  convert hT (fun i => (a:ℝ)/Q i) (fun i => (d:ℝ)/Q i) using 1
  ext t i
  unfold sawWord
  rw [← mul_div_assoc, ← add_div]
  rw [← Nat.cast_mul, ← Nat.cast_add, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv,
    ← Int.natCast_emod]
  rfl

end Erdos138.OrbitTemplates

namespace Erdos138.OrbitTemplates

/-- Finite-alphabet integer quotient templates, directly usable in row counting. -/
theorem finite_quotient_templates (k S m : ℕ) (hk : 0 < k) (hs : 0 < S) :
    ∃ W : Finset (Fin k → Fin m → Fin S), W.card ≤ (k*S*(2*k*k*S+1))^m ∧
      ∀ (a d : ℕ) (Q : Fin m → ℕ),
        (fun (t : Fin k) (i : Fin m) => (⟨(a + (t:ℕ)*d) / Q i % S, Nat.mod_lt _ hs⟩ : Fin S)) ∈ W := by
  classical
  obtain ⟨W, hW, hT⟩ := quotient_templates k S m hk hs
  let lift (w : Fin k → Fin m → ℕ) (t : Fin k) (i : Fin m) : Fin S := ⟨w t i % S, Nat.mod_lt _ hs⟩
  refine ⟨W.image lift, Finset.card_image_le.trans hW, ?_⟩
  intro a d Q
  refine Finset.mem_image.mpr ⟨_, hT a d Q, ?_⟩
  funext t i
  exact Fin.ext (Nat.mod_mod _ _)

end Erdos138.OrbitTemplates
