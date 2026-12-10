import FormalConjecturesUtil

/-!
# The finite-interval van der Waerden guarantee

We translate the set-based AP predicate to its positive-step parametrization for
lengths greater than one. A Hales–Jewett line shows that the set of guaranteeing
interval sizes is nonempty; hence its natural-number infimum belongs to it.
-/

namespace E138

/-- The indexed, positive-step form of a monochromatic progression. -/
def StandardMono {κ : Type} {M : Set ℕ} (color : M → κ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∃ c : κ, ∀ i : Fin k,
    ∃ hi : a + i.val * d ∈ M, color ⟨a + i.val * d, hi⟩ = c

private theorem apWith_iff (s : Set ℕ) (a d k : ℕ) :
    s.IsAPOfLengthWith (k : ℕ∞) a d ↔
      ENat.card s = k ∧ s = Set.range (fun i : Fin k ↦ a + i.val * d) := by
  have terms_eq : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} =
      Set.range (fun i : Fin k ↦ a + i.val * d) := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨n, ENat.natCast_lt_natCast.mp hn⟩, by simp⟩
    · rintro ⟨⟨n, hn⟩, rfl⟩
      exact ⟨n, ENat.natCast_lt_natCast.mpr hn, by simp⟩
  rw [Set.IsAPOfLengthWith, terms_eq]

private theorem positive_step {s : Set ℕ} {a d k : ℕ} (hk : 1 < k)
    (hap : s.IsAPOfLengthWith (k : ℕ∞) a d) : 0 < d := by
  by_contra! hz
  obtain rfl : d = 0 := Nat.eq_zero_of_le_zero hz
  obtain ⟨hcard, hset⟩ := (apWith_iff ..).mp hap
  have hsub : s ⊆ {a} := by
    rw [hset]
    rintro _ ⟨i, rfl⟩
    simp
  have hle := Set.encard_mono hsub
  change s.encard = (k : ℕ∞) at hcard
  rw [hcard, Set.encard_singleton] at hle
  exact hk.not_ge (ENat.natCast_le_natCast.mp hle)

private theorem of_standard {κ : Type} [Finite κ] {M : Set ℕ} {color : M → κ} {k : ℕ} :
    StandardMono color k → ContainsMonoAPofLength color k := by
  classical
  rintro ⟨a, d, hd, c, h⟩
  let f (i : Fin k) : M := ⟨a + i.val * d, (h i).choose⟩
  refine ⟨c, Set.range f, ⟨a, d, (apWith_iff ..).mpr ?_⟩, ?_⟩
  · have himage : Subtype.val '' Set.range f = Set.range (fun i : Fin k ↦ a + i.val * d) :=
      (Set.range_comp' Subtype.val f).symm
    have hinj : Function.Injective (fun i : Fin k ↦ a + i.val * d) := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij))
    refine ⟨?_, himage⟩
    rw [himage, ← ENat.card_congr (Equiv.ofInjective _ hinj)]
    simp
  · rintro _ ⟨i, rfl⟩
    exact (h i).choose_spec

theorem contains_iff_standard {κ : Type} [Finite κ] {M : Set ℕ} (color : M → κ)
    {k : ℕ} (hk : 1 < k) : ContainsMonoAPofLength color k ↔ StandardMono color k := by
  refine ⟨?_, of_standard⟩
  rintro ⟨c, ap, ⟨a, d, hap⟩, hcolor⟩
  refine ⟨a, d, positive_step hk hap, c, fun i ↦ ?_⟩
  have hi : a + i.val * d ∈ Subtype.val '' ap := by
    rw [((apWith_iff ..).mp hap).2]
    exact ⟨i, rfl⟩
  obtain ⟨⟨x, hx⟩, hmem, he⟩ := hi
  dsimp at he
  subst x
  exact ⟨hx, hcolor _ hmem⟩

/-- One plus the sum of a word's letters sends a monochromatic Hales–Jewett line to
an ordinary progression. Its positive step is the number of variable coordinates. -/
theorem guarantee_nonempty (r k : ℕ) : ({N : ℕ | ∀ color : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength color k} : Set ℕ).Nonempty := by
  classical
  obtain ⟨ι, fint, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let N := 1 + Fintype.card ι * k
  let enc (v : ι → Fin k) : ↥(Finset.Icc 1 N) :=
    ⟨1 + ∑ i, (v i).val, Finset.mem_Icc.mpr ⟨Nat.le_add_right .., by
      apply Nat.add_le_add_left
      calc ∑ i, (v i).val ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ ↦ (v i).isLt.le
           _ = _ := by simp⟩⟩
  refine ⟨N, fun color ↦ ?_⟩
  obtain ⟨l, c, hc⟩ := hHJ (fun v ↦ color (enc v))
  let b (i : ι) : ℕ := ((l.idxFun i).map Fin.val).getD 0
  let w (i : ι) : ℕ := if l.idxFun i = none then 1 else 0
  have term (x : Fin k) (i : ι) : (l x i).val = b i + x.val * w i := by
    cases h : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, h, b, w]
  obtain ⟨j, hj⟩ := l.proper
  have hd : 0 < ∑ i, w i := calc
    0 < w j := by simp [w, hj]
    _ ≤ _ := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (w i)) (Finset.mem_univ j)
  have he (x : Fin k) : (enc (l x)).val = (1 + ∑ i, b i) + x.val * (∑ i, w i) := by
    change 1 + ∑ i, (l x i).val = _
    simp only [term, Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]
  apply of_standard
  refine ⟨1 + ∑ i, b i, ∑ i, w i, hd, c, fun x ↦ ?_⟩
  have hx : (1 + ∑ i, b i) + x.val * (∑ i, w i) ∈ Finset.Icc 1 N := by
    rw [← he x]
    exact (enc (l x)).property
  exact ⟨hx, (congrArg color (Subtype.ext (he x).symm)).trans (hc x)⟩

/-- If one binary word rules out all progressions ending at or before `L`, no
interval of size at most `L` guarantees a monochromatic progression. -/
theorem power_bound_of_word {k L : ℕ} (hk : 1 < k) (f : ℕ → Bool)
    (hf : ∀ a d : ℕ, 0 < d → a + (k - 1)*d ≤ L →
      ∀ c : Bool, ¬ ∀ i : Fin k, f (a + i.val*d) = c) :
    L < sInf {N : ℕ | ∀ color : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength color k} := by
  classical
  let T := {N : ℕ | ∀ color : Finset.Icc 1 N → Fin 2, ContainsMonoAPofLength color k}
  change L < sInf T
  by_contra! h
  obtain hw : sInf T ∈ T := Nat.sInf_mem (guarantee_nonempty 2 k)
  let e : Bool ≃ Fin 2 := finTwoEquiv.symm
  let col (x : Finset.Icc 1 (sInf T)) : Fin 2 := e (f x.val)
  obtain ⟨a, d, hd, c, hmono⟩ := (contains_iff_standard col hk).mp (hw col)
  have hend := (Finset.mem_Icc.mp (hmono ⟨k - 1, by omega⟩).choose).2
  apply hf a d hd (hend.trans h) (e.symm c)
  intro i
  apply e.injective
  rw [e.apply_symm_apply]
  exact (hmono i).choose_spec

end E138
