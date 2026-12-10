import Submission.VW.Defs

/-!
# Finite covers and affine comparison tapes

For `n` affine thresholds `cᵢ - mᵢ β`, all the sets cut out by a variable
upper bound `α` have a cover of size `2(n+1)²`. Lowering `α` to the highest
satisfied threshold leaves every comparison unchanged. On that line we
count both the open and closed comparisons at the one-dimensional breakpoints.
-/

namespace VW.NameCount

/-- A finite set of at most `n` values contains all the values of `f`. -/
def Cover {X Y : Type*} (f : X → Y) (n : ℕ) : Prop :=
  ∃ S : Finset Y, S.card ≤ n ∧ ∀ x, f x ∈ S

namespace Cover

variable {X X' Y Z : Type*} {f : X → Y} {g : X → Z} {n m : ℕ}

theorem fintype (f : X → Y) [Fintype Y] : Cover f (Fintype.card Y) :=
  ⟨Finset.univ, by simp, fun _ ↦ Finset.mem_univ _⟩

theorem pull (hf : Cover f n) (u : X' → X) : Cover (fun x ↦ f (u x)) n := by
  obtain ⟨S, hn, h⟩ := hf
  exact ⟨S, hn, fun x ↦ h (u x)⟩

/-- Deterministic decoding does not increase the size of a cover; the decoder
only needs to be specified by uniqueness on the realized codes. -/
theorem factor (hf : Cover f n) (uniq : ∀ x y, f x = f y → g x = g y) : Cover g n := by
  classical
  obtain ⟨S, hS, hs⟩ := hf
  by_cases hX : Nonempty X
  · let d (b : Y) : Z := if h : ∃ x, f x = b then g h.choose else g hX.some
    refine ⟨S.image d, Finset.card_image_le.trans hS, fun x ↦ ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨f x, hs x, ?_⟩
    have H : ∃ y, f y = f x := ⟨x, rfl⟩
    simpa only [d, dif_pos H] using uniq H.choose x H.choose_spec
  · exact ⟨∅, by simp, fun x ↦ (hX ⟨x⟩).elim⟩

theorem pair (hf : Cover f n) (hg : Cover g m) : Cover (fun x ↦ (f x, g x)) (n*m) := by
  classical
  obtain ⟨S, hS, hs⟩ := hf
  obtain ⟨T, hT, ht⟩ := hg
  exact ⟨S ×ˢ T, by simpa using Nat.mul_le_mul hS hT,
    fun x ↦ Finset.mem_product.mpr ⟨hs x, ht x⟩⟩

theorem coords {h : ℕ} {F : X → Fin h → Y}
    (hc : ∀ i, Cover (fun x ↦ F x i) n) : Cover F (n^h) := by
  classical
  choose S hS hs using hc
  refine ⟨Fintype.piFinset S, ?_, fun x ↦ Fintype.mem_piFinset.mpr (fun i ↦ hs i x)⟩
  rw [Fintype.card_piFinset]
  calc
    _ ≤ ∏ _i : Fin h, n := Finset.prod_le_prod' (fun i _ ↦ hS i)
    _ = n^h := by simp

theorem card_le {S : Finset Y} (hc : Cover (fun x : S ↦ (x : Y)) n) : S.card ≤ n := by
  obtain ⟨T, hT, h⟩ := hc
  exact (Finset.card_le_card (show S ⊆ T from fun a ha ↦ h ⟨a, ha⟩)).trans hT

end Cover

section Lines

variable {I : Type*} [Fintype I]

private noncomputable def below (r : I → ℝ) (b : ℝ) : Finset I :=
  Finset.univ.filter (fun i ↦ r i ≤ b)

private noncomputable def belowStrict (r : I → ℝ) (b : ℝ) : Finset I :=
  Finset.univ.filter (fun i ↦ r i < b)

private noncomputable def rank (r : I → ℝ) (b : ℝ) : Fin (2*Fintype.card I+1) :=
  ⟨(below r b).card + (belowStrict r b).card, by
    have hl := Finset.card_le_univ (below r b)
    have hs := Finset.card_le_univ (belowStrict r b)
    omega⟩

private lemma same_below_of_le {r : I → ℝ} {a b : ℝ} (hab : a ≤ b)
    (heq : rank r a = rank r b) :
    below r a = below r b ∧ belowStrict r a = belowStrict r b := by
  have hl : below r a ⊆ below r b := fun _ h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp h).2).trans hab⟩
  have hs : belowStrict r a ⊆ belowStrict r b := fun _ h ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp h).2 hab⟩
  have hlc := Finset.card_le_card hl
  have hsc := Finset.card_le_card hs
  have he : (below r a).card + (belowStrict r a).card =
      (below r b).card + (belowStrict r b).card := congrArg Fin.val heq
  exact ⟨Finset.eq_of_subset_of_card_le hl (by omega), Finset.eq_of_subset_of_card_le hs (by omega)⟩

/-- One-dimensional affine tests, allowing mixed orientations and equality. -/
private lemma line₁ (c m : I → ℝ) :
    Cover (fun b : ℝ ↦ Finset.univ.filter (fun i ↦ c i ≤ m i * b)) (2*Fintype.card I+1) := by
  classical
  let r := fun i ↦ c i / m i
  have hc : Cover (rank r) (2*Fintype.card I+1) := by simpa using Cover.fintype (rank r)
  apply hc.factor
  intro a b h
  have hs : below r a = below r b ∧ belowStrict r a = belowStrict r b := by
    rcases le_total a b with H | H
    · exact same_below_of_le H h
    · obtain ⟨h₁,h₂⟩ := same_below_of_le H h.symm
      exact ⟨h₁.symm,h₂.symm⟩
  ext i
  have hl : r i ≤ a ↔ r i ≤ b := by simpa [below] using Finset.ext_iff.mp hs.1 i
  have hlt : r i < a ↔ r i < b := by simpa [belowStrict] using Finset.ext_iff.mp hs.2 i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy (m i) 0 with hm | hm | hm
  · have hr : a ≤ c i / m i ↔ b ≤ c i / m i := by simpa [not_lt, r] using not_congr hlt
    simpa [le_div_iff_of_neg hm, mul_comm] using hr
  · simp [hm]
  · simpa [r, div_le_iff₀ hm, mul_comm] using hl

/-- Half-open line arrangement count, valid also on every intersection of
lines. The empty mask is included separately. -/
theorem line_cover (c m : I → ℝ) :
    Cover (fun z : ℝ × ℝ ↦ Finset.univ.filter (fun i ↦ c i ≤ z.1 + m i * z.2))
      (2*(Fintype.card I+1)^2) := by
  classical
  choose S hS hs using fun i : I ↦ line₁ (fun j ↦ c j - c i) (fun j ↦ m j - m i)
  refine ⟨insert ∅ (Finset.univ.biUnion S), ?_, fun z ↦ ?_⟩
  · calc
      _ ≤ (Finset.univ.biUnion S).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ i, (S i).card) + 1 := Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ _i : I, (2*Fintype.card I+1)) + 1 := by gcongr with i; exact hS i
      _ ≤ _ := by simp; nlinarith
  · let T := Finset.univ.filter (fun i ↦ c i ≤ z.1 + m i * z.2)
    change T ∈ _
    by_cases ht : T.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T (fun j ↦ c j - m j * z.2) ht
      have hai : c i ≤ z.1 + m i * z.2 := (Finset.mem_filter.mp hi).2
      have he : T = Finset.univ.filter (fun j ↦ c j - c i ≤ (m j - m i)*z.2) := by
        ext j
        constructor
        · intro hj
          have := hmax j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
        · intro hj
          have := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he ▸ hs i z.2⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact Finset.mem_insert_self _ _

end Lines

end VW.NameCount
