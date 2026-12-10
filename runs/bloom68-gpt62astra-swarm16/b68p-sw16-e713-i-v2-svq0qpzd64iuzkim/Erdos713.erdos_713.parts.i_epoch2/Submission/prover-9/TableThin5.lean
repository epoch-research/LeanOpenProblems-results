import FormalConjecturesUtil

/-!
# Thinning a partially Latin family of permutations

Keep row labels with at most `d/1000` holes. On these labels the row map is injective:
two different rows disagree in every column in which both are occupied. For the second
thinning, discard rows with square error above `d/500` or with more than `d/2000` products
whose selected label is farther than `d/500`. All three tests use exact integer comparisons.

`Plane713.TableThin.thin` certifies the two explicit images `familyA` and `familyB`;
`Plane713.TableThin.exists_thin` gives the same bounds in existential form.
-/

namespace Plane713.TableThin
open Finset
open scoped BigOperators Classical

/-- Error tolerance in the output. -/
noncomputable abbrev t : ℝ := 1 / 500

/-- Allowed fraction of errors in each input budget. -/
noncomputable abbrev δ : ℝ := 1 / 1000000000000

theorem t_pos : 0 < t := by norm_num [t]
theorem t_le : t ≤ 1 / 256 := by norm_num [t]

variable {d : ℕ}

/-- Labels whose cost is strictly above `d/k` (without division or rounding). -/
def heavy (k : ℕ) (w : Fin d → ℕ) : Finset (Fin d) :=
  univ.filter fun a ↦ d < k * w a

private theorem notMem_heavy {k : ℕ} {w : Fin d → ℕ} {a : Fin d} :
    a ∉ heavy k w ↔ k * w a ≤ d := by simp [heavy]

/-- The total cost pays for `d` units for each heavy label. -/
private theorem heavy_mass (k : ℕ) (w : Fin d → ℕ) :
    #(heavy k w) * d ≤ k * ∑ a, w a := by
  calc
    _ = ∑ _a ∈ heavy k w, d := by simp
    _ ≤ ∑ a ∈ heavy k w, k * w a := sum_le_sum fun _ ha ↦ (mem_filter.mp ha).2.le
    _ ≤ ∑ a, k * w a := sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = _ := (mul_sum ..).symm

/-- Finite Markov inequality with the factor `d` canceled. -/
private theorem few_heavy (hd : 0 < d) {K k : ℕ} {w : Fin d → ℕ}
    (h : K * k * (∑ a, w a) ≤ d ^ 2) : K * #(heavy k w) ≤ d := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    K * #(heavy k w) * d = K * (#(heavy k w) * d) := Nat.mul_assoc ..
    _ ≤ K * (k * ∑ a, w a) := Nat.mul_le_mul_left _ (heavy_mass k w)
    _ ≤ d * d := by simpa only [Nat.mul_assoc, pow_two] using h

/-- Apply the same counting inequality first to partners, then to rows. -/
private theorem few_heavy_rows (hd : 0 < d) {K l k : ℕ} {w : Fin d → Fin d → ℕ}
    (h : K * l * k * (∑ a, ∑ b, w a b) ≤ d ^ 3) :
    K * #(heavy l fun a ↦ #(heavy k (w a))) ≤ d := by
  apply few_heavy hd
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    K * l * (∑ a, #(heavy k (w a))) * d = (K * l) * ∑ a, #(heavy k (w a)) * d := by
      rw [← sum_mul, Nat.mul_assoc]
    _ ≤ (K * l) * ∑ a, k * ∑ b, w a b :=
      Nat.mul_le_mul_left _ (sum_le_sum fun a _ ↦ heavy_mass k (w a))
    _ ≤ d ^ 2 * d := by simpa only [← mul_sum, ← Nat.mul_assoc, pow_succ d 2] using h

/-- Spend a (possibly smaller) integer multiple of an input budget. -/
private theorem spend {e n k : ℕ} (h : (n : ℝ) ≤ δ * (d : ℝ)^e)
    (hk : k ≤ 1000000000000) : k * n ≤ d^e := by
  have h' : (1000000000000 : ℝ) * n ≤ (d : ℝ)^e := by
    dsimp [δ] at h
    linarith only [h]
  exact (Nat.mul_le_mul_right n hk).trans (by exact_mod_cast h')

private theorem large_real {n m : ℕ} (h : 499 * n ≤ 500 * m) :
    (1 - t) * (n : ℝ) ≤ m := by
  have h' : (499 : ℝ) * n ≤ 500 * m := by exact_mod_cast h
  dsimp [t]; linarith only [h']

private theorem close_real {n m : ℕ} (h : 500 * m ≤ n) :
    (m : ℝ) ≤ t * n := by
  have h' : (500 : ℝ) * m ≤ n := by exact_mod_cast h
  dsimp [t]; linarith only [h']

/-- The unoccupied columns in row `a`. -/
def rowHoles (S : Finset (Fin d × Fin d)) (a : Fin d) : Finset (Fin d) :=
  univ.filter fun x ↦ (a,x) ∉ S

private theorem sum_rowHoles (S : Finset (Fin d × Fin d)) :
    (∑ a, #(rowHoles S a)) = #(Sᶜ) := by
  calc
    _ = ∑ ax : Fin d × Fin d, if ax ∉ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]; simp only [rowHoles, sum_boole, Nat.cast_id]
    _ = _ := by
      simp only [sum_boole, Nat.cast_id]; congr 1; ext; simp

/-- The labels with at most `d/1000` holes. -/
def rowsA (S : Finset (Fin d × Fin d)) : Finset (Fin d) :=
  (heavy 1000 fun a ↦ #(rowHoles S a))ᶜ

variable (F : Fin d → Equiv.Perm (Fin d)) (S : Finset (Fin d × Fin d))
  (τ : Fin d → Equiv.Perm (Fin d))

/-- On distinct labels any agreement is accounted for by a hole in at least one row. -/
private theorem distance_add_holes
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b)
    {a b : Fin d} (hab : a ≠ b) :
    d ≤ hammingDist (F a).toFun (F b).toFun + #(rowHoles S a) + #(rowHoles S b) := by
  let E := univ.filter fun x ↦ F a x ≠ F b x
  have hs : univ ⊆ E ∪ (rowHoles S a ∪ rowHoles S b) := by
    intro x _
    by_cases ha : (a,x) ∈ S
    · by_cases hb : (b,x) ∈ S
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, fun he ↦ hab (hLatin ha hb he)⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hb⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha⟩))
  have hc := card_le_card hs
  simp only [card_univ, Fintype.card_fin] at hc
  change d ≤ #E + _ + _
  have hu := card_union_le E (rowHoles S a ∪ rowHoles S b)
  have hh := card_union_le (rowHoles S a) (rowHoles S b)
  omega

private theorem row_sep
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b)
    {a b : Fin d} (ha : a ∈ rowsA S) (hb : b ∈ rowsA S) (hab : a ≠ b) :
    499 * d ≤ 500 * hammingDist (F a).toFun (F b).toFun := by
  have h₁ := notMem_heavy.mp (mem_compl.mp ha)
  have h₂ := notMem_heavy.mp (mem_compl.mp hb)
  have h₃ := distance_add_holes F S hLatin hab
  omega

private theorem rowsA_injOn (hd : 0 < d)
    (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b) :
    Set.InjOn F ↑(rowsA S) := by
  intro a ha b hb he
  by_contra hab
  have h := row_sep F S hLatin ha hb hab
  rw [he, hammingDist_self] at h
  omega

/-- The selected product loss, measured by the number of disagreeing inputs. -/
abbrev productLoss (a b : Fin d) : ℕ :=
  hammingDist (F a * F b).toFun (F (τ a b)).toFun

/-- The `b` for which the selected label misses the requested Hamming tolerance. -/
def badProducts (a : Fin d) : Finset (Fin d) := heavy 500 (productLoss F τ a)

/-- Further remove rows with excessive square error or too many bad products. -/
def rowsB : Finset (Fin d) := rowsA S \
  (heavy 500 (fun a ↦ hammingDist (F a * F a).toFun (1 : Equiv.Perm (Fin d)).toFun) ∪
   heavy 2000 (fun a ↦ #(badProducts F τ a)))

/-- Permutations represented by rows with few holes. -/
noncomputable def familyA : Finset (Equiv.Perm (Fin d)) := (rowsA S).image F

/-- Permutations from the second thinning. -/
noncomputable def familyB : Finset (Equiv.Perm (Fin d)) := (rowsB F S τ).image F

/-- The requested conclusions, in terms of cardinalities and unnormalized Hamming distances. -/
structure Bounds (A B : Finset (Equiv.Perm (Fin d))) : Prop where
  subset : B ⊆ A
  cardA_lower : (1 - t) * (d : ℝ) ≤ #A
  cardA_upper : #A ≤ d
  cardB_lower : (1 - t) * (#A : ℝ) ≤ #B
  sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (1 - t) * (d : ℝ) ≤ hammingDist p.toFun q.toFun
  invol : ∀ p ∈ B, (hammingDist (p * p).toFun (1 : Equiv.Perm (Fin d)).toFun : ℝ) ≤ t * d
  products : ∀ p ∈ B, (1 - t) * (#A : ℝ) ≤
    #(A.filter fun q ↦ ∃ r ∈ A, (hammingDist (p * q).toFun r.toFun : ℝ) ≤ t * d)

/-- Up to three exceptional sets of size `d/2000` can be lost. -/
private theorem large_sdiff {I X Y : Finset (Fin d)}
    (hI : 2000 * #(Iᶜ) ≤ d) (hX : 2000 * #X ≤ d) (hY : 2000 * #Y ≤ d) :
    499 * d ≤ 500 * #(I \ (X ∪ Y)) := by
  have hc : #(Iᶜ) + #I = d := by simpa only [Fintype.card_fin] using card_compl_add_card I
  have hs : #I ≤ #(I \ (X ∪ Y)) + #(X ∪ Y) := card_le_card_sdiff_add_card
  have hu := card_union_le X Y
  omega

/-- In a fixed row, exclude missing partners, missing output labels, and bad products.
The preimage of the missing labels is no bigger than the missing set because `τ a` is a perm. -/
private theorem partners_lower (hinj : Set.InjOn F ↑(rowsA S))
    (hI : 2000 * #((rowsA S)ᶜ) ≤ d) (a : Fin d) (ha : 2000 * #(badProducts F τ a) ≤ d) :
    499 * d ≤ 500 * #((familyA F S).filter fun q ↦ ∃ r ∈ familyA F S,
      (hammingDist (F a * q).toFun r.toFun : ℝ) ≤ t * d) := by
  let X := ((rowsA S)ᶜ).map (τ a).symm.toEmbedding
  let G := rowsA S \ (X ∪ badProducts F τ a)
  have hX : 2000 * #X ≤ d := by simpa only [X, card_map] using hI
  have hG : 499 * d ≤ 500 * #G := large_sdiff hI hX ha
  refine hG.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn F ?_
    (hinj.mono (show G ⊆ rowsA S from sdiff_subset))))
  intro b hb
  obtain ⟨hbA,hb'⟩ := mem_sdiff.mp hb
  have hbX : b ∉ X := fun h ↦ hb' (mem_union_left _ h)
  have hbτ : τ a b ∈ rowsA S := by
    simpa only [X, mem_map_equiv, Equiv.symm_symm, mem_compl, not_not] using hbX
  have hprod : b ∉ badProducts F τ a := fun h ↦ hb' (mem_union_right _ h)
  exact mem_filter.mpr ⟨mem_image_of_mem F hbA, F (τ a b), mem_image_of_mem F hbτ,
    close_real (notMem_heavy.mp hprod)⟩

section Extraction
variable (hd : 0 < d)
  (hLatin : ∀ ⦃a b x⦄, (a,x) ∈ S → (b,x) ∈ S → F a x = F b x → a = b)
  (hH : (#(Sᶜ) : ℝ) ≤ δ * (d : ℝ)^2)
  (hInv : ((∑ a, hammingDist (F a * F a).toFun (1 : Equiv.Perm (Fin d)).toFun : ℕ) : ℝ) ≤
    δ * (d : ℝ)^2)
  (hProd : ((∑ a, ∑ b, hammingDist (F a * F b).toFun (F (τ a b)).toFun : ℕ) : ℝ) ≤
    δ * (d : ℝ)^3)
include hd hLatin hH hInv hProd

/-- The two explicit thinnings satisfy all the bounds for rounding. -/
theorem thin : Bounds (familyA F S) (familyB F S τ) := by
  have hI : 2000 * #((rowsA S)ᶜ) ≤ d := by
    rw [rowsA, compl_compl]
    apply few_heavy hd
    rw [sum_rowHoles]
    exact spend hH (by decide)
  have hX : 2000 * #(heavy 500 fun a ↦
      hammingDist (F a * F a).toFun (1 : Equiv.Perm (Fin d)).toFun) ≤ d :=
    few_heavy hd (spend hInv (by decide))
  have hY : 2000 * #(heavy 2000 fun a ↦ #(badProducts F τ a)) ≤ d :=
    few_heavy_rows hd (spend hProd (by decide))
  have hinj := rowsA_injOn F S hd hLatin
  have hsub : rowsB F S τ ⊆ rowsA S := sdiff_subset
  have hBA : familyB F S τ ⊆ familyA F S := image_subset_image hsub
  have hAu : #(familyA F S) ≤ d := by
    rw [familyA, card_image_of_injOn hinj]
    simpa only [Fintype.card_fin] using card_le_univ (rowsA S)
  have hBl : 499 * d ≤ 500 * #(familyB F S τ) := by
    rw [familyB, card_image_of_injOn (hinj.mono hsub)]
    exact large_sdiff hI hX hY
  refine ⟨hBA, large_real (hBl.trans (Nat.mul_le_mul_left _ (card_le_card hBA))), hAu,
    large_real ((Nat.mul_le_mul_left _ hAu).trans hBl), ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hq
    exact large_real (row_sep F S hLatin ha hb fun h ↦ hpq (congrArg F h))
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    have h : a ∉ heavy 500 (fun i ↦
        hammingDist (F i * F i).toFun (1 : Equiv.Perm (Fin d)).toFun) :=
      fun hh ↦ (mem_sdiff.mp ha).2 (mem_union_left _ hh)
    exact close_real (notMem_heavy.mp h)
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    have h : a ∉ heavy 2000 (fun i ↦ #(badProducts F τ i)) :=
      fun hh ↦ (mem_sdiff.mp ha).2 (mem_union_right _ hh)
    exact large_real ((Nat.mul_le_mul_left _ hAu).trans
      (partners_lower F S τ hinj hI a (notMem_heavy.mp h)))

/-- Existential interface: its witnesses are `familyA F S` and `familyB F S τ`. -/
theorem exists_thin : ∃ A B : Finset (Equiv.Perm (Fin d)), Bounds A B :=
  ⟨_, _, thin F S τ hd hLatin hH hInv hProd⟩

end Extraction
end Plane713.TableThin
