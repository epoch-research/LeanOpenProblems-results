import FormalConjecturesUtil
import Submission.ZoneBasic

/-! # Bounding cube incidences by the VC dimension

A face here is counted once for each incident pattern. We bound the number of
all such pairs by `4^d` times the number of patterns when the VC dimension is
at most `d`. In a split at one coordinate, the family of patterns common to
both slices has VC dimension at most `d - 1` (or is empty).
-/

open Finset

namespace Erdos1083.Zone

universe u

variable {I : Type*} {Z : Finset (I → Bool)} {S T J : Finset I} {i : I} {p : I → Bool}
    {d n : ℕ} {C : ℝ}

/-- All sign patterns on the given coordinates occur. -/
def Shatters (Z : Finset (I → Bool)) (S : Finset I) : Prop :=
  ∀ q : I → Bool, ∃ p ∈ Z, ∀ i ∈ S, p i = q i

/-- An upper bound for VC dimension, including for the empty family. -/
def VCLe (d : ℕ) (Z : Finset (I → Bool)) : Prop :=
  ∀ S, Shatters Z S → #S ≤ d

theorem Shatters.mono (h : Shatters Z S) (hT : T ⊆ S) : Shatters Z T := by
  intro q
  obtain ⟨p, hp, he⟩ := h q
  exact ⟨p, hp, fun _ hi => he _ (hT hi)⟩

theorem vcLe_of_not_shatters (h : ∀ S : Finset I, #S = d + 1 → ¬Shatters Z S) : VCLe d Z := by
  intro S hs
  by_contra! hlt
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hlt
  exact h T ht (hs.mono hT)

variable [DecidableEq I] [Fintype I]

theorem Shatters.card_proj (h : Shatters Z S) : #(proj Z S) = 2 ^ #S := by
  refine le_antisymm (card_proj_le Z S) ?_
  rw [← card_powerset]
  refine card_le_card_of_surjOn (fun p => S.filter fun i => p i = true) ?_
  intro T hT
  obtain ⟨p, hp, he⟩ := h (fun i => decide (i ∈ T))
  refine ⟨restrict S p, mem_image_of_mem _ hp, ?_⟩
  ext i
  by_cases hi : i ∈ S
  · simp [hi, he i hi]
  · have hn : i ∉ T := fun hiT => hi (mem_powerset.mp hT hiT)
    simp [hi, hn]

/-- All incident pattern/cube pairs in the trace on `S`, in all dimensions. -/
noncomputable def faces (Z : Finset (I → Bool)) (S : Finset I) :
    Finset ((I → Bool) × Finset I) := by
  classical
  exact {x ∈ proj Z S ×ˢ S.powerset | Cube Z S x.1 x.2}

theorem mem_faces {x : (I → Bool) × Finset I} :
    x ∈ faces Z S ↔ x.1 ∈ proj Z S ∧ x.2 ⊆ S ∧ Cube Z S x.1 x.2 := by
  classical
  simp only [faces, mem_filter, mem_product, mem_powerset, and_assoc]

theorem sum_cubes_le_faces (Z : Finset (I → Bool)) (S : Finset I) (n : ℕ) :
    (∑ p ∈ proj Z S, #(cubes Z S p n)) ≤ #(faces Z S) := by
  rw [card_eq_sum_card_fiberwise (s := faces Z S) (f := Prod.fst) (t := proj Z S)
    (fun _ hx => (mem_faces.mp hx).1)]
  refine sum_le_sum fun p hp => card_le_card_of_injOn (fun J => (p, J)) ?_ ?_
  · intro J hJ
    obtain ⟨hJ, -, hc⟩ := mem_cubes.mp hJ
    exact mem_filter.mpr ⟨mem_faces.mpr ⟨hp, hJ, hc⟩, rfl⟩
  · exact fun _ _ _ _ he => congrArg Prod.snd he

/-- The common trace of the two slices at `i`, viewed on `T`. -/
private noncomputable def both (Z : Finset (I → Bool)) (i : I) (T : Finset I) :
    Finset (I → Bool) := by
  classical
  exact {p ∈ proj Z T | ∀ b : Bool, ∃ r ∈ Z, r i = b ∧ restrict T r = p}

private theorem mem_both : p ∈ both Z i T ↔
    ∀ b : Bool, ∃ r ∈ Z, r i = b ∧ restrict T r = p := by
  classical
  rw [both, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨r, hr, -, e⟩ := h false
  exact mem_proj.mpr ⟨r, hr, e⟩

private theorem shatters_insert (h : Shatters (both Z i T) S) (hS : S ⊆ T) :
    Shatters Z (insert i S) := by
  intro q
  obtain ⟨p, hp, he⟩ := h q
  obtain ⟨r, hr, hi, hT⟩ := mem_both.mp hp (q i)
  refine ⟨r, hr, fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl | hj
  · exact hi
  · exact (restrict_apply_of_mem (p := r) (hS hj)).symm.trans ((congrFun hT j).trans (he j hj))

/-- Projection accounts for one lift of each pattern, and common patterns have a second lift. -/
private theorem card_proj_add_both (Z : Finset (I → Bool)) (i : I) (T : Finset I) :
    #(proj Z T) + #(proj (both Z i T) T) ≤ #(proj Z (insert i T)) := by
  classical
  refine (Nat.add_le_add_left (show #(proj (both Z i T) T) ≤ #(both Z i T) from card_image_le)
    (#(proj Z T))).trans ?_
  rw [card_eq_sum_card_fiberwise (s := proj Z (insert i T)) (t := proj Z T) (f := restrict T)
    (fun _ hp => restrict_mem_proj hp (subset_insert _ _))]
  have h1 : #(proj Z T) = ∑ _p ∈ proj Z T, 1 := by simp
  rw [h1, both, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have lift (r : I → Bool) (hr : r ∈ Z) (he : restrict T r = p) :
      restrict (insert i T) r ∈ {q ∈ proj Z (insert i T) | restrict T q = p} :=
    mem_filter.mpr ⟨mem_image_of_mem _ hr, (restrict_restrict (subset_insert _ _) _).trans he⟩
  split_ifs with h
  · obtain ⟨r, hr, hri, er⟩ := h false
    obtain ⟨s, hs, hsi, es⟩ := h true
    refine one_lt_card.mpr ⟨_, lift r hr er, _, lift s hs es, ?_⟩
    intro e
    have hi := restrict_eq_iff.mp e i (mem_insert_self _ _)
    simp [hri, hsi] at hi
  · obtain ⟨r, hr, er⟩ := mem_proj.mp hp
    exact card_pos.mpr ⟨_, lift r hr er⟩

/-- A face crossing the split gives a face in the common trace. -/
private theorem cube_both (hi : i ∉ T) (hc : Cube Z (insert i T) p J) (hiJ : i ∈ J) :
    Cube (both Z i T) T (restrict T p) (J.erase i) := by
  intro q hq
  refine ⟨restrict T q, mem_both.mpr ?_, fun _ hj => restrict_apply_of_mem hj⟩
  intro b
  let r : I → Bool := fun j => if j = i then b else q j
  have hr : ∀ j ∈ insert i T \ J, r j = p j := by
    intro j hj
    obtain ⟨hj, hjJ⟩ := mem_sdiff.mp hj
    have hji : j ≠ i := fun e => hjJ (e.symm ▸ hiJ)
    have hjT := (mem_insert.mp hj).resolve_left hji
    simpa [r, hji, hjT] using hq j (mem_sdiff.mpr ⟨hjT, fun h => hjJ (mem_erase.mp h).2⟩)
  obtain ⟨s, hs, es⟩ := hc r hr
  refine ⟨s, hs, by simpa [r] using es i (mem_insert_self _ _), restrict_eq_iff.mpr ?_⟩
  intro j hjT
  have hji : j ≠ i := fun e => hi (e ▸ hjT)
  simpa [r, hji] using es j (mem_insert_of_mem hjT)

private theorem parallel_faces (Z : Finset (I → Bool)) (hi : i ∈ S) :
    #{x ∈ faces Z S | i ∉ x.2} ≤ #(faces Z (S.erase i)) + #{x ∈ faces Z S | i ∈ x.2} := by
  refine card_le_of_collisions (fun x => (restrict (S.erase i) x.1, x.2))
    (fun x => (x.1, insert i x.2)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨hp, hJ, hc⟩ := mem_faces.mp hx
    exact mem_faces.mpr ⟨restrict_mem_proj hp (erase_subset _ _), subset_erase.mpr ⟨hJ, hix⟩,
      hc.project (erase_subset _ _)⟩
  · rintro ⟨p, J⟩ hx ⟨q, K⟩ hy he hne
    simp only [Prod.mk.injEq] at he
    obtain ⟨he, rfl⟩ := he
    obtain ⟨hp, hJ, hcp⟩ := mem_faces.mp (mem_filter.mp hx).1
    obtain ⟨hq, -, hcq⟩ := mem_faces.mp (mem_filter.mp hy).1
    have hneq : p i ≠ q i := fun h => hne (Prod.ext (eq_of_erase hp hq he h) rfl)
    exact mem_filter.mpr ⟨mem_faces.mpr ⟨hp, insert_subset hi hJ, hcp.join hcq he hneq⟩,
      mem_insert_self _ _⟩
  · intro x hx y hy he
    have e := Prod.mk.inj he
    refine Prod.ext e.1 ?_
    simpa only [erase_insert (mem_filter.mp hx).2, erase_insert (mem_filter.mp hy).2]
      using congrArg (fun L => L.erase i) e.2

private theorem crossing_faces (Z : Finset (I → Bool)) (hi : i ∉ T) :
    #{x ∈ faces Z (insert i T) | i ∈ x.2} ≤ 2 * #(faces (both Z i T) T) := by
  rw [← Fintype.card_bool, ← card_univ, ← card_product]
  refine card_le_card_of_injOn (fun x => (x.1 i, restrict T x.1, x.2.erase i)) ?_ ?_
  · intro x hx
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨-, hJ, hc⟩ := mem_faces.mp hx
    have h := cube_both hi hc hix
    refine mem_product.mpr ⟨mem_univ _, mem_faces.mpr ⟨?_, ?_, h⟩⟩
    · obtain ⟨r, hr, er⟩ := h (restrict T x.1) (fun _ _ => rfl)
      exact mem_proj.mpr
        ⟨r, hr, (restrict_eq_iff.mpr er).trans (restrict_restrict Subset.rfl _)⟩
    · simpa only [erase_insert hi] using erase_subset_erase i hJ
  · intro x hx y hy he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hx, hix⟩ := mem_filter.mp hx
    obtain ⟨hy, hiy⟩ := mem_filter.mp hy
    refine Prod.ext (eq_of_erase (mem_faces.mp hx).1 (mem_faces.mp hy).1 ?_ he.1) ?_
    · rw [erase_insert hi]
      exact he.2.1
    · simpa only [insert_erase hix, insert_erase hiy] using congrArg (insert i) he.2.2

private theorem faces_recurrence (Z : Finset (I → Bool)) (hi : i ∉ T) :
    #(faces Z (insert i T)) ≤ #(faces Z T) + 4 * #(faces (both Z i T) T) := by
  have h₁ := parallel_faces Z (mem_insert_self i T)
  rw [erase_insert hi] at h₁
  have h₂ := crossing_faces Z hi
  rw [← card_filter_add_card_filter_not (s := faces Z (insert i T)) (fun x => i ∈ x.2)]
  omega

/-- Bound all cube incidences from a VC hypothesis local to the trace. -/
theorem card_faces_le (Z : Finset (I → Bool)) (S : Finset I) (d : ℕ)
    (h : ∀ U ⊆ S, Shatters Z U → #U ≤ d) : #(faces Z S) ≤ 4 ^ d * #(proj Z S) := by
  classical
  induction S using Finset.induction_on generalizing Z d with
  | empty =>
    have h₀ : #(faces Z ∅) ≤ #(proj Z ∅) := by
      unfold faces
      refine (card_filter_le _ _).trans ?_
      simp
    exact h₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  | @insert i T hi ih =>
    have hT := ih Z d (fun U hU => h U (hU.trans (subset_insert _ _)))
    have hv : ∀ U ⊆ T, Shatters (both Z i T) U → #U + 1 ≤ d := by
      intro U hU hs
      have hu : i ∉ U := fun e => hi (hU e)
      simpa only [card_insert_of_notMem hu] using h (insert i U) (insert_subset_insert i hU)
        (shatters_insert hs hU)
    have hB : 4 * #(faces (both Z i T) T) ≤ 4 ^ d * #(proj (both Z i T) T) := by
      cases d with
      | zero =>
        have hb : both Z i T = ∅ := by
          by_contra hne
          obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
          have h₀ := hv ∅ (empty_subset _) (fun _ => ⟨p, hp, by simp⟩)
          simp at h₀
        simp [hb, faces, proj]
      | succ d =>
        have h' := ih (both Z i T) d (fun U hU hs => Nat.succ_le_succ_iff.mp (hv U hU hs))
        rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left 4 h'
    refine (faces_recurrence Z hi).trans ((Nat.add_le_add hT hB).trans ?_)
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (card_proj_add_both Z i T)

/-- At any fixed dimension, cube incidences are at most `4^d` times the number of
patterns if `Z` has VC dimension at most `d`. This also holds on every trace. -/
theorem cube_count_le_of_vc (hv : VCLe d Z) (S : Finset I) (n : ℕ) :
    (∑ p ∈ proj Z S, #(cubes Z S p n)) ≤ 4 ^ d * #(proj Z S) :=
  (sum_cubes_le_faces Z S n).trans (card_faces_le Z S d (fun U _ => hv U))

/-- The special case with no shattered `(n+2)`-set. -/
theorem cube_count_le_of_no_shattering (h : ∀ S : Finset I, #S = n + 2 → ¬Shatters Z S) :
    (∑ p ∈ Z, #(cubes Z univ p n)) ≤ 4 ^ (n + 1) * #Z := by
  simpa only [proj_univ] using cube_count_le_of_vc (vcLe_of_not_shatters (d := n + 1) h) univ n

/-- From trace growth and VC dimension to the incidence bound on the diagonal. -/
theorem Growth.base (hg : Growth n C Z) (hv : VCLe d Z) : Base n (4 ^ d * C) Z := by
  intro S
  have h := (Nat.cast_le (α := ℝ)).mpr (cube_count_le_of_vc hv S n)
  push_cast at h ⊢
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg S) (by positivity)

private theorem polynomial_threshold (k : ℕ) (C : ℝ) :
    ∃ d : ℕ, ∀ m : ℕ, d ≤ m → C * (m + 1 : ℝ) ^ k < (2 : ℝ) ^ m := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).const_mul
    (2 * C)
  rw [mul_zero] at h
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
    (h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  refine ⟨d, fun m hm => ?_⟩
  have h₁ : 2 * C * ((↑(m + 1 : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (m + 1)) < 1 :=
    hd (m + 1) (by omega)
  rw [← mul_div_assoc] at h₁
  have h₂ := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ) ^ (m + 1))).mp h₁
  rw [pow_succ, Nat.cast_add_one] at h₂
  linarith only [h₂]

/-- Polynomial trace growth by itself implies a uniform VC bound. -/
theorem growth_vc (n : ℕ) (C : ℝ) :
    ∃ d : ℕ, ∀ {I : Type u} [DecidableEq I] [Fintype I] (Z : Finset (I → Bool)),
      Growth n C Z → VCLe d Z := by
  obtain ⟨d, hd⟩ := polynomial_threshold (n - 1) C
  refine ⟨d, ?_⟩
  intro I _ _ Z hg S hs
  have h := hg S
  rw [hs.card_proj] at h
  push_cast at h
  by_contra! hlt
  exact (hd #S hlt.le).not_ge h

end Erdos1083.Zone
