import FormalConjecturesUtil
import Submission.Proof.BinArms1

/-!
# Marking a label in a short cost band

Marking `p ∈ s` pays its cost `c p` and leaves the cofactor `s.erase p`.
After grouping by cofactor, the possible marked labels all lie in a single
cost interval to which the local mass hypothesis applies.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


namespace Erdos970.Rough10

variable {α : Type*}

/-- Additive cost of a set of labels. -/
def price (c : α → ℝ) (s : Finset α) : ℝ := ∑ p ∈ s, c p

/-- Multiplicative weight of a set of labels. -/
def weight (g : α → ℝ) (s : Finset α) : ℝ := ∏ p ∈ s, g p

/-- Total weight of subsets with cost in `(a, b]`. -/
noncomputable def band (P : Finset α) (c g : α → ℝ) (a b : ℝ) : ℝ :=
  ∑ s ∈ P.powerset with a < price c s ∧ price c s ≤ b, weight g s

/-- Total weight of subsets with cost at most `b`. -/
noncomputable def cum (P : Finset α) (c g : α → ℝ) (b : ℝ) : ℝ :=
  ∑ s ∈ P.powerset with price c s ≤ b, weight g s

/-- Reindex marked sets by their cofactor and mark. Reinserting the mark is a
left inverse; permitting extra marks in `I t` only increases the sum. -/
private theorem sum_erase_le [DecidableEq α] (S T : Finset (Finset α))
    (I : Finset α → Finset α) (F : Finset α → α → ℝ)
    (hmap : ∀ s ∈ S, ∀ p ∈ s, s.erase p ∈ T ∧ p ∈ I (s.erase p))
    (hF : ∀ t ∈ T, ∀ p ∈ I t, 0 ≤ F t p) :
    (∑ s ∈ S, ∑ p ∈ s, F (s.erase p) p) ≤ ∑ t ∈ T, ∑ p ∈ I t, F t p := by
  let E := Sigma fun _ : Finset α ↦ α
  let D : Finset E := S.sigma fun s ↦ s
  let del : E → E := fun z ↦ ⟨z.1.erase z.2, z.2⟩
  let ins : E → E := fun z ↦ ⟨insert z.2 z.1, z.2⟩
  have hleft : Set.LeftInvOn ins del D := by
    rintro ⟨s, p⟩ h
    have hp : p ∈ s := (Finset.mem_sigma.mp h).2
    simp only [ins, del, Finset.insert_erase hp]
  have hsub : D.image del ⊆ T.sigma I := by
    apply Finset.image_subset_iff.mpr
    rintro ⟨s, p⟩ h
    obtain ⟨hs, hp⟩ := Finset.mem_sigma.mp h
    exact Finset.mem_sigma.mpr (hmap s hs p hp)
  calc
    _ = ∑ z ∈ D, F (del z).1 (del z).2 :=
      Finset.sum_sigma' S (fun s ↦ s) (fun s p ↦ F (s.erase p) p)
    _ = ∑ z ∈ D.image del, F z.1 z.2 :=
      (Finset.sum_image (f := fun z : E ↦ F z.1 z.2) hleft.injOn).symm
    _ ≤ ∑ z ∈ T.sigma I, F z.1 z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦
        hF z.1 (Finset.mem_sigma.mp hz).1 z.2 (Finset.mem_sigma.mp hz).2
    _ = _ := Finset.sum_sigma T I (fun z ↦ F z.1 z.2)

/-- A local bound on the cost-weighted label mass bounds the weight in a band
in terms of the cumulative weight of its possible cofactors. -/
theorem mark_bound [DecidableEq α] (P : Finset α) (c g : α → ℝ) (a b ε : ℝ)
    (hc : ∀ p ∈ P, 1 < c p) (hg : ∀ p ∈ P, 0 ≤ g p)
    (_ha : 1 ≤ a) (hab : a ≤ b) (_hε : 0 ≤ ε)
    (hmass : ∀ x y : ℝ, 1 ≤ x → x ≤ y →
      (∑ p ∈ P with x < c p ∧ c p ≤ y, g p * c p) ≤ y - x + ε) :
    a * band P c g a b ≤ (b - a + ε) * cum P c g (b - 1) := by
  let S := P.powerset.filter fun s ↦ a < price c s ∧ price c s ≤ b
  let T := P.powerset.filter fun t ↦ price c t ≤ b - 1
  let I (t : Finset α) := P.filter fun p ↦ max 1 (a - price c t) < c p ∧ c p ≤ b - price c t
  have memS {s : Finset α} : s ∈ S ↔ s ⊆ P ∧ a < price c s ∧ price c s ≤ b := by
    simp only [S, Finset.mem_filter, Finset.mem_powerset]
  have memT {t : Finset α} : t ∈ T ↔ t ⊆ P ∧ price c t ≤ b - 1 := by
    simp only [T, Finset.mem_filter, Finset.mem_powerset]
  have hw {t : Finset α} (ht : t ⊆ P) : 0 ≤ weight g t :=
    Finset.prod_nonneg fun p hp ↦ hg p (ht hp)
  have hmap (s : Finset α) (hs : s ∈ S) (p : α) (hp : p ∈ s) :
      s.erase p ∈ T ∧ p ∈ I (s.erase p) := by
    obtain ⟨hsP, hlo, hhi⟩ := memS.mp hs
    have hpP := hsP hp
    have hcp := hc p hpP
    have hprice : c p + price c (s.erase p) = price c s := Finset.add_sum_erase s c hp
    exact ⟨memT.mpr ⟨(Finset.erase_subset p s).trans hsP, by linarith⟩,
      Finset.mem_filter.mpr ⟨hpP, max_lt hcp (by linarith), by linarith⟩⟩
  have hlocal (t : Finset α) (ht : t ∈ T) : (∑ p ∈ I t, g p * c p) ≤ b - a + ε := by
    have ht' := (memT.mp ht).2
    calc
      _ ≤ b - price c t - max 1 (a - price c t) + ε :=
        hmass _ _ (le_max_left ..) (max_le (by linarith) (sub_le_sub_right hab _))
      _ ≤ b - a + ε := by linarith [le_max_right 1 (a - price c t)]
  calc
    a * band P c g a b = ∑ s ∈ S, a * weight g s := Finset.mul_sum S (weight g) a
    _ ≤ ∑ s ∈ S, ∑ p ∈ s, (g p * c p) * weight g (s.erase p) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      obtain ⟨hsP, hlo, _⟩ := memS.mp hs
      calc
        _ ≤ price c s * weight g s := mul_le_mul_of_nonneg_right hlo.le (hw hsP)
        _ = ∑ p ∈ s, c p * weight g s := Finset.sum_mul s c _
        _ = _ := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have he : g p * weight g (s.erase p) = weight g s := Finset.mul_prod_erase s g hp
          rw [← he]
          ac_rfl
    _ ≤ ∑ t ∈ T, ∑ p ∈ I t, (g p * c p) * weight g t := by
      refine sum_erase_le S T I (fun t p ↦ (g p * c p) * weight g t) hmap ?_
      intro t ht p hp
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      exact mul_nonneg (mul_nonneg (hg p hpP) (zero_le_one.trans (hc p hpP).le)) (hw (memT.mp ht).1)
    _ ≤ ∑ t ∈ T, (b - a + ε) * weight g t := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hlocal t ht) (hw (memT.mp ht).1)
    _ = (b - a + ε) * cum P c g (b - 1) := (Finset.mul_sum T (weight g) _).symm

end Erdos970.Rough10
