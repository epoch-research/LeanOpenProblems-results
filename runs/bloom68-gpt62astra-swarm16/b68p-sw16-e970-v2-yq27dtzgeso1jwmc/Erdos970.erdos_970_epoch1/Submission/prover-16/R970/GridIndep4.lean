import FormalConjecturesUtil

/-!
# Private samples in a fixed grid index profile

The uniform expectation of a product is unchanged if a factor is averaged over
sample slots used by no other factor. Selecting two such slots per good replica
therefore incurs the two-axis bound once for each selected replica. No
independence of the functions of the *remaining* samples is required.
-/

namespace Erdos970.Grid4

open Finset Function
open scoped BigOperators

variable {α : Type*} {X : α → Type*} {r n : ℕ}

private abbrev Samples (X : α → Type*) (n : ℕ) := (a : α) → Fin n → X a
private abbrev Point (X : α → Type*) := (a : α) → X a

private def row (I : α → Fin r → Fin n) (x : Samples X n) (l : Fin r) : Point X :=
  fun a ↦ x a (I a l)

private def put [DecidableEq α] (x : Samples X n) (a : α) (i : Fin n) (u : X a) : Samples X n :=
  update x a (update (x a) i u)

private theorem row_put_self [DecidableEq α] (I : α → Fin r → Fin n) (x : Samples X n)
    (l : Fin r) (a : α) (u : X a) : row I (put x a (I a l) u) l = update (row I x l) a u := by
  funext c
  obtain rfl | hc := eq_or_ne c a <;> simp [row, put, *]

private theorem row_put_other [DecidableEq α] (I : α → Fin r → Fin n) (x : Samples X n)
    (l : Fin r) (a : α) (i : Fin n) (u : X a) (hi : I a l ≠ i) :
    row I (put x a i u) l = row I x l := by
  funext c
  obtain rfl | hc := eq_or_ne c a <;> simp [row, put, *]

variable [Fintype α] [DecidableEq α] [∀ a, Fintype (X a)] [∀ a, Nonempty (X a)]

/-- A fresh uniform value may be exchanged for any one grid entry. -/
private theorem mean_put (a : α) (i : Fin n) (F : Samples X n → ℂ) :
    (𝔼 x : Samples X n, 𝔼 u : X a, F (put x a i u)) = 𝔼 x, F x := by
  let swapSlot : Samples X n × X a → Samples X n × X a := fun p ↦ (put p.1 a i p.2, p.1 a i)
  have hinv : Involutive swapSlot := by
    rintro ⟨x, u⟩
    simp [swapSlot, put]
  have split (f : Samples X n × X a → ℂ) :
      (𝔼 p, f p) = 𝔼 x, 𝔼 u, f (x, u) := expect_product univ univ f
  have h := Fintype.expect_bijective swapSlot hinv.bijective
    (fun p ↦ F (swapSlot p).1) (fun p ↦ F p.1) (fun _ ↦ rfl)
  rw [split, split] at h
  simpa only [swapSlot, Fintype.expect_const] using h

private noncomputable def pairMean (f : Point X → ℂ) (a b : α) (y : Point X) : ℂ :=
  𝔼 u : X a, 𝔼 v : X b, f (update (update y a u) b v)

private noncomputable def profileMean (I : α → Fin r → Fin n) (g : Fin r → Point X → ℂ) : ℂ :=
  𝔼 x : Samples X n, ∏ l, g l (row I x l)

/-- Integrate two private entries of the factor at `j`; all other factors stay the same. -/
private theorem mean_project_one (I : α → Fin r → Fin n) (g : Fin r → Point X → ℂ)
    (j : Fin r) (a b : α) (ha : ∀ l, I a l = I a j → l = j)
    (hb : ∀ l, I b l = I b j → l = j) :
    profileMean I g = profileMean I (update g j (pairMean (g j) a b)) := by
  let F : Samples X n → ℂ := fun x ↦ ∏ l, g l (row I x l)
  calc
    profileMean I g = 𝔼 x, 𝔼 v : X b, F (put x b (I b j) v) := (mean_put b (I b j) F).symm
    _ = 𝔼 x, 𝔼 u : X a, 𝔼 v : X b, F (put (put x a (I a j) u) b (I b j) v) :=
      (mean_put a (I a j) (fun x ↦ 𝔼 v : X b, F (put x b (I b j) v))).symm
    _ = _ := by
      apply expect_congr rfl
      intro x _
      let C : ℂ := ∏ l ∈ univ.erase j, g l (row I x l)
      have factor (u : X a) (v : X b) :
          F (put (put x a (I a j) u) b (I b j) v) =
            g j (update (update (row I x j) a u) b v) * C := by
        dsimp only [F]
        rw [← mul_prod_erase univ _ (mem_univ j), row_put_self, row_put_self]
        apply congrArg (_ * ·)
        refine prod_congr rfl fun l hl ↦ ?_
        have hj := (mem_erase.mp hl).1
        rw [row_put_other _ _ _ _ _ _ (fun h ↦ hj (hb l h)),
          row_put_other _ _ _ _ _ _ (fun h ↦ hj (ha l h))]
      simp_rw [factor, ← expect_mul]
      rw [← mul_prod_erase univ _ (mem_univ j), update_self]
      change pairMean (g j) a b (row I x j) * C = _
      apply congrArg (pairMean (g j) a b (row I x j) * ·)
      refine prod_congr rfl fun l hl ↦ ?_
      rw [update_of_ne (mem_erase.mp hl).1]

private abbrev PrivatePair (I : α → Fin r → Fin n) (l : Fin r) : Prop :=
  ∃ a b : α, (∀ l', I a l' = I a l → l' = l) ∧ (∀ l', I b l' = I b l → l' = l) ∧ a ≠ b

/-- Carry out the integrations before taking any norms. Every modified factor is
still a function of its own replica point, so subsequent private slots stay private. -/
private theorem project_set (I : α → Fin r → Fin n) (g : Fin r → Point X → ℂ) {η : ℝ}
    (hpair : ∀ l a b, a ≠ b → ∀ y, ‖pairMean (g l) a b y‖ ≤ η)
    (S : Finset (Fin r)) (hS : ∀ l ∈ S, PrivatePair I l) :
    ∃ G : Fin r → Point X → ℂ, profileMean I g = profileMean I G ∧
      (∀ l ∉ S, G l = g l) ∧ (∀ l ∈ S, ∀ y, ‖G l y‖ ≤ η) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨g, rfl, by simp, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨G, hE, hout, hin⟩ := ih (fun l hl ↦ hS l (mem_insert_of_mem hl))
    obtain ⟨a, b, ha, hb, hab⟩ := hS j (mem_insert_self j S)
    refine ⟨update G j (pairMean (G j) a b), hE.trans (mean_project_one I G j a b ha hb), ?_, ?_⟩
    · intro l hl
      simp only [mem_insert, not_or] at hl
      rw [update_of_ne hl.1, hout l hl.2]
    · intro l hl y
      rcases mem_insert.mp hl with rfl | hl
      · simpa only [update_self, hout l hj] using hpair l a b hab y
      · have hlj : l ≠ j := fun he ↦ hj (he ▸ hl)
        simpa only [update_of_ne hlj] using hin l hl y

/-- For a fixed index table, every selected replica with two private axes contributes
one factor `η` to the bound on the norm of the joint uniform expectation. -/
theorem grid_indep_bound (I : α → Fin r → Fin n) (g : Fin r → ((a : α) → X a) → ℂ)
    {η : ℝ} (hη : 0 ≤ η) (hg : ∀ l y, ‖g l y‖ ≤ 1)
    (hpair : ∀ (l : Fin r) (a b : α), a ≠ b → ∀ y : (c : α) → X c,
      ‖𝔼 u : X a, 𝔼 v : X b, g l (update (update y a u) b v)‖ ≤ η)
    (S : Finset (Fin r))
    (hS : ∀ l ∈ S, ∃ a b : α,
      (∀ l', I a l' = I a l → l' = l) ∧ (∀ l', I b l' = I b l → l' = l) ∧ a ≠ b) :
    ‖𝔼 x : (a : α) → Fin n → X a, ∏ l : Fin r, g l (fun a ↦ x a (I a l))‖ ≤ η ^ S.card := by
  obtain ⟨G, hE, hout, hin⟩ := project_set I g hpair S hS
  change ‖profileMean I g‖ ≤ _
  rw [hE]
  unfold profileMean
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun x _ ↦ ?_)
  let t : NNReal := ⟨η, hη⟩
  change ‖∏ l, G l (row I x l)‖₊ ≤ t ^ S.card
  rw [nnnorm_prod]
  calc
    _ ≤ ∏ l : Fin r, if l ∈ S then t else 1 := by
      refine prod_le_prod' fun l _ ↦ ?_
      split_ifs with hl
      · exact hin l hl _
      · rw [hout l hl]; exact hg l _
    _ = t ^ S.card := by rw [Fintype.prod_ite_mem S (fun _ ↦ t), prod_const]

end Erdos970.Grid4
