import FormalConjecturesUtil

/-! A finite cardinal form of the lopsided Lovász local lemma. -/

open scoped Classical
namespace FiniteLopsidedLLL
variable {Ω ι : Type*} [Fintype Ω]

noncomputable def avoid (E : ι → Finset Ω) (S : Finset ι) : Finset Ω :=
  Finset.univ.filter (fun ω => ∀ i ∈ S, ω ∉ E i)

@[simp] lemma mem_avoid (E : ι → Finset Ω) (S : Finset ι) (ω : Ω) :
    ω ∈ avoid E S ↔ ∀ i ∈ S, ω ∉ E i := by
  simp [avoid]

@[simp] lemma avoid_empty (E : ι → Finset Ω) : avoid E ∅ = Finset.univ := by
  ext ω
  simp

lemma avoid_antitone (E : ι → Finset Ω) {S T : Finset ι} (h : S ⊆ T) :
    avoid E T ⊆ avoid E S := by
  intro ω hω
  exact (mem_avoid _ _ _).mpr (fun i hi => (mem_avoid _ _ _).mp hω i (h hi))

lemma avoid_insert (E : ι → Finset Ω) (i : ι) (S : Finset ι) :
    avoid E (insert i S) = avoid E S \ E i := by
  ext ω
  simp [and_comm]

lemma avoid_insert_card (E : ι → Finset Ω) (i : ι) (S : Finset ι) :
    ((avoid E (insert i S)).card : ℝ) + ((E i ∩ avoid E S).card : ℝ) =
      (avoid E S).card := by
  rw [avoid_insert, Finset.inter_comm]
  exact_mod_cast Finset.card_sdiff_add_card_inter (avoid E S) (E i)

lemma avoid_union_card_ge_pow (E : ι → Finset Ω) (x : ℝ) (hx : 0 ≤ 1 - x)
    (A B : Finset ι) (hAB : Disjoint A B)
    (hbound : ∀ i ∈ B, ∀ S ⊆ A ∪ B, i ∉ S →
      ((E i ∩ avoid E S).card : ℝ) ≤ x * (avoid E S).card) :
    (1 - x) ^ B.card * (avoid E A).card ≤ (avoid E (A ∪ B)).card := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
      have hAi : i ∉ A := (Finset.disjoint_insert_right.mp hAB).1
      have hAB' : Disjoint A B := (Finset.disjoint_insert_right.mp hAB).2
      have hsub : A ∪ B ⊆ A ∪ insert i B := Finset.union_subset_union_right
        (Finset.subset_insert _ _)
      have hbound' : ∀ j ∈ B, ∀ S ⊆ A ∪ B, j ∉ S →
          ((E j ∩ avoid E S).card : ℝ) ≤ x * (avoid E S).card := by
        intro j hj S hS hjS
        exact hbound j (Finset.mem_insert_of_mem hj) S (hS.trans hsub) hjS
      have hprev := ih hAB' hbound'
      have hiS : i ∉ A ∪ B := by simpa using And.intro hAi hi
      have hb := hbound i (Finset.mem_insert_self _ _) (A ∪ B) hsub hiS
      have hc := avoid_insert_card E i (A ∪ B)
      have hstep : (1 - x) * (avoid E (A ∪ B)).card ≤
          (avoid E (A ∪ insert i B)).card := by
        have heq : A ∪ insert i B = insert i (A ∪ B) := by
          ext j
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        rw [heq]
        nlinarith
      rw [Finset.card_insert_of_notMem hi, pow_succ]
      calc
        (1 - x) ^ B.card * (1 - x) * (avoid E A).card =
            (1 - x) * ((1 - x) ^ B.card * (avoid E A).card) := by ring
        _ ≤ (1 - x) * (avoid E (A ∪ B)).card := mul_le_mul_of_nonneg_left hprev hx
        _ ≤ (avoid E (A ∪ insert i B)).card := hstep

/-- Conditional probability estimate, expressed without division by event cardinalities. -/
theorem conditional_bound (E : ι → Finset Ω) (dep : ι → Finset ι)
    (D : ℕ) (p x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hp : p ≤ x * (1 - x) ^ D) (hdep : ∀ i, (dep i).card ≤ D)
    (hlop : ∀ i (S : Finset ι), i ∉ S → Disjoint S (dep i) →
      ((E i ∩ avoid E S).card : ℝ) ≤ p * (avoid E S).card) :
    ∀ i (S : Finset ι), i ∉ S →
      ((E i ∩ avoid E S).card : ℝ) ≤ x * (avoid E S).card := by
  classical
  have hy0 : 0 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have hmain : ∀ n : ℕ, ∀ S : Finset ι, S.card = n → ∀ i, i ∉ S →
      ((E i ∩ avoid E S).card : ℝ) ≤ x * (avoid E S).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hSn i hiS
      let A := S \ dep i
      let B := S ∩ dep i
      have hAB : Disjoint A B := by
        apply Finset.disjoint_left.mpr
        intro j hjA hjB
        exact (Finset.mem_sdiff.mp hjA).2 (Finset.mem_inter.mp hjB).2
      have hcover : A ∪ B = S := by
        ext j
        simp only [A, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hAS : A ⊆ S := Finset.sdiff_subset
      have hBS : B ⊆ S := Finset.inter_subset_left
      have hAdep : Disjoint A (dep i) := by
        apply Finset.disjoint_left.mpr
        intro j hjA hjdep
        exact (Finset.mem_sdiff.mp hjA).2 hjdep
      have hl := hlop i A (fun h => hiS (hAS h)) hAdep
      have hBcard : B.card ≤ D := (Finset.card_mono Finset.inter_subset_right).trans (hdep i)
      have hpow : (1 - x) ^ D ≤ (1 - x) ^ B.card :=
        pow_le_pow_of_le_one hy0 hy1 hBcard
      have hbound : ∀ j ∈ B, ∀ T ⊆ A ∪ B, j ∉ T →
          ((E j ∩ avoid E T).card : ℝ) ≤ x * (avoid E T).card := by
        intro j hj T hT hjT
        have hTS : T ⊆ S := hcover ▸ hT
        have hlt : T.card < n := by
          rw [← hSn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hTS, fun heq => hjT (heq.symm ▸ hBS hj)⟩)
        exact ih T.card hlt T rfl j hjT
      have hsurv := avoid_union_card_ge_pow E x hy0 A B hAB hbound
      rw [hcover] at hsurv
      have hcard : ((E i ∩ avoid E S).card : ℝ) ≤ (E i ∩ avoid E A).card := by
        exact_mod_cast Finset.card_mono (Finset.inter_subset_inter_left (avoid_antitone E hAS))
      calc
        ((E i ∩ avoid E S).card : ℝ) ≤ (E i ∩ avoid E A).card := hcard
        _ ≤ p * (avoid E A).card := hl
        _ ≤ (x * (1 - x) ^ D) * (avoid E A).card :=
          mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
        _ ≤ (x * (1 - x) ^ B.card) * (avoid E A).card := by gcongr
        _ = x * ((1 - x) ^ B.card * (avoid E A).card) := by ring
        _ ≤ x * (avoid E S).card := mul_le_mul_of_nonneg_left hsurv hx0
  intro i S hiS
  exact hmain S.card S rfl i hiS

/-- Finite lopsided local lemma. -/
theorem exists_avoiding [Fintype ι] [Nonempty Ω]
    (E : ι → Finset Ω) (dep : ι → Finset ι)
    (D : ℕ) (p x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hp : p ≤ x * (1 - x) ^ D) (hdep : ∀ i, (dep i).card ≤ D)
    (hlop : ∀ i (S : Finset ι), i ∉ S → Disjoint S (dep i) →
      ((E i ∩ avoid E S).card : ℝ) ≤ p * (avoid E S).card) :
    ∃ ω : Ω, ∀ i, ω ∉ E i := by
  classical
  have hcond := conditional_bound E dep D p x hx0 hx1 hp hdep hlop
  have hlower := avoid_union_card_ge_pow E x (by linarith) ∅ Finset.univ
    (by simp) (by intro i hi S hS hiS; exact hcond i S hiS)
  simp only [Finset.card_univ, avoid_empty, Finset.empty_union] at hlower
  have hpos : (0 : ℝ) < (1 - x) ^ Fintype.card ι * Fintype.card Ω :=
    mul_pos (pow_pos (by linarith) _) (by exact_mod_cast Fintype.card_pos)
  have hn : (avoid E Finset.univ).Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast hpos.trans_le hlower
  obtain ⟨ω, hω⟩ := hn
  exact ⟨ω, fun i => (mem_avoid _ _ _).mp hω i (Finset.mem_univ i)⟩

/-- Explicit symmetric criterion `4*p*(D+1) <= 1`. -/
theorem exists_avoiding_of_four_mul [Fintype ι] [Nonempty Ω]
    (E : ι → Finset Ω) (dep : ι → Finset ι)
    (D : ℕ) (p : ℝ) (hp : 4 * p * ((D : ℝ) + 1) ≤ 1)
    (hdep : ∀ i, (dep i).card ≤ D)
    (hlop : ∀ i (S : Finset ι), i ∉ S → Disjoint S (dep i) →
      ((E i ∩ avoid E S).card : ℝ) ≤ p * (avoid E S).card) :
    ∃ ω : Ω, ∀ i, ω ∉ E i := by
  let x : ℝ := 1 / (2 * ((D : ℝ) + 1))
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hden : (0 : ℝ) < 2 * ((D : ℝ) + 1) := by positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxeq : x * (2 * ((D : ℝ) + 1)) = 1 := by
    dsimp [x]
    exact div_mul_cancel₀ 1 (ne_of_gt hden)
  have hxhalf : x ≤ 1 / 2 := by
    dsimp [x]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hx1 : x < 1 := by linarith
  have hDx : (D : ℝ) * x ≤ 1 / 2 := by nlinarith
  have hpow : (1 / 2 : ℝ) ≤ (1 - x) ^ D := by
    have h := one_add_mul_sub_le_pow (a := 1 - x) (by linarith : -1 ≤ 1 - x) D
    nlinarith
  have hp' : p ≤ x * (1 - x) ^ D := by
    calc
      p ≤ 1 / (4 * ((D : ℝ) + 1)) := by
        apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((D : ℝ) + 1))).mpr
        nlinarith
      _ = x * (1 / 2) := by
        dsimp [x]
        field_simp
        norm_num
      _ ≤ x * (1 - x) ^ D := mul_le_mul_of_nonneg_left hpow hx0
  exact exists_avoiding E dep D p x hx0 hx1 hp' hdep hlop

end FiniteLopsidedLLL
