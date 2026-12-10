import Submission.StarWindowAtomDebt

/-!
# The actual mixed-atom omission debt is at most one per selected center

The parity construction's finite pair table is connected back to the literal
original atoms. Every mixed atom has one original selected interior, and two
mixed atoms with the same center would be the same actual residual pair.
Thus the GLOBAL weighted mixed omission debt is at most `|S|`.
-/
set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
open SimpleGraph
open scoped BigOperators Classical
noncomputable section
namespace StarWindowAtom
variable {V H : Type*} [Fintype V] [DecidableEq V] [DecidableEq H]
variable (G : SimpleGraph V) (S X : Finset V) (home : V → Option H)
variable (B : Atomization G S (retainedCross G S X home) (reservationRow G S X home) (spokeClass X home))

def omittedMixed : Finset B.partition.atoms := Finset.univ.filter fun a => kind G S X home a.val = .mixed

lemma one_kind_mixed (x v y : V) : kind G S X home (.one x v y) = .mixed ↔
    spokeClass X home v x ≠ spokeClass X home v y := by
  simp only [kind]
  split_ifs <;> simp_all

lemma constructed_mixed_pair {a : Shape V} (ha : a ∈ B.partition.atoms) (hk : kind G S X home a = .mixed) :
    ∃ v : S, ∃ p ∈ (B.pairs v).pairs, spokeClass X home v.val p.1 ≠ spokeClass X home v.val p.2 ∧
      a = .one p.1 v.val p.2 := by
  change a ∈ B.reservations.longAtoms ∪ B.reservations.shortAtoms B.pairs at ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
    simp only [Reservations.longAtom, kind] at hk
    split_ifs at hk <;> cases hk
  · obtain ⟨v, p, hp, rfl⟩ := (B.reservations.mem_shortAtoms B.pairs a).mp ha
    exact ⟨v, p, hp, (one_kind_mixed G S X home _ _ _).mp hk, rfl⟩

lemma mixed_weight {a : B.partition.atoms} (ha : a ∈ omittedMixed G S X home B) : a.val.tau = 1 := by
  obtain ⟨v, p, hp, hc, he⟩ := constructed_mixed_pair G S X home B a.property (Finset.mem_filter.mp ha).2
  rw [he]
  rfl

/-- Literal mixed atoms inject into ORIGINAL selected centers. -/
theorem mixed_count : (omittedMixed G S X home B).card ≤ S.card := by
  let D := omittedMixed G S X home B
  have hchoice : ∀ a : D, ∃ v : S, ∃ p ∈ (B.pairs v).pairs,
      spokeClass X home v.val p.1 ≠ spokeClass X home v.val p.2 ∧ a.val.val = .one p.1 v.val p.2 :=
    fun a => constructed_mixed_pair G S X home B a.val.property (Finset.mem_filter.mp a.property).2
  choose v p hp hc he using hchoice
  have hinj : Function.Injective v := by
    intro a b hv
    have hpa : p a ∈ ((B.pairs (v b)).pairs.filter fun z =>
        spokeClass X home (v b).val z.1 ≠ spokeClass X home (v b).val z.2) := by
      rw [← hv]
      exact Finset.mem_filter.mpr ⟨hp a, hc a⟩
    have hpb : p b ∈ ((B.pairs (v b)).pairs.filter fun z =>
        spokeClass X home (v b).val z.1 ≠ spokeClass X home (v b).val z.2) :=
      Finset.mem_filter.mpr ⟨hp b, hc b⟩
    have hpair : p a = p b := (Finset.card_le_one.mp (B.one_mixed (v b))) _ hpa _ hpb
    apply Subtype.ext
    apply Subtype.ext
    rw [he a, he b, hv, hpair]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective v hinj

/-- Exact weights are one; ambient parity therefore gives total debt ≤ |S|. -/
theorem mixed_debt : B.partition.debt (omittedMixed G S X home B) ≤ S.card := by
  have he : B.partition.debt (omittedMixed G S X home B) = (omittedMixed G S X home B).card := by
    unfold Partition.debt
    calc
      _ = ∑ _a ∈ omittedMixed G S X home B, 1 := Finset.sum_congr rfl fun a ha => mixed_weight G S X home B ha
      _ = _ := by simp
  rw [he]
  exact mixed_count G S X home B
end StarWindowAtom
