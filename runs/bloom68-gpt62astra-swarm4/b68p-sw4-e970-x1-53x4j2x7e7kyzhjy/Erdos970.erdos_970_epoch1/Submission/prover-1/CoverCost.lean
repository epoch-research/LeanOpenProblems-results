import FormalConjecturesUtil

/-! # Minimum cost of covering a finite interval by prime congruence classes

A modulus `p ≥ m` can cover at most one point of `[0,m)`. Thus in minimizing
the number of necessary prime classes, all such moduli can be treated as
individual point repairs. Only the primes less than `m` and their residues
enter the finite optimization.
-/

namespace Erdos970

/-- The positions of `[0,m)` not yet hit by any of the indicated classes. -/
def holes (m : ℕ) (S : Finset ℕ) (r : (p : ℕ) → ZMod p) : Finset ℕ :=
  (Finset.range m).filter (fun i ↦ ∀ p ∈ S, (i : ZMod p) ≠ r p)

@[simp] theorem mem_holes {m i : ℕ} {S : Finset ℕ} {r : (p : ℕ) → ZMod p} :
    i ∈ holes m S r ↔ i < m ∧ ∀ p ∈ S, (i : ZMod p) ≠ r p := by simp [holes]

def smallPrimes (m : ℕ) : Finset ℕ := (Finset.range m).filter Nat.Prime

@[simp] theorem mem_smallPrimes {m p : ℕ} : p ∈ smallPrimes m ↔ p < m ∧ p.Prime := by
  simp [smallPrimes]

private def tabResidues (m : ℕ) (a : Fin m → Fin m) (p : ℕ) : ZMod p :=
  if hp : p < m then ((a ⟨p, hp⟩).val : ZMod p) else 0

/-- Every score attained with primes below `m` is `primes spent + repairs needed`. -/
private def costList (m : ℕ) : Finset ℕ :=
  (((smallPrimes m).powerset).product (Finset.univ : Finset (Fin m → Fin m))).image
    (fun v ↦ v.1.card + (holes m v.1 (tabResidues m v.2)).card)

private theorem costList_nonempty (m : ℕ) : (costList m).Nonempty := by
  apply Finset.Nonempty.image
  exact ⟨(∅, id), by simp⟩

/-- Minimum number of prime congruence classes needed to cover `[0,m)`;
represented as a minimum over an explicitly finite set. -/
def coverCost (m : ℕ) : ℕ := (costList m).min' (costList_nonempty m)

theorem costList_spec (m : ℕ) : ∃ S ⊆ smallPrimes m, ∃ r : (p : ℕ) → ZMod p,
    coverCost m = S.card + (holes m S r).card := by
  obtain ⟨⟨S,a⟩, h, heq⟩ := Finset.mem_image.mp ((costList m).min'_mem (costList_nonempty m))
  exact ⟨S, Finset.mem_powerset.mp (Finset.mem_product.mp h).1, tabResidues m a, heq.symm⟩

theorem coverCost_le_score {m : ℕ} (S : Finset ℕ) (hS : S ⊆ smallPrimes m)
    (r : (p : ℕ) → ZMod p) : coverCost m ≤ S.card + (holes m S r).card := by
  let a : Fin m → Fin m := fun j ↦
    ⟨(r j).val % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩
  have ha (p) (hp : p ∈ S) : tabResidues m a p = r p := by
    obtain ⟨hpm, hprime⟩ := mem_smallPrimes.mp (hS hp)
    have : NeZero p := ⟨hprime.ne_zero⟩
    simp [tabResidues, hpm, a, Nat.mod_eq_of_lt ((r p).val_lt.trans hpm)]
  have hs : holes m S (tabResidues m a) = holes m S r := by
    ext i; simp only [mem_holes]; exact and_congr_right fun _ ↦
      ⟨fun h p hp ↦ ha p hp ▸ h p hp, fun h p hp ↦ (ha p hp).symm ▸ h p hp⟩
  apply Finset.min'_le
  exact Finset.mem_image.mpr ⟨(S,a), by simp [hS], by simp [hs]⟩

/-- Any system with a given score can be completed to a full cover by that
many primes: use an unused prime for each hole. -/
private theorem complete_score {m : ℕ} (S : Finset ℕ) (hS : S ⊆ smallPrimes m)
    (r : (p : ℕ) → ZMod p) :
    ∃ T : Finset ℕ, T.card ≤ S.card + (holes m S r).card ∧ (∀ p ∈ T, p.Prime) ∧
      ∃ η : (p : ℕ) → ZMod p, ∀ i < m, ∃ p ∈ T, (i : ZMod p) = η p := by
  classical
  let f := fun (i : ℕ) ↦ Nat.nth Nat.Prime (m+i)
  have hinj : Function.Injective f := fun _ _ he ↦
    Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime he)
  have hnot (i : ℕ) : f i ∉ S := by
    intro h
    have he := (mem_smallPrimes.mp (hS h)).1
    have := Nat.add_two_le_nth_prime (m+i)
    dsimp [f] at he; omega
  let D := (holes m S r).image f
  refine ⟨S ∪ D, (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _), ?_,
    fun p ↦ if p ∈ S then r p else (Function.invFun f p : ℕ), ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hs | hd
    · exact (mem_smallPrimes.mp (hS hs)).2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
      exact Nat.prime_nth_prime _
  · intro i hi
    by_cases hu : i ∈ holes m S r
    · exact ⟨f i, Finset.mem_union_right _ (Finset.mem_image_of_mem f hu), by
        simp [hnot i, Function.leftInverse_invFun hinj i]⟩
    · simp only [mem_holes, hi, true_and, not_forall, not_not] at hu
      obtain ⟨p, hp, he⟩ := hu
      exact ⟨p, Finset.mem_union_left _ hp, by simpa [hp] using he⟩

/-- After dropping `p ≥ m` from a covering system, the number of holes is at
most the number of dropped primes: no dropped class hits two sites. -/
private theorem score_of_cover {m : ℕ} (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime)
    (r : (p : ℕ) → ZMod p) (h : ∀ i < m, ∃ p ∈ S, (i : ZMod p) = r p) :
    coverCost m ≤ S.card := by
  classical
  let T := S.filter (· < m)
  have hT : T ⊆ S := Finset.filter_subset _ _
  have hprim : T ⊆ smallPrimes m := fun p h ↦ mem_smallPrimes.mpr
    ⟨(Finset.mem_filter.mp h).2, hp _ (hT h)⟩
  let U := holes m T r
  have h' (i : ↥U) : ∃ p ∈ S \ T, (i.val : ZMod p) = r p := by
    have hu := mem_holes.mp i.2
    obtain ⟨p, hps, he⟩ := h i.val hu.1
    exact ⟨p, Finset.mem_sdiff.mpr ⟨hps, fun hpt ↦ hu.2 p hpt he⟩, he⟩
  choose g hg hg' using h'
  have hinj : Function.Injective (fun i : ↥U ↦ (⟨g i, hg i⟩ : ↥(S \ T))) := by
    intro i j heq
    have he : g i = g j := congrArg Subtype.val heq
    have he' : (i.val : ZMod (g j)) = (j.val : ZMod (g j)) := by
      have hgi := hg' i
      rw [he] at hgi
      exact hgi.trans (hg' j).symm
    have hle : m ≤ g j := by
      have hdiff := Finset.mem_sdiff.mp (hg j)
      exact Nat.le_of_not_gt fun hh ↦ hdiff.2 (Finset.mem_filter.mpr ⟨hdiff.1, hh⟩)
    exact Subtype.ext (((ZMod.natCast_eq_natCast_iff _ _ _).mp he').eq_of_lt_of_lt
      ((mem_holes.mp i.2).1.trans_le hle) ((mem_holes.mp j.2).1.trans_le hle))
  have hcount : U.card ≤ (S \ T).card := by simpa using Fintype.card_le_of_injective _ hinj
  have hscore := coverCost_le_score T hprim r
  have heq := Finset.card_sdiff_add_card_eq_card hT
  change coverCost m ≤ T.card + U.card at hscore
  omega

theorem coverCost_le_iff (k m : ℕ) : coverCost m ≤ k ↔
    ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ p ∈ S, p.Prime) ∧
      ∃ r : (p : ℕ) → ZMod p, ∀ i < m, ∃ p ∈ S, (i : ZMod p) = r p := by
  constructor
  · intro hc
    obtain ⟨S, hS, r, heq⟩ := costList_spec m
    obtain ⟨T, hT, hp, η, hη⟩ := complete_score S hS r
    exact ⟨T, hT.trans (heq ▸ hc), hp, η, hη⟩
  · rintro ⟨S, hS, hp, r, h⟩
    exact (score_of_cover S hp r h).trans hS

theorem coverCost_mono : Monotone coverCost := by
  intro m l hml
  obtain ⟨S,hS,hp,r,h⟩ := (coverCost_le_iff _ l).mp le_rfl
  exact (coverCost_le_iff _ _).mpr ⟨S,hS,hp,r,fun i hi ↦ h i (hi.trans_le hml)⟩

end Erdos970
