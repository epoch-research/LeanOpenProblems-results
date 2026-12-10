import Submission.E101.Weld.ArithmeticFinish
import Submission.E101.Weld.ArithmeticSecond

/-! # The deterministic two-pass arithmetic method

Covered rows need not be independent random samples. An arbitrary second
template cover in the *same* number field suffices, even if its blocks cut
across the matched first blocks. Charge the missing rows and the incidence
load of exceptional wires, then apply calibration **only to the intersection**.
Neither its catalogue nor its matrix supports are ever added to `S`. -/
namespace E101.Weld.Arithmetic
open Finset Local
open scoped Classical NumberField
universe u v z
noncomputable section
variable {K W P Z τ I σ J : Type*} [Field K] {m : ℕ}

/-- Index by the passing second blocks only. Rows not in their charts
are paid for in `miss`. Overlap is allowed and costs at most overcounting. -/
structure SecondPass (R : Table K W P m) (C : Catalogue σ J K m) (rows : Finset P) (Z : Type*) [Fintype Z]
    (load : ℕ) where
  block : Z → Block C R.q
  chunk : Z → Finset P
  miss : Finset P
  cover : rows ⊆ miss ∪ univ.biUnion chunk
  contains : ∀ z, ∀ p ∈ chunk z, (block z).Covers R p
  load_le : ∀ z, ∀ w ∈ (block z).wires, ((chunk z).filter fun p => R.On p w).card ≤ load

variable [NumberField K] {C : Catalogue σ J K m} {R : Table K W P m} {rows : Finset P} [Fintype Z] {load b : ℕ}

/-- Worst-case deterministic charge; the width or side of a crop never
enters a local field constant. In particular only `#S + #infinite places`
times the **second** cap appears here. -/
def SecondPass.bill (V : SecondPass R C rows Z load) (S : Finset (Prime K)) (b : ℕ) : ℕ :=
  V.miss.card + Fintype.card Z * ((Fintype.card (Places S) * b) * load)

omit [NumberField K] in
private theorem SecondPass.charge (V : SecondPass R C rows Z load) {good : P → Prop} {n : ℕ}
    (pass : ∀ z, ∃ bad : Finset W, bad ⊆ (V.block z).wires ∧ bad.card ≤ n ∧
      ∀ p ∈ V.chunk z, (∀ w, R.On p w → w ∉ bad) → good p) :
    (rows.filter fun p => ¬good p).card ≤ V.miss.card + Fintype.card Z*(n*load) := by
  choose bad sub card ok using pass
  let hit z := (bad z).biUnion fun w => (V.chunk z).filter fun p => R.On p w
  have inc : (rows.filter fun p => ¬good p) ⊆ V.miss ∪ univ.biUnion hit := by
    intro p hp; obtain ⟨hp,fail⟩ := mem_filter.mp hp
    rcases mem_union.mp (V.cover hp) with hm | hm
    · exact mem_union_left _ hm
    · obtain ⟨z,_,hc⟩ := mem_biUnion.mp hm
      by_contra h
      apply fail (ok z p hc ?_)
      intro w used hw; exact h (mem_union_right _ (mem_biUnion.mpr ⟨z,mem_univ _,mem_biUnion.mpr ⟨w,hw,mem_filter.mpr ⟨hc,used⟩⟩⟩))
  have local_le (z) : (hit z).card ≤ n*load := calc
    _ ≤ ∑ w ∈ bad z, ((V.chunk z).filter fun p => R.On p w).card := card_biUnion_le
    _ ≤ ∑ _w ∈ bad z, load := sum_le_sum fun w hw => V.load_le _ _ (sub z hw)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right load (card z)
  apply (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left _ _))
  calc _ ≤ ∑ z, (hit z).card := card_biUnion_le
       _ ≤ ∑ _z : Z, n*load := sum_le_sum fun z _ => local_le z
       _ = _ := by simp

/-- Main finite arithmetic endpoint. The placements in the first pass are
required to match one class **only off** the fixed enlargement `S`. All that is
required of the second pass is its literal charts, a hyperplane cap and
a paid incidence bill. Both the prime set and coefficient menu precede
the wire and row types. The two displayed count bounds imply
`#rows ≤ bill + #menu^4 * #fixed.kept`. -/
theorem two_pass_off [NeZero m] (first : Catalogue τ I K m) (S : Finset (Prime K)) (larger : badPrimes first ⊆ S)
    (second : Catalogue σ J K m) (broad : second.Broad b) :
    ∃ menu : Finset K, 0 ∉ menu ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P),
    (∀ p ∈ rows, R.MatchedOff first S p) → ∀ {Z : Type z} [Fintype Z] {load : ℕ} (V : SecondPass R second rows Z load),
    V.bill S b < rows.card → ∃ core : Finset P, core ⊆ rows ∧
      rows.card ≤ V.bill S b + core.card ∧ Nonempty (Fixed R core menu) := by
  obtain ⟨M,_,blockBound⟩ := second_block S second broad
  obtain ⟨menu,nozero,calibrate⟩ := fixed_off first S larger M
  refine ⟨menu,nozero,?_⟩; intro W P R rows matched Z _ load V paid
  let X w := reading S (R.q w)
  let keep p := R.Controlled X M p
  have count : (rows.filter fun p => ¬keep p).card ≤ V.bill S b := by
    apply V.charge; intro z
    obtain ⟨bad,inc,bd,ok⟩ := blockBound R (V.block z)
    exact ⟨bad,inc,bd,fun p hp => ok p (V.contains z p hp)⟩
  have total := card_filter_add_card_filter_not (s := rows) keep
  have bound : rows.card ≤ V.bill S b + (rows.filter keep).card := by omega
  have someRows : (rows.filter keep).Nonempty := card_pos.mp (by change V.bill S b < rows.card at paid; omega)
  exact ⟨_,filter_subset ..,bound,calibrate R _ someRows (fun p hp => matched p (mem_filter.mp hp).1) X (fun _ hp => (mem_filter.mp hp).2)⟩

/-- The method with exactly the canonical exceptional set. -/
theorem two_pass [NeZero m] (first : Catalogue τ I K m) (second : Catalogue σ J K m) (broad : second.Broad b) :
    ∃ menu : Finset K, 0 ∉ menu ∧ ∀ {W : Type u} {P : Type v} (R : Table K W P m) (rows : Finset P),
    (∀ p ∈ rows, R.Matched first p) → ∀ {Z : Type z} [Fintype Z] {load : ℕ} (V : SecondPass R second rows Z load),
    V.bill (badPrimes first) b < rows.card → ∃ core : Finset P, core ⊆ rows ∧
      rows.card ≤ V.bill (badPrimes first) b + core.card ∧ Nonempty (Fixed R core menu) :=
  two_pass_off first _ (Finset.Subset.refl _) second broad

end
end E101.Weld.Arithmetic
