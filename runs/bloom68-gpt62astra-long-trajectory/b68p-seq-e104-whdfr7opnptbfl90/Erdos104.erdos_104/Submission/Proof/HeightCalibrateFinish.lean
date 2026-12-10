import Submission.Proof.HeightCalibrateGrow

namespace HeightCalibrate.Slots
open Finset
noncomputable section
open scoped Classical
variable {I E : Type*} {T : Slots I E} {S : Finset E} {d t s : ℕ} (P : T.Parent S d t s)

/-- Two different sites in the matching of *each* surviving owner. Erasures are
not deletions of bars: `C` here is the full cleaned table. -/
theorem Parent.owner_pair {X K : Finset I} {l : ℕ} (rest : (P.V X \ K).card ≤ l)
    (room : 2*l+2*X.card+1 ≤ s) {c : I} (hc : c ∈ (P.C X).image T.p) :
    ∃ e ∈ fib (T.inner (P.C X) K) T.p c, ∃ f ∈ fib (T.inner (P.C X) K) T.p c, e ≠ f := by
  let A := fib (P.C X) T.p c; let U := P.V X \ K
  let G := fib (T.inner (P.C X) K) T.p c
  have h := cover₂ (S := A \ G) (A := A.filter (T.q · ∈ U)) (B := A.filter (T.r · ∈ U)) (by
    intro e he; obtain ⟨ha,ng⟩ := mem_sdiff.mp he; have hh := mem_filter.mp ha; have inside := P.inside hh.1
    simp_all [U,G,inner,fib]; tauto)
  have a := filter_price (T.owner_q (P.C X) c) U; have b := filter_price (T.owner_r (P.C X) c) U
  have sub : G ⊆ A := filter_subset_filter _ (filter_subset ..)
  have eq := card_sdiff_add_card_eq_card sub; have many := P.busyC hc
  change s < A.card + _ at many; change U.card ≤ l at rest
  apply one_lt_card.mp; change 1 < G.card; dsimp only [A] at *; omega

/-- For every primary, two surviving marks with its *other* primary known. -/
theorem Parent.primary_pair {X K : Finset I} {l : ℕ} (rest : (P.V X \ K).card ≤ l)
    (room : l+2*X.card+2 ≤ d) {v : I} (hv : v ∈ P.V X) :
    let A := (T.star (P.C X) v).filter (T.other v · ∈ K)
    ∃ e ∈ A, ∃ f ∈ A, e ≠ f := by
  let A := T.star (P.C X) v; let U := P.V X \ K
  have h := cover₂ (S := A) (A := A.filter (T.other v · ∈ K)) (B := A.filter (T.other v · ∈ U)) (by
    intro e he; have inc := P.inside (mem_filter.mp he).1
    have ho : T.other v e ∈ P.V X := by dsimp [other]; split <;> tauto
    by_cases hk : T.other v e ∈ K <;> simp_all [U])
  have a := filter_price (T.inj_other v (P.C X)) U; have many := P.degreeC hv
  apply one_lt_card.mp; change 1 < (A.filter _).card; change d ≤ A.card + _ at many
  change U.card ≤ l at rest; dsimp only [A] at *; omega

/-- A genuine top-k erasure with ties allowed. The maximum on the un-erased side
is attained; *every* erased side dominates it. -/
theorem quantile (S : Finset E) (w : E → ℕ) (k : ℕ) (hk : k < S.card) :
    ∃ Z ⊆ S, Z.card = k ∧ ∃ j, (∃ e ∈ S \ Z, w e = j) ∧
      (∀ e ∈ S \ Z, w e ≤ j) ∧ ∀ e ∈ Z, j ≤ w e := by
  induction k generalizing S with
  | zero =>
    obtain ⟨e,he,h⟩ := S.exists_max_image w (card_pos.mp hk)
    exact ⟨∅,empty_subset _,rfl,w e,⟨e,by simpa, rfl⟩,by simpa using h,by simp⟩
  | succ k ih =>
    obtain ⟨e,he,high⟩ := S.exists_max_image w (card_pos.mp (by omega))
    have sz := card_erase_of_mem he
    obtain ⟨Z,sub,card,j,⟨f,hf,eq⟩,lo,hi⟩ := ih (S.erase e) (by omega)
    have ne : e ∉ Z := fun h => (mem_erase.mp (sub h)).1 rfl
    have rest : S \ insert e Z = S.erase e \ Z := by ext i; simp; tauto
    refine ⟨insert e Z,insert_subset he (sub.trans (erase_subset ..)),by simp [ne,card],j,⟨f,rest ▸ hf,eq⟩,rest ▸ lo,?_⟩
    intro i h; rcases mem_insert.mp h with rfl|h
    · rw [← eq]; exact high f (mem_erase.mp (mem_sdiff.mp hf).1).2
    · exact hi _ h
end
end HeightCalibrate.Slots
