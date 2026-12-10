import Submission.Framework

/-! # Counting lemmas for the light-path argument -/

namespace E571.Light

/-- Pin one value of a key (in the application, an ordered pair of vertices). -/
theorem pin_key {P Z : Type} [Fintype Z] [Nonempty Z] (A : Finset P) (key : P → Z) :
    ∃ z : Z, ∃ S : Finset P, S ⊆ A ∧ (∀ p ∈ S, key p = z) ∧
      A.card ≤ Fintype.card Z * S.card := by
  classical
  let S (z : Z) := A.filter fun p => key p = z
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun z => (S z).card) Finset.univ_nonempty
  refine ⟨z, S z, Finset.filter_subset _ _, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  calc A.card = ∑ x, (S x).card := Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
       _ ≤ ∑ _x : Z, (S z).card := Finset.sum_le_sum hz
       _ = _ := by simp

/-- Some labeling is a left inverse simultaneously for at least a `1 / |I|^|I|`
fraction of the sequences. To count the labelings of a single sequence, overwrite
its labels in an arbitrary coloring and record just the overwritten labels. -/
theorem label_many {V I : Type} [Fintype V] [Fintype I] [Nonempty I]
    (A : Finset (I → V)) (hinj : ∀ p ∈ A, Function.Injective p) :
    ∃ c : V → I, ∃ S : Finset (I → V), S ⊆ A ∧
      (∀ p ∈ S, Function.LeftInverse c p) ∧ A.card ≤ Fintype.card I ^ Fintype.card I * S.card := by
  classical
  let colors (p : I → V) := Finset.univ.filter (fun c : V → I => Function.LeftInverse c p)
  let pathsOf (c : V → I) := A.filter (fun p => Function.LeftInverse c p)
  have hcount (p : I → V) (hp : p ∈ A) :
      Fintype.card (V → I) ≤ Fintype.card (I → I) * (colors p).card := by
    let setLabels (c : V → I) (v : V) := if v ∈ Set.range p then Function.invFun p v else c v
    have hfix (c : V → I) : setLabels c ∈ colors p := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      simpa [setLabels] using Function.leftInverse_invFun (hinj p hp) i
    let encode (c : V → I) : (I → I) × ↥(colors p) := (c ∘ p, ⟨setLabels c, hfix c⟩)
    have henc : Function.Injective encode := by
      intro c d h
      have h₁ : c ∘ p = d ∘ p := congrArg Prod.fst h
      have h₂ : setLabels c = setLabels d := congrArg (fun t => t.2.val) h
      funext v
      by_cases hv : v ∈ Set.range p
      · obtain ⟨i, rfl⟩ := hv
        exact congrFun h₁ i
      · simpa only [setLabels, if_neg hv] using congrFun h₂ v
    simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective encode henc
  obtain ⟨c, _, hc⟩ := Finset.univ.exists_max_image (fun c => (pathsOf c).card) Finset.univ_nonempty
  refine ⟨c, pathsOf c, Finset.filter_subset _ _, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hswap : ∑ p ∈ A, (colors p).card = ∑ d, (pathsOf d).card := by
    simp only [colors, pathsOf, Finset.card_filter]
    exact Finset.sum_comm
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card (V → I)) _ Fintype.card_pos
  calc A.card * Fintype.card (V → I) = ∑ _p ∈ A, Fintype.card (V → I) := by simp
       _ ≤ ∑ p ∈ A, Fintype.card (I → I) * (colors p).card := Finset.sum_le_sum hcount
       _ = Fintype.card (I → I) * ∑ d, (pathsOf d).card := by rw [← Finset.mul_sum, hswap]
       _ ≤ Fintype.card (I → I) * ∑ _d : V → I, (pathsOf c).card :=
         Nat.mul_le_mul_left _ (Finset.sum_le_sum hc)
       _ = _ := by simp [mul_comm, mul_left_comm]

/-- A maximal packing covers the starting set by the conflict blocks around its members. -/
theorem pack_blocks {P : Type} (A : Finset P) (block : P → Finset P) (B : ℕ)
    (hself : ∀ p ∈ A, p ∈ block p)
    (hsymm : ∀ p ∈ A, ∀ q ∈ A, p ∈ block q → q ∈ block p) (hB : ∀ p ∈ A, (block p).card ≤ B) :
    ∃ T : Finset P, T ⊆ A ∧ (∀ p ∈ T, ∀ q ∈ T, q ∈ block p → p = q) ∧
      A.card ≤ B * T.card := by
  classical
  let independent (T : Finset P) := ∀ p ∈ T, ∀ q ∈ T, q ∈ block p → p = q
  let candidates := A.powerset.filter independent
  have h0 : ∅ ∈ candidates := by simp [candidates, independent]
  obtain ⟨T, hT, hmax⟩ := candidates.exists_max_image Finset.card ⟨_, h0⟩
  obtain ⟨hsub, hind⟩ : T ⊆ A ∧ independent T := by simpa [candidates] using hT
  refine ⟨T, hsub, hind, ?_⟩
  have hcov : A ⊆ T.biUnion block := by
    intro x hx
    by_contra hmiss
    have hnone : ∀ p ∈ T, x ∉ block p := fun p hp h => hmiss (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
    have hxT : x ∉ T := fun h => hnone x h (hself x hx)
    have hi : independent (insert x T) := by
      intro p hp q hq hr
      rcases Finset.mem_insert.mp hp with hp' | hp' <;> rcases Finset.mem_insert.mp hq with hq' | hq'
      · exact hp'.trans hq'.symm
      · subst p; exact (hnone q hq' (hsymm q (hsub hq') x hx hr)).elim
      · subst q; exact (hnone p hp' hr).elim
      · exact hind p hp' q hq' hr
    have hm := hmax (insert x T) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), hi⟩)
    simp [Finset.card_insert_of_notMem hxT] at hm
  calc A.card ≤ (T.biUnion block).card := Finset.card_le_card hcov
       _ ≤ ∑ p ∈ T, (block p).card := Finset.card_biUnion_le
       _ ≤ ∑ _p ∈ T, B := Finset.sum_le_sum fun p hp => hB p (hsub hp)
       _ = _ := by simp [mul_comm]

end E571.Light
