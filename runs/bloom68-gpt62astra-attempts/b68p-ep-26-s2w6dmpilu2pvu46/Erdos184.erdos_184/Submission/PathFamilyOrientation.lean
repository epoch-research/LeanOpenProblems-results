import Submission.ClustersDefs

/-! Balanced orientations of the incidence blocks. -/
namespace EG.PF
open Finset

/-- Hall's condition by counting the two incidences of every element. -/
private theorem blockSDR {I B : Type*} [Fintype I] [DecidableEq B]
    (blocks : I → Finset B) (hI : ∀ i, (blocks i).card = 2)
    (hB : ∀ b, (univ.filter (fun i => b ∈ blocks i)).card ≤ 2) :
    ∃ f : I → B, Function.Injective f ∧ ∀ i, f i ∈ blocks i := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' blocks).mp
  intro s
  let t := s.biUnion blocks
  let r := fun i b => b ∈ blocks i
  have h : s.card * 2 ≤ t.card * 2 := Finset.card_mul_le_card_mul r (fun i hi => by
    have hs : blocks i ⊆ t := fun b hb => mem_biUnion.mpr ⟨i, hi, hb⟩
    have eq : t.bipartiteAbove r i = blocks i := by ext b; simp [bipartiteAbove, r]; tauto
    rw [eq, hI]) (fun b _ => by
      refine (Finset.card_le_card ?_).trans (hB b)
      intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
  change s.card ≤ t.card
  omega

/-- Pad the incidence graph on `I ⊕ B` with a loop at each block of size one.
The resulting symmetric relation has two neighbors everywhere. A Hall injection
is now surjective; the *unchosen* neighbors also form an injection. -/
private theorem paddedSDR {I B : Type*} [Fintype I] [Fintype B] [DecidableEq B]
    (blocks : I → Finset B) (hi : ∀ i, (blocks i).card = 2)
    (hb : ∀ b, (univ.filter (fun i => b ∈ blocks i)).card ∈ Finset.Icc 1 2) :
    ∃ f : I → B, Function.Injective f ∧ (∀ i, f i ∈ blocks i) ∧
      ∀ i j k, k ∈ blocks i → k ∈ blocks j → k ≠ f i → k ≠ f j → i = j := by
  classical
  let fiber (b : B) := univ.filter (fun i => b ∈ blocks i)
  let nbr : I ⊕ B → Finset (I ⊕ B)
    | .inl i => (∅ : Finset I).disjSum (blocks i)
    | .inr b => (fiber b).disjSum (if (fiber b).card = 1 then {b} else ∅)
  have hsize (x) : (nbr x).card = 2 := by
    cases x with
    | inl i => simp [nbr, hi]
    | inr b =>
      have h : 1 ≤ (fiber b).card ∧ (fiber b).card ≤ 2 := mem_Icc.mp (hb b)
      by_cases h' : (fiber b).card = 1 <;> simp [nbr, h']; omega
  have sym (x y) : x ∈ nbr y ↔ y ∈ nbr x := by
    cases x with
    | inl i => cases y <;> simp [nbr, fiber]
    | inr b =>
      cases y with
      | inl i => simp [nbr, fiber]
      | inr c =>
        by_cases he : b = c
        · subst c; rfl
        · simp only [nbr, inr_mem_disjSum]; split_ifs <;> simp [he, Ne.symm he]
  have hdeg (y) : (univ.filter (fun x => y ∈ nbr x)).card ≤ 2 := by
    have eq : univ.filter (fun x => y ∈ nbr x) = nbr y := by ext; simp [sym y]
    rw [eq, hsize]
  obtain ⟨m, hm, hmN⟩ := blockSDR nbr hsize hdeg
  have hm' := Finite.surjective_of_injective hm
  have hmem (i : I) : ∃ b ∈ blocks i, m (.inl i) = .inr b := by
    have hn := hmN (.inl i)
    cases he : m (.inl i) with
    | inl j => simp [he, nbr] at hn
    | inr b => exact ⟨b, by simpa [he, nbr] using hn, rfl⟩
  choose f hf hmf using hmem
  refine ⟨f, fun i j he => Sum.inl.inj (hm ((hmf i).trans ((congrArg Sum.inr he).trans (hmf j).symm))), hf, ?_⟩
  intro i j k hki hkj hni hnj
  by_contra hne
  obtain ⟨u, hu⟩ := hm' (.inr k)
  have hn : u ∈ nbr (.inr k) := (sym _ _).mpr (hu ▸ hmN u)
  have hn' (a : I) (ha : k ∈ blocks a) : Sum.inl a ∈ nbr (.inr k) := by simp [nbr, fiber, ha]
  have hdiff (a : I) (ha : k ≠ f a) : u ≠ .inl a := by
    rintro rfl; exact ha (Sum.inr.inj (hu.symm.trans (hmf a)))
  have := two_lt_card_iff.mpr ⟨u, .inl i, .inl j, hn, hn' i hki, hn' j hkj,
      hdiff i hni, hdiff j hnj, (fun he => hne (Sum.inl.inj he))⟩
  exact (Nat.not_lt_of_ge (hsize (.inr k)).le) this

/-- Choose one side of each edge. Each block has at most one edge choosing
that block and at most one edge choosing its opposite block. -/
theorem orient {I B : Type*} [Fintype I] [DecidableEq B] (b : I → Bool → B)
    (hne : ∀ i, b i false ≠ b i true)
    (hcap : ∀ k, (univ.filter (fun i => b i false = k ∨ b i true = k)).card ≤ 2) :
    ∃ d : I → Bool, Function.Injective (fun i => b i (d i)) ∧
      Function.Injective (fun i => b i (!(d i))) := by
  classical
  let T : Finset B := univ.biUnion (fun i : I => {b i false, b i true})
  have hT (i : I) (s : Bool) : b i s ∈ T := mem_biUnion.mpr ⟨i, mem_univ _, by cases s <;> simp⟩
  let c (i : I) (s : Bool) : T := ⟨b i s, hT i s⟩
  let blocks (i : I) : Finset T := {c i false, c i true}
  have hc (i) : c i false ≠ c i true := fun he => hne i (congrArg Subtype.val he)
  have hmem (i) (k : T) : k ∈ blocks i ↔ b i false = k.val ∨ b i true = k.val := by
    simp [blocks, c, Subtype.ext_iff, eq_comm]
  obtain ⟨f, hf, fm, hm⟩ := paddedSDR blocks (by simp [blocks, hc]) (fun k => by
    rw [mem_Icc]; refine ⟨?_, ?_⟩
    · apply card_pos.mpr
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp k.property
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, (hmem i k).mpr (by simpa [eq_comm] using hi)⟩⟩
    · simpa only [hmem] using hcap k.val)
  have hd (i : I) : ∃ s, c i s = f i := by
    have := fm i
    rcases mem_insert.mp this with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, (mem_singleton.mp h).symm⟩
  choose d hd using hd
  have oth (i) : c i (!(d i)) ≠ f i := by
    rw [← hd]; cases d i <;> simp [hc, (hc i).symm]
  refine ⟨d, fun i j he => hf ((hd i).symm.trans ((Subtype.ext he).trans (hd j))), ?_⟩
  intro i j he
  have eq : c i (!(d i)) = c j (!(d j)) := Subtype.ext he
  have hcm (a : I) (s : Bool) : c a s ∈ blocks a := by cases s <;> simp [blocks]
  exact hm i j _ (hcm i _) (eq ▸ hcm j _) (oth i) (eq ▸ oth j)

end EG.PF
