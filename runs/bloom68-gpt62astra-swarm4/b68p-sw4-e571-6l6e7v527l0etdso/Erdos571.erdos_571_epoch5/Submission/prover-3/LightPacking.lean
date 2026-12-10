import FormalConjecturesUtil

/-! # Separating and packing finite families of path copies

Only the branch and interior vertex maps enter these bounds. Neither a graph
structure nor finiteness of the ambient vertex type is required.
-/

namespace Erdos571.LightPack

open Finset Function

variable {C V : Type*} {m U W : ℕ}

/-- Double-count partial colorings. Each copy prescribes colors on at most `d`
vertices, so at least one coloring satisfies a `3^(-d)` fraction of the copies. -/
private theorem color_constraints (T : Finset C) (A : C → Finset V) (target : C → V → Fin 3)
    (d : ℕ) (hA : ∀ c ∈ T, (A c).card ≤ d) :
    ∃ (S : Finset C) (χ : V → Fin 3), S ⊆ T ∧ T.card ≤ S.card * 3 ^ d ∧
      ∀ c ∈ S, ∀ v ∈ A c, χ v = target c v := by
  classical
  let D := T.biUnion A
  let P := D.pi (fun _ => (univ : Finset (Fin 3)))
  let F (c : C) := D.pi (fun v => if v ∈ A c then {target c v} else univ)
  let good (f : ∀ v ∈ D, Fin 3) := T.filter fun c => f ∈ F c
  have hP : P.card = 3 ^ D.card := by simp [P]
  have hne : P.Nonempty := by simp [P]
  obtain ⟨f, _, hmax⟩ := P.exists_max_image (fun g => (good g).card) hne
  have hcount : T.card * 3 ^ (D.card - d) ≤ P.card * (good f).card := by
    apply card_mul_le_card_mul (fun c g => g ∈ F c) _ hmax
    intro c hc
    have hF : (F c).card = 3 ^ (D \ A c).card := by
      simp only [F, card_pi, apply_ite card, card_singleton, card_univ, Fintype.card_fin]
      rw [prod_ite (fun _ => (1 : ℕ)) (fun _ => 3)]
      simp [sdiff_eq_filter]
    calc
      3 ^ (D.card - d) ≤ (F c).card := by
        rw [hF]
        have := card_le_card_sdiff_add_card (s := D) (t := A c)
        have := hA c hc
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (P.bipartiteAbove (fun c g => g ∈ F c) c).card := by
        apply card_le_card
        exact fun g hg => mem_filter.mpr ⟨mem_pi.mpr (fun _ _ => mem_univ _), hg⟩
  let χ (v : V) : Fin 3 := if h : v ∈ D then f v h else 0
  refine ⟨good f, χ, filter_subset _ _, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := 3 ^ (D.card - d)) _ (by positivity)
    calc
      _ ≤ P.card * (good f).card := hcount
      _ ≤ (3 ^ (D.card - d) * 3 ^ d) * (good f).card := by
        rw [hP, ← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = _ := by ac_rfl
  · intro c hc v hv
    obtain ⟨hcT, hfc⟩ := mem_filter.mp hc
    have hvD : v ∈ D := mem_biUnion.mpr ⟨c, hcT, hv⟩
    have hfv := mem_pi.mp hfc v hvD
    simpa [χ, hvD, hv] using hfv

/-- Keep copies whose left, right and interior vertices have colors `0,1,2`
respectively. The loss is at most `3^(m+2)`, even if the interiors repeat. -/
theorem exists_three_coloring (T : Finset C) (l r : C → V) (w : C → Fin m → V)
    (hlr : ∀ c ∈ T, l c ≠ r c) (hwl : ∀ c ∈ T, ∀ i, w c i ≠ l c)
    (hwr : ∀ c ∈ T, ∀ i, w c i ≠ r c) :
    ∃ (S : Finset C) (χ : V → Fin 3), S ⊆ T ∧ T.card ≤ S.card * 3 ^ (m + 2) ∧
      ∀ c ∈ S, χ (l c) = 0 ∧ χ (r c) = 1 ∧ ∀ i, χ (w c i) = 2 := by
  classical
  let A (c : C) := insert (l c) (insert (r c) (univ.image (w c)))
  let target (c : C) (v : V) : Fin 3 := if v = l c then 0 else if v = r c then 1 else 2
  obtain ⟨S, χ, hST, hcard, hχ⟩ := color_constraints T A target (m + 2) (by
    intro c _
    have hw : (univ.image (w c)).card ≤ m := by simpa using (card_image_le (s := univ) (f := w c))
    have hr := card_insert_le (r c) (univ.image (w c))
    have hl := card_insert_le (l c) (insert (r c) (univ.image (w c)))
    dsimp [A]
    omega)
  refine ⟨S, χ, hST, hcard, fun c hc => ⟨?_, ?_, fun i => ?_⟩⟩
  · simpa [target] using hχ c hc (l c) (by simp [A])
  · simpa [target, (hlr c (hST hc)).symm] using hχ c hc (r c) (by simp [A])
  · simpa [target, hwl c (hST hc) i, hwr c (hST hc) i] using hχ c hc (w c i) (by simp [A])

/-- Pick a copy and discard its entire conflict neighborhood, including itself. -/
private theorem greedy (T : Finset C) (bad : C → C → Prop) [DecidableRel bad]
    (self : ∀ a, bad a a) (symm : ∀ {a b}, bad a b → bad b a)
    (K : ℕ) (hK : ∀ a, (T.filter (bad a)).card ≤ K) :
    ∃ S ⊆ T, T.card ≤ S.card * K ∧ (S : Set C).Pairwise (fun a b => ¬ bad a b) := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    obtain rfl | ⟨a, ha⟩ := T.eq_empty_or_nonempty
    · exact ⟨∅, by simp, by simp, by simp⟩
    let R := T.filter fun b => ¬ bad a b
    have hRT : R ⊂ T := filter_ssubset.mpr ⟨a, ha, not_not.mpr (self a)⟩
    obtain ⟨S, hSR, hk, hS⟩ := ih R hRT (fun b =>
      (card_le_card (filter_subset_filter (bad b) hRT.subset)).trans (hK b))
    have hn {b} (hb : b ∈ S) : ¬ bad a b := (mem_filter.mp (hSR hb)).2
    have haS : a ∉ S := fun h => hn h (self a)
    refine ⟨insert a S, insert_subset ha (hSR.trans hRT.subset), ?_, ?_⟩
    · rw [card_insert_of_notMem haS, Nat.add_mul, one_mul]
      have he : (T.filter (bad a)).card + R.card = T.card := card_filter_add_card_filter_not _
      exact he.symm.le.trans ((Nat.add_le_add (hK a) hk).trans_eq (Nat.add_comm ..))
    · rw [coe_insert, Set.pairwise_insert]
      exact ⟨hS, fun _ hb _ => ⟨hn hb, fun h => hn hb (symm h)⟩⟩

/-- The `+1` keeps the factor positive even for zero multiplicity bounds. -/
def packingFactor (m U W : ℕ) : ℕ := 3 ^ (m + 2) * (U + m * m * W + 1)

lemma packingFactor_pos (m U W : ℕ) : 0 < packingFactor m U W := by
  unfold packingFactor
  positivity

/-- A graph-independent packing of paths with bounded multiplicities. Endpoint
pairs and *all* interior slots are injective on the indicated domains. The three
disjointness conclusions concern the unions over the whole packing, not just
the vertices of a single copy. -/
theorem exists_packing [DecidableEq V] (T : Finset C) (l r : C → V) (w : C → Fin m → V)
    (hlr : ∀ c ∈ T, l c ≠ r c) (hwl : ∀ c ∈ T, ∀ i, w c i ≠ l c)
    (hwr : ∀ c ∈ T, ∀ i, w c i ≠ r c) (hw : ∀ c ∈ T, Injective (w c))
    (hU : ∀ x y, (T.filter (fun c => l c = x ∧ r c = y)).card ≤ U)
    (hW : ∀ (i : Fin m) z, (T.filter (fun c => w c i = z)).card ≤ W) :
    ∃ S : Finset C, S ⊆ T ∧ T.card ≤ S.card * packingFactor m U W ∧
      Set.InjOn (fun c => (l c, r c)) (S : Set C) ∧
      Injective (fun p : ↥S × Fin m => w p.1.val p.2) ∧
      Disjoint (S.image l) (S.image r) ∧
      Disjoint (S.image l) (S.biUnion fun c => univ.image (w c)) ∧
      Disjoint (S.image r) (S.biUnion fun c => univ.image (w c)) := by
  classical
  obtain ⟨P, χ, hPT, hPcard, hχ⟩ := exists_three_coloring T l r w hlr hwl hwr
  let bad (a b : C) := (l b = l a ∧ r b = r a) ∨ ∃ i j, w b j = w a i
  have self (a) : bad a a := Or.inl ⟨rfl, rfl⟩
  have symm {a b} : bad a b → bad b a := by
    rintro (⟨h, h'⟩ | ⟨i, j, h⟩)
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · exact Or.inr ⟨j, i, h.symm⟩
  have hK (a) : (P.filter (bad a)).card ≤ U + m * m * W := by
    let X := T.filter fun b => l b = l a ∧ r b = r a
    let B (ij : Fin m × Fin m) := T.filter fun b => w b ij.2 = w a ij.1
    have hsub : P.filter (bad a) ⊆ X ∪ univ.biUnion B := by
      intro b hb
      obtain ⟨hbP, he | ⟨i, j, he⟩⟩ := mem_filter.mp hb
      · exact mem_union_left _ (mem_filter.mpr ⟨hPT hbP, he⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨(i, j), mem_univ _, mem_filter.mpr ⟨hPT hbP, he⟩⟩)
    calc
      _ ≤ (X ∪ univ.biUnion B).card := card_le_card hsub
      _ ≤ X.card + (univ.biUnion B).card := card_union_le _ _
      _ ≤ U + ∑ ij, (B ij).card := Nat.add_le_add (hU (l a) (r a)) card_biUnion_le
      _ ≤ U + m * m * W := by
        apply Nat.add_le_add_left
        simpa using univ.sum_le_card_nsmul (fun ij => (B ij).card) W (fun ij _ => hW ij.2 (w a ij.1))
  obtain ⟨S, hSP, hScard, hfree⟩ := greedy P bad self symm _ hK
  have hST := hSP.trans hPT
  have hL {v} (hv : v ∈ S.image l) : χ v = 0 := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact (hχ c (hSP hc)).1
  have hR {v} (hv : v ∈ S.image r) : χ v = 1 := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact (hχ c (hSP hc)).2.1
  have hI {v} (hv : v ∈ S.biUnion fun c => univ.image (w c)) : χ v = 2 := by
    obtain ⟨c, hc, hv'⟩ := mem_biUnion.mp hv
    obtain ⟨i, _, rfl⟩ := mem_image.mp hv'
    exact (hχ c (hSP hc)).2.2 i
  refine ⟨S, hST, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      T.card ≤ P.card * 3 ^ (m + 2) := hPcard
      _ ≤ (S.card * (U + m * m * W + 1)) * 3 ^ (m + 2) := by
        exact Nat.mul_le_mul_right _ (hScard.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      _ = S.card * packingFactor m U W := by unfold packingFactor; ac_rfl
  · intro a ha b hb he
    by_contra h
    exact hfree ha hb h (Or.inl ⟨(congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩)
  · rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ he
    change w a i = w b j at he
    by_cases hab : a = b
    · subst b
      obtain rfl := hw a (hST ha) he
      rfl
    · exact False.elim (hfree ha hb hab (Or.inr ⟨i, j, he.symm⟩))
  · exact disjoint_left.mpr fun _ h₀ h₁ => (by decide : (0 : Fin 3) ≠ 1) ((hL h₀).symm.trans (hR h₁))
  · exact disjoint_left.mpr fun _ h₀ h₂ => (by decide : (0 : Fin 3) ≠ 2) ((hL h₀).symm.trans (hI h₂))
  · exact disjoint_left.mpr fun _ h₁ h₂ => (by decide : (1 : Fin 3) ≠ 2) ((hR h₁).symm.trans (hI h₂))

end Erdos571.LightPack
