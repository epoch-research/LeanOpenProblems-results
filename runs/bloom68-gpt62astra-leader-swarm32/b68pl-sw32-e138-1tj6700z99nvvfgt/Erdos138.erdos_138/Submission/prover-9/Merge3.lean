import Submission.DepRowCond

/-! # Global assembly of sparse corrections on the quantized digit fibers -/

open Finset

namespace Erdos138.Merge

variable {I A : Type*} [Fintype I] [DecidableEq I] {k : ℕ}

/-- Time indices lying in a specified row. -/
def fiber (w : Fin k → I) (i : I) : Finset (Fin k) := univ.filter (fun t ↦ w t = i)

/-- Time indices lying on short rows; the threshold `J` is exclusive. -/
def short (w : Fin k → I) (J : ℕ) : Finset (Fin k) :=
  univ.filter fun t ↦ (fiber w (w t)).card < J

/-- Time indices in the rows eligible for modular control for this progression. -/
def safeTimes (w : Fin k → I) (s : Finset I) : Finset (Fin k) := univ.filter fun t ↦ w t ∈ s

/-- There is no large cell. -/
def Nonlong (w : Fin k → I) (L : ℕ) : Prop := ∀ i, (fiber w i).card < L

/-- Reading 0 means the sparse correction bit is on. -/
def mark {H : ℕ} (v : Fin H) : Bool := v.val == 0

/-- A row-specific address, with a dependent column type. -/
@[reducible] def key {Z : I → Type*} (w : Fin k → I) (z : (t : Fin k) → Z (w t))
    (t : Fin k) : Sigma Z := ⟨w t, z t⟩

/-- Color after applying a correction with zero entries of a table. -/
@[reducible] def corrected {Z : I → Type*} {H : ℕ} (w : Fin k → I) (b : Fin k → Bool)
    (z : (t : Fin k) → Z (w t)) (g : (i : I) → Z i → Fin H) (t : Fin k) : Bool :=
  b t ^^ mark (g (w t) (z t))

private theorem card_bad_fiberwise {Z : I → Type*} [∀ i, DecidableEq (Z i)]
    (w : Fin k → I) (z : (t : Fin k) → Z (w t)) (s : Finset (Fin k)) (D : Sigma Z → Bool)
    (hh : ∀ p, (s.filter fun t ↦ key w z t = p).card ≤ 2) :
    (s.filter fun t ↦ D (key w z t)).card ≤ 2 * (((s.image (key w z)).filter fun p ↦ D p).card) := by
  classical
  rw [filter_image]
  apply card_le_mul_card_image
  intro p _
  exact (card_le_card (by intro t ht; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ht).1).1, (mem_filter.mp ht).2⟩ : ((s.filter (fun t ↦ D (key w z t))).filter
    (fun t ↦ key w z t = p)) ⊆ s.filter fun t ↦ key w z t = p)).trans (hh p)

/-- The deterministic middle-stage balance. This lemma only uses the positions in
`safe`, which can include the short singleton fibers. -/
theorem middle_balance {J H : ℕ} (hH : 0 < H) (w : Fin k → I) (b : I → Bool)
    (safe : Finset I) (flip : Fin k → Bool)
    (hbad : (univ \ safeTimes w safe).card ≤ k / 100)
    (hflips : ((safeTimes w safe).filter fun t ↦ flip t).card < 2 * (k / 50))
    (hb : 2*k ≤ 5*(short w J).card → ∀ c : Bool,
      k ≤ 10 * ((short w J).filter fun t ↦ b (w t) = c).card)
    (hmed : ∀ i ∈ safe, J ≤ (fiber w i).card → ∀ c : Bool,
      (fiber w i).card ≤ (32*H) * ((fiber w i).filter fun t ↦ flip t = c).card) :
    ∀ c : Bool, k ≤ (100*H)*((univ : Finset (Fin k)).filter fun t ↦ (b (w t) ^^ flip t) = c).card := by
  classical
  intro c
  let T := (univ : Finset (Fin k)).filter fun t ↦ (b (w t) ^^ flip t) = c
  change k ≤ (100*H)*T.card
  by_cases hs : 2*k ≤ 5*(short w J).card
  · specialize hb hs c
    have hin : ((short w J).filter fun t ↦ b (w t) = c) ⊆
        T ∪ (univ \ safeTimes w safe) ∪ ((safeTimes w safe).filter fun t ↦ flip t) := by
      intro t ht
      have hbc := (mem_filter.1 ht).2
      by_cases hz : t ∈ safeTimes w safe
      · by_cases hft : flip t = true
        · exact mem_union_right _ (mem_filter.2 ⟨hz, hft⟩)
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, by
            have : flip t = false := by cases h : flip t <;> simp_all
            simp [this,hbc]⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨mem_univ _,hz⟩))
    have h := (card_le_card hin).trans (card_union_le ..)
    have hh := card_union_le T (univ \ safeTimes w safe)
    have hk : k ≤ 100*T.card := by omega
    exact hk.trans (Nat.mul_le_mul_right _ (by omega))
  · let U := safe.filter fun i ↦ J ≤ (fiber w i).card
    have hpart : (univ : Finset (Fin k)) ⊆ short w J ∪ (univ \ safeTimes w safe) ∪ safeTimes w U := by
      intro t _
      by_cases hshort : (fiber w (w t)).card < J
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, hshort⟩))
      · by_cases hi : w t ∈ safe
        · exact mem_union_right _ (by simpa [safeTimes,U,hi] using Nat.le_of_not_gt hshort)
        · exact mem_union_left _ (mem_union_right _ (by simp [safeTimes,hi]))
    have hpartc := (card_le_card hpart).trans (card_union_le ..)
    have hpartc' := card_union_le (short w J) (univ \ safeTimes w safe)
    have hhalf : k ≤ 2 * (safeTimes w U).card := by simp only [card_univ,Fintype.card_fin] at hpartc; omega
    have hsumU : ∑ i ∈ U, (fiber w i).card = (safeTimes w U).card :=
      sum_card_fiberwise_eq_card_filter univ U w
    have hsumT : ∑ i ∈ U, (T.filter fun t ↦ w t = i).card ≤ T.card :=
      (sum_card_fiberwise_eq_card_filter T U w).le.trans (card_filter_le ..)
    have hmid : (safeTimes w U).card ≤ (32*H) * T.card := by
      rw [← hsumU]
      calc ∑ i ∈ U, (fiber w i).card ≤ ∑ i ∈ U, (32*H) * (T.filter fun t ↦ w t = i).card := by
              apply sum_le_sum
              intro i hi
              obtain ⟨h1,h2⟩ := mem_filter.mp hi
              have hm := hmed i h1 h2 (b i ^^ c)
              refine hm.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
              intro t ht
              obtain ⟨h3,h4⟩ := mem_filter.mp ht
              have hw := (mem_filter.mp h3).2
              exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [hw,h4]⟩,hw⟩
           _ = _ := (mul_sum ..).symm
           _ ≤ _ := Nat.mul_le_mul_left _ hsumT
    calc k ≤ 2 * (safeTimes w U).card := hhalf
         _ ≤ 2 * ((32*H) * T.card) := Nat.mul_le_mul_left _ hmid
         _ ≤ _ := by ring_nf; omega


/-- A dependent-row conditional sparse table, hitting fewer than `2*v` *times* on each event. -/
theorem exists_sparse_times {Z : I → Type*} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    {H v : ℕ} (hH : 0 < H) (good : (i : I) → Finset (Z i → Fin H))
    (hd : ∀ i, H ^ Fintype.card (Z i) ≤ 2*(good i).card) (E : Finset A)
    (w : A → Fin k → I) (z : (a : A) → (t : Fin k) → Z (w a t))
    (s : A → Finset (Fin k))
    (hmult : ∀ a ∈ E, ∀ p, ((s a).filter fun t ↦ key (w a) (z a) t = p).card ≤ 2)
    (hbudget : E.card * 4^k < H^v) :
    ∃ g : (i : I) → Z i → Fin H, (∀ i, g i ∈ good i) ∧
      ∀ a ∈ E, ((s a).filter fun t ↦ mark (g (w a t) (z a t))).card < 2*v := by
  classical
  let tests (a : A) := (s a).image (key (w a) (z a))
  have hk a : (tests a).card ≤ k := card_image_le.trans (by simpa using (s a).card_le_univ)
  obtain ⟨g,hg,hp⟩ := DepRowCond.exists_sparse_avoid hH good hd E tests k v (fun a _ ↦ hk a) hbudget
  refine ⟨g,hg,fun a ha ↦ ?_⟩
  have hc := card_bad_fiberwise (w a) (z a) (s a) (fun p ↦ mark <| g p.1 p.2) (hmult a ha)
  have he := hp a ha
  simp only [mark,beq_iff_eq] at hc ⊢
  exact hc.trans_lt (Nat.mul_lt_mul_of_pos_left he (by decide))

/-- Choose the two sparse corrections. The front end supplies per-row density and balance on
medium cells, uniform two-to-one address bounds, and a long-cell certificate for the final
row. Then neither color is missing on any event. -/
theorem splice {J L H G : ℕ}
    {Z Y : I → Type*} [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    (hH : 0 < H) (hG : 0 < G) (E : Finset A) (w : A → Fin k → I) (b : I → Bool)
    (z : (a : A) → (t : Fin k) → Z (w a t))
    (y : (a : A) → (t : Fin k) → Y (w a t)) (safe : A → Finset I)
    (goodZ : (i : I) → Finset (Z i → Fin H))
    (goodY : ((i : I) → Z i → Fin H) → (i : I) → Finset (Y i → Fin G))
    (hZ : ∀ i, H ^ Fintype.card (Z i) ≤ 2*(goodZ i).card)
    (hY : ∀ (g : (i : I) → Z i → Fin H), (∀ i, g i ∈ goodZ i) → ∀ i, G ^ Fintype.card (Y i) ≤ 2*(goodY g i).card)
    (hbudgetZ : E.card * 4^k < H^(k/50))
    (hbudgetY : E.card * 4^k < G^(k/(400*H)))
    (hbase : ∀ a ∈ E, Nonlong (w a) L →
      2*k ≤ 5*(short (w a) J).card → ∀ c : Bool,
      k ≤ 10 * ((short (w a) J).filter fun t ↦ b (w a t) = c).card)
    (hbad : ∀ a ∈ E, Nonlong (w a) L → (univ \ safeTimes (w a) (safe a)).card ≤ k/100)
    (hmultZ : ∀ a ∈ E, Nonlong (w a) L → ∀ p : Sigma Z, p.1 ∈ safe a →
      (univ.filter fun t ↦ key (w a) (z a) t = p).card ≤ 2)
    (hmultY : ∀ a ∈ E, Nonlong (w a) L → ∀ p : Sigma Y,
      (univ.filter fun t ↦ key (w a) (y a) t = p).card ≤ 2)
    (hmed : ∀ (g : (i : I) → Z i → Fin H), (∀ i, g i ∈ goodZ i) → ∀ a ∈ E, Nonlong (w a) L → ∀ i ∈ safe a,
      J ≤ (fiber (w a) i).card → ∀ c : Bool, (fiber (w a) i).card ≤ (32*H) *
      ((fiber (w a) i).filter fun t ↦ mark (g (w a t) (z a t)) = c).card)
    (hlong : ∀ (g : (i : I) → Z i → Fin H), (∀ i, g i ∈ goodZ i) → ∀ (f : (i : I) → Y i → Fin G), (∀ i, f i ∈ goodY g i) → ∀ a ∈ E,
      ¬ Nonlong (w a) L → ∀ c : Bool, ∃ t, corrected (w a)
        (corrected (w a) (b ∘ w a) (z a) g) (y a) f t = c) :
    ∃ (g : (i : I) → Z i → Fin H) (f : (i : I) → Y i → Fin G),
      ∀ a ∈ E, ∀ c : Bool, ∃ t, corrected (w a)
        (corrected (w a) (b ∘ w a) (z a) g) (y a) f t = c := by
  classical
  let En := E.filter fun a ↦ Nonlong (w a) L
  have hen a (ha : a ∈ En) := mem_filter.mp ha
  have hcard : En.card ≤ E.card := card_filter_le ..
  have hZmul (a: A) (ha : a ∈ En) (p : Sigma Z) : ((safeTimes (w a) (safe a)).filter (fun t ↦ key (w a) (z a) t = p)).card ≤ 2 := by
    obtain ⟨ha,hn⟩ := hen a ha
    by_cases h : p.1 ∈ safe a
    · refine (card_le_card ?_).trans (hmultZ a ha hn p h)
      intro t ht; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    · have hz : ((safeTimes (w a) (safe a)).filter fun t ↦ key (w a) (z a) t = p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        have hy := (mem_filter.mp (mem_filter.mp ht).1).2
        exact h (congrArg Sigma.fst (mem_filter.mp ht).2 ▸ hy)
      simp [hz]
  obtain ⟨g,hg,hZfew⟩ := exists_sparse_times hH goodZ hZ En w z
    (fun a ↦ safeTimes (w a) (safe a)) hZmul
    ((Nat.mul_le_mul_right _ hcard).trans_lt hbudgetZ)
  obtain ⟨f,hf,hYfew⟩ := exists_sparse_times hG (goodY g) (hY g hg) En w y
    (fun _ ↦ univ) (fun a h ↦ hmultY a (hen a h).1 (hen a h).2)
    ((Nat.mul_le_mul_right _ hcard).trans_lt hbudgetY)
  refine ⟨g,f,fun a ha c ↦ ?_⟩
  by_cases hn : Nonlong (w a) L
  · have ha' : a ∈ En := mem_filter.mpr ⟨ha,hn⟩
    let B := corrected (w a) (b ∘ w a) (z a) g
    have hh : k ≤ (100*H) * (univ.filter fun t ↦ B t = c).card :=
      middle_balance hH (w a) b (safe a) (fun t ↦ mark (g (w a t) (z a t))) (hbad a ha hn)
        (hZfew a ha') (hbase a ha hn) (hmed g hg a ha hn) c
    have he := hYfew a ha'
    have hl : 2*(k/(400*H)) ≤ (univ.filter fun t ↦ B t = c).card := by
      apply Nat.le_of_mul_le_mul_left (c := 100*H) _ (by omega)
      refine le_trans ?_ hh
      have d := Nat.div_mul_le_self k (400*H)
      calc (100*H)*(2*(k/(400*H))) ≤ (k/(400*H))*(400*H) := by ring_nf; omega
           _ ≤ k := d
    have hs : ¬ ((univ.filter fun t ↦ B t = c) ⊆
        (univ.filter fun t ↦ mark (f (w a t) (y a t)))) := fun h ↦ (not_le_of_gt (he.trans_le hl)) (card_le_card h)
    obtain ⟨t,ht,hu⟩ := not_subset.mp hs
    have hft : mark (f (w a t) (y a t)) = false := by
      simpa using hu
    exact ⟨t, by simpa only [corrected, hft,Bool.xor_false] using (mem_filter.mp ht).2⟩
  · exact hlong g hg f hf a ha hn c

end Erdos138.Merge
#print axioms Erdos138.Merge.splice
