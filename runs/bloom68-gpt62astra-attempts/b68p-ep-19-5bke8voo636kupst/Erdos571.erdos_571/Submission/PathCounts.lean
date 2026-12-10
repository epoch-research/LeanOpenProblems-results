import Submission.API

/-! # Counts for vertex-sequence walks

Upper bounds allow repeated vertices. For the lower bound we grow injective walks,
then keep the walks whose successive vertices receive their prescribed colors.
-/

namespace TuranReal
open Finset Vec

variable {V : Type}

/-- Taking a contiguous segment preserves the walk condition. -/
theorem walk_seg {G : SimpleGraph V} {l s j : ℕ} {p : Vec V l}
    (hp : Walk G p) (hs : s + j ≤ l) : Walk G (seg s j p) := by
  intro i hi
  rw [atN_seg _ _ _ _ (by omega), atN_seg _ _ _ _ (by omega)]
  exact hp (s + i) (by omega)

namespace Vec

/-- Composition of two segment extractions, provided the inner segment fits. -/
theorem seg_seg {l : ℕ} (p : Vec V l) (s m t j : ℕ) (h : t + j ≤ m) :
    seg t j (seg s m p) = seg (s + t) j p := by
  funext i
  change atN (seg s m p) (t + i.val) = atN p ((s + t) + i.val)
  rw [atN_seg _ _ _ _ (by have := i.isLt; omega), Nat.add_assoc]

/-- Equality of a slice gives pointwise equality throughout its interval. -/
theorem atN_eq_of_seg_eq {l s m i : ℕ} {p q : Vec V l}
    (h : seg s m p = seg s m q) (h₁ : s ≤ i) (h₂ : i ≤ s + m) : atN p i = atN q i := by
  have hk : i - s ≤ m := by omega
  have e := congrArg (fun r : Vec V m => atN r (i - s)) h
  simpa only [atN_seg _ _ _ _ hk, Nat.add_sub_of_le h₁] using e

/-- A prefix and suffix that meet at a position determine the whole vector. -/
theorem eq_of_prefix_suffix {l s : ℕ} {p q : Vec V l}
    (h₁ : seg 0 s p = seg 0 s q) (h₂ : seg s (l - s) p = seg s (l - s) q) : p = q := by
  funext i
  rw [← atN_val p i, ← atN_val q i]
  by_cases hi : i.val ≤ s
  · exact atN_eq_of_seg_eq h₁ (by omega) (by omega)
  · exact atN_eq_of_seg_eq h₂ (by omega) (by have := i.isLt; omega)

private def backwards {j : ℕ} (p : Vec V j) : Vec V j := p ∘ Fin.rev

private theorem atN_backwards {j : ℕ} (p : Vec V j) {i : ℕ} (hi : i ≤ j) :
    atN (backwards p) i = atN p (j - i) := by
  unfold atN backwards Function.comp
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_ofNat, Nat.mod_eq_of_lt (show i < j + 1 by omega),
    Nat.mod_eq_of_lt (show j - i < j + 1 by omega)]
  omega

private theorem walk_backwards {j : ℕ} {G : SimpleGraph V} {p : Vec V j}
    (hp : Walk G p) : Walk G (backwards p) := by
  intro i hi
  rw [atN_backwards _ (by omega), atN_backwards _ (by omega)]
  have e : j - (i + 1) + 1 = j - i := by omega
  simpa only [e] using (hp (j - (i + 1)) (by omega)).symm

end Vec

section Upper
variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {dmax : ℕ}

/-- At most `dmax^j` walks of length `j` start at a given vertex. -/
theorem walk_count_from (hmax : ∀ v, G.degree v ≤ dmax) {j : ℕ} (A : Finset (Vec V j))
    (hwalk : ∀ p ∈ A, Walk G p) {w : V} (hstart : ∀ p ∈ A, atN p 0 = w) :
    A.card ≤ dmax ^ j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, Finset.card_le_one]
    intro p hp q hq
    funext i
    have hi : i.val = 0 := by have := i.isLt; omega
    rw [← atN_val p i, ← atN_val q i, hi, hstart _ hp, hstart _ hq]
  | succ j ih =>
    let P := A.image (seg 0 j)
    have hP : P.card ≤ dmax ^ j := by
      apply ih P
      · intro r hr
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        exact walk_seg (hwalk p hp) (by omega)
      · intro r hr
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
        simpa only [atN_seg _ _ _ _ (Nat.zero_le _), Nat.zero_add] using hstart p hp
    rw [pow_succ']
    refine (Finset.card_le_mul_card_image (f := seg 0 j) A dmax ?_).trans
      (Nat.mul_le_mul_left dmax hP)
    intro r _
    -- All walks in this prefix fiber are distinguished by the last neighbor.
    refine le_trans (Finset.card_le_card_of_injOn (t := G.neighborFinset (atN r j))
      (fun p : Vec V (j + 1) => atN p (j + 1)) ?_ ?_) (hmax _)
    · intro p hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      apply (G.mem_neighborFinset _ _).mpr
      rw [← he, atN_seg _ _ _ _ le_rfl, Nat.zero_add]
      exact hwalk p hp j (by omega)
    · intro p hp q hq he
      have ep := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
      funext i
      rw [← atN_val p i, ← atN_val q i]
      by_cases hi : i.val ≤ j
      · exact atN_eq_of_seg_eq ep (Nat.zero_le _) (by omega)
      · have e : i.val = j + 1 := by have := i.isLt; omega
        rwa [e]

/-- The terminal-vertex version, by reversing the walks. -/
theorem walk_count_to (hmax : ∀ v, G.degree v ≤ dmax) {j : ℕ} (A : Finset (Vec V j))
    (hwalk : ∀ p ∈ A, Walk G p) {w : V} (hend : ∀ p ∈ A, atN p j = w) :
    A.card ≤ dmax ^ j := by
  classical
  have hinj : Function.Injective (backwards : Vec V j → Vec V j) := by
    intro p q h
    funext i
    simpa only [backwards, Function.comp_apply, Fin.rev_rev] using congrFun h i.rev
  rw [← card_image_of_injective A hinj]
  apply walk_count_from hmax _ (w := w)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    exact walk_backwards (hwalk p hp)
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    simpa only [atN_backwards _ (Nat.zero_le _), Nat.sub_zero] using hend p hp

/-- With a middle segment fixed, only the walks extending its two ends must be chosen. -/
theorem extension_count (hmax : ∀ v, G.degree v ≤ dmax) {l j s : ℕ} (hs : s + j ≤ l)
    (q : Vec V j) (A : Finset (Vec V l)) (hwalk : ∀ p ∈ A, Walk G p)
    (hseg : ∀ p ∈ A, seg s j p = q) : A.card ≤ dmax ^ (l - j) := by
  classical
  let P := A.image (seg 0 s)
  let T := A.image (seg (s + j) (l - (s + j)))
  have hP : P.card ≤ dmax ^ s := by
    apply walk_count_to hmax _ (w := atN q 0)
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      exact walk_seg (hwalk _ hp) (by omega)
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      rw [← hseg _ hp, atN_seg _ _ _ _ le_rfl, atN_seg _ _ _ _ (Nat.zero_le _),
        Nat.zero_add, Nat.add_zero]
  have hT : T.card ≤ dmax ^ (l - (s + j)) := by
    apply walk_count_from hmax _ (w := atN q j)
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      exact walk_seg (hwalk _ hp) (by omega)
    · intro r hr
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
      rw [← hseg _ hp, atN_seg _ _ _ _ (Nat.zero_le _), atN_seg _ _ _ _ le_rfl, Nat.add_zero]
  calc
    A.card ≤ (P ×ˢ T).card := by
      apply card_le_card_of_injOn (fun p => (seg 0 s p, seg (s + j) (l - (s + j)) p))
      · intro p hp
        exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      · intro p hp r hr e
        have h₁ := congrArg Prod.fst e
        have h₂ := (hseg _ hp).trans (hseg _ hr).symm
        have h₃ := congrArg Prod.snd e
        funext i
        rw [← atN_val p i, ← atN_val r i]
        by_cases hi : i.val ≤ s
        · exact atN_eq_of_seg_eq h₁ (by omega) (by omega)
        by_cases hi' : i.val ≤ s + j
        · exact atN_eq_of_seg_eq h₂ (by omega) hi'
        · exact atN_eq_of_seg_eq h₃ (by omega) (by have := i.isLt; omega)
    _ = P.card * T.card := card_product _ _
    _ ≤ dmax ^ s * dmax ^ (l - (s + j)) := Nat.mul_le_mul hP hT
    _ = dmax ^ (l - j) := by rw [← pow_add, show s + (l - (s + j)) = l - j by omega]

end Upper

private theorem atN_snoc_of_le {j : ℕ} (p : Vec V j) (x : V) {k : ℕ} (hk : k ≤ j) :
    atN (Fin.snoc p x : Vec V (j + 1)) k = atN p k := by
  let i : Fin (j + 1) := ⟨k, by omega⟩
  calc
    _ = (Fin.snoc p x : Vec V (j + 1)) i.castSucc := atN_val _ i.castSucc
    _ = p i := Fin.snoc_castSucc ..
    _ = _ := (atN_val p i).symm

private theorem walk_snoc {G : SimpleGraph V} {j : ℕ} {p : Vec V j} {x : V}
    (hp : Walk G p) (hx : G.Adj (atN p j) x) : Walk G (Fin.snoc p x : Vec V (j + 1)) := by
  intro k hk
  rw [atN_snoc_of_le p x (by omega)]
  by_cases hk' : k < j
  · rw [atN_snoc_of_le p x (by omega)]
    exact hp k hk'
  · obtain rfl : k = j := by omega
    have hlast : atN (Fin.snoc p x : Vec V (k + 1)) (k + 1) = x :=
      (atN_val _ (Fin.last (k + 1))).trans (Fin.snoc_last ..)
    rwa [hlast]

/-- At each step of the greedy construction, discard the vertices already used by the walk. -/
private theorem greedy_paths [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d b : ℕ)
    (hmin : ∀ v, d ≤ G.degree v) (j : ℕ) (h : b + j ≤ d) :
    ∃ A : Finset (Vec V j), (∀ p ∈ A, Walk G p ∧ Function.Injective p) ∧
      Fintype.card V * b ^ j ≤ A.card := by
  classical
  induction j with
  | zero =>
    refine ⟨univ, ?_, ?_⟩
    · intro p _
      refine ⟨fun i hi => (Nat.not_lt_zero i hi).elim, ?_⟩
      intro i k _
      exact Fin.ext (by have := i.isLt; have := k.isLt; omega)
    · simp [Vec]
  | succ j ih =>
    obtain ⟨A, hA, hsize⟩ := ih (by omega)
    let fresh (p : Vec V j) := G.neighborFinset (atN p j) \ univ.image p
    let E := A.sigma fresh
    let extend (e : Σ _ : Vec V j, V) : Vec V (j + 1) := Fin.snoc e.1 e.2
    have hinj : Function.Injective extend := by
      rintro ⟨p, x⟩ ⟨q, y⟩ he
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.mp he
      rfl
    refine ⟨E.image extend, ?_, ?_⟩
    · intro r hr
      obtain ⟨⟨p, x⟩, he, rfl⟩ := mem_image.mp hr
      obtain ⟨hp, hx⟩ := mem_sigma.mp he
      obtain ⟨hn, hfresh⟩ := mem_sdiff.mp hx
      obtain ⟨hw, hi⟩ := hA _ hp
      refine ⟨walk_snoc hw ((G.mem_neighborFinset _ _).mp hn),
        Fin.snoc_injective_of_injective hi ?_⟩
      rintro ⟨i, e⟩
      exact hfresh (mem_image.mpr ⟨i, mem_univ _, e⟩)
    · rw [card_image_of_injective E hinj]
      change _ ≤ (A.sigma fresh).card
      rw [card_sigma]
      calc
        Fintype.card V * b ^ (j + 1) = (Fintype.card V * b ^ j) * b := by rw [pow_succ, mul_assoc]
        _ ≤ A.card * b := Nat.mul_le_mul_right b hsize
        _ = ∑ _p ∈ A, b := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro p _
          apply le_trans ?_ (le_card_sdiff (univ.image p) (G.neighborFinset (atN p j)))
          have hused : (univ.image p).card ≤ j + 1 := by
            simpa only [card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := p))
          rw [G.card_neighborFinset_eq_degree]
          have := hmin (atN p j)
          omega

/-- A uniform vertex coloring retains at least one `(l+1)^(l+1)`-th of an injective family
in prescribed position colors, for some coloring. -/
theorem partite_subfamily [Fintype V] {l : ℕ} (A : Finset (Vec V l))
    (hinj : ∀ p ∈ A, Function.Injective p) :
    ∃ S : Finset (Vec V l), S ⊆ A ∧ Partite S ∧ A.card ≤ (l + 1) ^ (l + 1) * S.card := by
  classical
  let C := (univ : Finset (V → Fin (l + 1)))
  let R (p : Vec V l) (c : V → Fin (l + 1)) : Prop := ∀ i, c (p i) = i
  let K := (l + 1) ^ (l + 1)
  have hC (p : Vec V l) (hp : p ∈ A) : C.card ≤ K * (C.bipartiteAbove R p).card := by
    -- Record the old colors on p, and overwrite exactly those vertices by the prescribed colors.
    let enc (c : V → Fin (l + 1)) := (c ∘ p, Function.extend p id c)
    have he : Function.Injective enc := by
      intro c c' heq
      funext v
      by_cases h : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := h
        exact congrFun (congrArg Prod.fst heq) i
      · have e := congrFun (congrArg Prod.snd heq) v
        simpa only [enc, Function.extend_apply' id _ _ h] using e
    have hb := Finset.card_le_card_of_injOn (s := C) (t :=
        (univ : Finset (Fin (l + 1) → Fin (l + 1))) ×ˢ (C.bipartiteAbove R p)) enc (by
      intro c _
      refine mem_product.mpr ⟨mem_univ _, (mem_bipartiteAbove R).mpr ⟨mem_univ _, ?_⟩⟩
      intro i
      exact (hinj p hp).extend_apply id c i) he.injOn
    simpa only [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, K] using hb
  -- Double count (walk, coloring) incidences and take a coloring at least as good as the mean.
  have htotal : ∑ _c ∈ C, A.card ≤ ∑ c ∈ C, K * (A.bipartiteBelow R c).card := calc
    ∑ _c ∈ C, A.card = ∑ _p ∈ A, C.card := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ A, K * (C.bipartiteAbove R p).card := sum_le_sum hC
    _ = K * (∑ p ∈ A, (C.bipartiteAbove R p).card) := (mul_sum ..).symm
    _ = K * (∑ c ∈ C, (A.bipartiteBelow R c).card) := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ = _ := mul_sum ..
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (show C.Nonempty from univ_nonempty) htotal
  refine ⟨A.bipartiteBelow R c, filter_subset .., ?_, hc⟩
  intro p hp q hq i k hne heq
  have hi := ((mem_bipartiteBelow R).mp hp).2 i
  have hk := ((mem_bipartiteBelow R).mp hq).2 k
  exact hne (hi.symm.trans ((congrArg c heq).trans hk))

/-- Supply of position-partite walks in a host of minimum degree at least `d`. -/
theorem partite_supply (l : ℕ) : ∃ B d₀ : ℕ, 0 < B ∧ ∀ (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ), d₀ ≤ d → (∀ v, d ≤ G.degree v) →
    ∃ S : Finset (Vec V l), Partite S ∧ (∀ p ∈ S, Walk G p) ∧
      Fintype.card V * d ^ l ≤ B * S.card := by
  refine ⟨2 ^ l * (l + 1) ^ (l + 1), 2 * l, by positivity, ?_⟩
  intro V _ G _ d hd hmin
  let a := d - l
  obtain ⟨A, hA, hcard⟩ := greedy_paths G d a hmin l (by dsimp [a]; omega)
  obtain ⟨S, hSA, hpart, hS⟩ := partite_subfamily A (fun p hp => (hA p hp).2)
  refine ⟨S, hpart, fun p hp => (hA p (hSA hp)).1, ?_⟩
  calc
    Fintype.card V * d ^ l ≤ Fintype.card V * (2 * a) ^ l :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [a]; omega) l)
    _ = 2 ^ l * (Fintype.card V * a ^ l) := by rw [mul_pow]; ac_rfl
    _ ≤ 2 ^ l * ((l + 1) ^ (l + 1) * S.card) := Nat.mul_le_mul_left _ (hcard.trans hS)
    _ = _ := (Nat.mul_assoc ..).symm

end TuranReal
