import Submission.UpperInterface

namespace Erdos571.Lift
open Finset

/-- A row with fixed first vertex is determined by its suffix starting at index one. -/
private theorem eq_of_first_and_suffix {V : Type} {j : ℕ} (hj : 1 ≤ j)
    {p q : Row V j} (hf : p.first = q.first)
    (hs : p.sub 1 (j - 1) (by omega) = q.sub 1 (j - 1) (by omega)) : p = q := by
  funext i
  by_cases hi : i.val = 0
  · have hi₀ : i = 0 := Fin.ext hi
    simpa only [hi₀, Row.first] using hf
  · have hindex : 1 + (i.val - 1) = i.val := by omega
    simpa [Row.sub, hindex] using congrFun hs (⟨i.val - 1, by omega⟩ : Fin (j - 1 + 1))

open scoped Classical in
/-- If a dense endpoint relation at the second vertex would give a forbidden rich block,
there can be few rich rows whose suffixes lie in an endpoint-bounded path family.
The block constant `C` is chosen independently of the richness threshold `L`. -/
theorem heavy_sparse
    (first_bound : ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (δ t : ℕ), (∀ v, G.degree v ≤ δ) → ∀ u : V,
      ((Row.paths G t).filter fun p => p.first = u).card ≤ δ ^ t)
    (common_neigh : ∀ A B : ℕ, ∃ C d₀ : ℕ, ∀ {V : Type} [DecidableEq V]
      (X Y : Finset V) (R : V → V → Prop) [DecidableRel R] (d n : ℕ),
      d₀ ≤ d → d₀ ≤ n → X.card ≤ d → Y.card ≤ n →
      d * n ≤ B * ((X.product Y).filter fun p => R p.1 p.2).card →
      ∃ X₀ Y₀ : Finset V, A ≤ X₀.card ∧ n ≤ C * Y₀.card ∧ X₀ ⊆ X ∧ Y₀ ⊆ Y ∧
        Disjoint X₀ Y₀ ∧ (∀ x ∈ X₀, ∀ y ∈ Y₀, R x y))
    (j K S M A : ℕ) (hj : 2 ≤ j) (hK : 1 ≤ K) (hS : 1 ≤ S) :
    ∃ C : ℕ, ∀ L : ℕ, ∃ D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ K * D) →
      BlockForbidden G j A C L (K * D) → ∀ (B : Finset (Row V j)) (P : Finset (Row V (j - 1))),
      B ⊆ Row.paths G j → (∀ p ∈ B, Rich G j L p.first p.last) →
      (∀ p ∈ B, p.sub 1 (j - 1) (by omega) ∈ P) → P ⊆ Row.paths G (j - 1) →
      (∀ x y : V, (P.filter fun p => p.first = x ∧ p.last = y).card ≤ M) →
      S * B.card ≤ Fintype.card V * D ^ j := by
  obtain ⟨C, d₀, hcn⟩ := common_neigh A (S * K ^ j * M)
  refine ⟨C, fun L => ⟨d₀, ?_⟩⟩
  intro V _ G _ D hD hdeg hforbid B P hB hrich htail hP hends
  have hd : d₀ ≤ K * D := hD.trans (Nat.le_mul_of_pos_left D hK)
  have hn : d₀ ≤ (K * D) ^ (j - 1) := hd.trans (Nat.le_self_pow (by omega) _)
  let tail (p : Row V j) := p.sub 1 (j - 1) (by omega)
  have hlast (p : Row V j) : (tail p).last = p.last := by
    simp [tail, Row.sub, Row.last, Fin.last, show 1 + (j - 1) = j by omega]
  let fiber (u : V) := B.filter fun p => (tail p).first = u
  have hfiber (u : V) : S * (fiber u).card ≤ D ^ j := by
    by_contra! hmany
    let X := G.neighborFinset u
    let Q := P.filter fun q => q.first = u
    let Y := Q.image Row.last
    let E := (X.product Y).filter fun xy => Rich G j L xy.1 xy.2
    have hY : Y.card ≤ (K * D) ^ (j - 1) := calc
      _ ≤ Q.card := card_image_le
      _ ≤ ((Row.paths G (j - 1)).filter fun q => q.first = u).card :=
        card_le_card (filter_subset_filter _ hP)
      _ ≤ _ := first_bound G _ _ hdeg u
    have hu : u ∉ Y := by
      intro huY
      obtain ⟨q, hq, hql⟩ := mem_image.mp huY
      obtain ⟨hqP, hqf⟩ := mem_filter.mp hq
      have hpath : Row.isPath G q := by simpa [Row.paths] using hP hqP
      have hi : (0 : Fin (j - 1 + 1)) = Fin.last (j - 1) := hpath.2 (hqf.trans hql.symm)
      have he := congrArg Fin.val hi
      simp only [Fin.val_zero, Fin.val_last] at he
      omega
    have maps (p : Row V j) (hp : p ∈ fiber u) : (p.first, p.last) ∈ E := by
      obtain ⟨hpB, hfu⟩ := mem_filter.mp hp
      have hpath : Row.isPath G p := by simpa [Row.paths] using hB hpB
      have hadj : G.Adj p.first (tail p).first := hpath.1 ⟨0, by omega⟩
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨(G.mem_neighborFinset u _).mpr ?_, ?_⟩, hrich p hpB⟩
      · simpa only [hfu] using hadj.symm
      · exact mem_image.mpr ⟨tail p, mem_filter.mpr ⟨htail p hpB, hfu⟩, hlast p⟩
    -- At fixed endpoints, dropping the first vertex injects this fiber into a
    -- single (u,y)-fiber of the light suffix family.
    have hcount : (fiber u).card ≤ M * E.card := by
      apply card_le_mul_card_image_of_maps_to maps
      rintro ⟨x, y⟩ _
      refine le_trans ?_ (hends u y)
      apply card_le_card_of_injOn tail
      · intro p hp
        obtain ⟨hpBu, he⟩ := mem_filter.mp hp
        obtain ⟨hpB, hfu⟩ := mem_filter.mp hpBu
        exact mem_filter.mpr ⟨htail p hpB, hfu, (hlast p).trans (congrArg Prod.snd he)⟩
      · intro p hp q hq heq
        exact eq_of_first_and_suffix (by omega)
          ((congrArg Prod.fst (mem_filter.mp hp).2).trans
            (congrArg Prod.fst (mem_filter.mp hq).2).symm) heq
    have dense : (K * D) * (K * D) ^ (j - 1) ≤ (S * K ^ j * M) * E.card := calc
      _ = K ^ j * D ^ j := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ j), mul_pow]
      _ ≤ K ^ j * (S * (fiber u).card) := Nat.mul_le_mul_left _ hmany.le
      _ ≤ K ^ j * (S * (M * E.card)) :=
        Nat.mul_le_mul_left _ (mul_le_mul_of_nonneg_left hcount (le_of_lt hS))
      _ = _ := by ac_rfl
    obtain ⟨X₀, Y₀, hA, hlarge, hXsub, hYsub, hdisj, hcomplete⟩ :=
      hcn X Y (Rich G j L) (K * D) ((K * D) ^ (j - 1)) hd hn (hdeg u) hY dense
    exact hforbid ⟨u, X₀, Y₀, hA, hlarge, hdisj, fun h => hu (hYsub h),
      fun x hx => (G.mem_neighborFinset u x).mp (hXsub hx), hcomplete⟩
  have hsum : B.card = ∑ u : V, (fiber u).card :=
    card_eq_sum_card_fiberwise (f := fun p : Row V j => (tail p).first)
      (t := univ) (fun _ _ => mem_univ _)
  calc
    S * B.card = ∑ u : V, S * (fiber u).card := by rw [hsum, mul_sum]
    _ ≤ ∑ _u : V, D ^ j := sum_le_sum fun u _ => hfiber u
    _ = Fintype.card V * D ^ j := by simp

end Erdos571.Lift
