import Submission.PortDRC
import Submission.PortGreedy

/-!
# Planting from a global density of qualifying pairs

All sizes and all density estimates are in `ℕ`. We first choose even centers
with many common qualifying neighbors but bounded pairwise codegrees. After
pruning, incidences from the surviving points force a usable old line even
when a bounded set of labels has already been reserved.
-/

namespace E713.Ports

open Finset
open scoped Classical

universe u

/-- Once `n` is large enough, any fixed multiple of `D+1` fits inside `n`.
The estimate uses only the squared degree cap. -/
private theorem scale_bound (M C n D : ℕ) (hn : 2 * M + (2 * M) ^ 2 * C ≤ n)
    (hD : D ^ 2 ≤ C * n) : M * (D + 1) ≤ n := by
  have hsq : (2 * M * D) ^ 2 ≤ n ^ 2 := calc
    _ = (2 * M) ^ 2 * D ^ 2 := Nat.mul_pow ..
    _ ≤ (2 * M) ^ 2 * (C * n) := Nat.mul_le_mul_left _ hD
    _ = ((2 * M) ^ 2 * C) * n := (Nat.mul_assoc ..).symm
    _ ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ 2 := (sq n).symm
  have h := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le n) hsq
  have hM : 2 * M ≤ n := by omega
  linarith only [h, hM]

variable {V : Type*} [Fintype V]

/-- From density `1/B` extract at least `n/(2B)` rows, each with at least
`n/(2B)` qualifying partners. -/
private theorem many_rows (Q : V → V → Prop) (B : ℕ) (hn : 0 < Fintype.card V)
    (hd : (Fintype.card V) ^ 2 ≤ B * (univ.filter (fun p : V × V => Q p.1 p.2)).card) :
    ∃ P : Finset V, Fintype.card V ≤ (2 * B) * P.card ∧
      ∀ x ∈ P, Fintype.card V ≤ (2 * B) * (univ.filter (Q x)).card := by
  let n := Fintype.card V
  let d (x : V) := (univ.filter (Q x)).card
  let P := univ.filter (fun x => n ≤ 2 * B * d x)
  have hcount : (univ.filter (fun p : V × V => Q p.1 p.2)).card = ∑ x, d x := by
    simp only [d, card_filter, Fintype.sum_prod_type]
  rw [hcount] at hd
  have hhi : ∑ x ∈ P, 2 * B * d x ≤ P.card * (2 * B * n) :=
    P.sum_le_card_nsmul _ _ (fun x _ => Nat.mul_le_mul_left _ (card_le_univ _))
  have hlo : ∑ x ∈ Pᶜ, 2 * B * d x ≤ n * n := calc
    _ ≤ Pᶜ.card * n := Pᶜ.sum_le_card_nsmul _ _ (fun x hx => by
      have hx' : ¬ n ≤ 2 * B * d x := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, h⟩)
      omega)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
  have h := Nat.add_le_add hhi hlo
  rw [sum_add_sum_compl, ← mul_sum] at h
  change n ^ 2 ≤ _ at hd
  refine ⟨P, le_of_mul_le_mul_right (a := n) ?_ hn, fun _ hx => (mem_filter.mp hx).2⟩
  nlinarith only [h, hd]

/-- A qualifying partner of `x` lies on one of the lines through `x`. -/
private theorem qualifying_row_le (R : V → V → Prop) (x : V) (k D : ℕ) (hk : 0 < k)
    (hcol : ∀ l, (pointNbr R l).card ≤ D) :
    (univ.filter (fun v => x ≠ v ∧ k ≤ cdeg R x v)).card ≤ (lineNbr R x).card * D := by
  calc
    _ ≤ ((lineNbr R x).biUnion (pointNbr R)).card := by
      apply card_le_card
      intro v hv
      obtain ⟨z, hz⟩ := card_pos.mp (hk.trans_le (mem_filter.mp hv).2.2 : 0 < (joint R x v).card)
      obtain ⟨hx, hvz⟩ := mem_joint.mp hz
      exact mem_biUnion.mpr ⟨z, mem_lineNbr.mpr hx, mem_pointNbr.mpr hvz⟩
    _ ≤ _ := card_biUnion_le_card_mul _ _ _ (fun l _ => hcol l)

/-- A Markov bound on the ordered pairs of large codegree, with the diagonal
added separately. Here `H` is the bad-pair multiplier in tuple extraction. -/
private theorem bad_pairs_le (R : V → V → Prop) (D C H : ℕ)
    (hc : 0 < C) (hn : 2 * H ≤ Fintype.card V) (hD : D ^ 2 ≤ C * Fintype.card V)
    (hcol : ∀ l, (pointNbr R l).card ≤ D) :
    H * (univ.filter (fun p : V × V => p.1 = p.2 ∨ 2 * H * C < cdeg R p.1 p.2)).card ≤
      (Fintype.card V) ^ 2 := by
  let n := Fintype.card V
  let A := univ.filter (fun p : V × V => 2 * H * C < cdeg R p.1 p.2)
  let incid (p : V × V) (l : V) := R p.1 l ∧ R p.2 l
  have hrow (p : V × V) : univ.filter (incid p) = joint R p.1 p.2 := by
    ext; simp [incid]
  have hmass : A.card * (2 * H * C) ≤ n * D ^ 2 := by
    have hh := card_nsmul_le_card_nsmul (R := ℕ) (s := A) (t := univ) incid
      (m := 2 * H * C) (n := D ^ 2) (fun p hp => by
        change _ ≤ (univ.filter (incid p)).card
        rw [hrow]
        exact (mem_filter.mp hp).2.le) (fun l _ => by
        calc
          _ ≤ (pointNbr R l ×ˢ pointNbr R l).card := by
            apply card_le_card
            intro p hp
            obtain ⟨h₁, h₂⟩ := ((mem_bipartiteBelow incid).mp hp).2
            exact mem_product.mpr ⟨mem_pointNbr.mpr h₁, mem_pointNbr.mpr h₂⟩
          _ ≤ D ^ 2 := by simpa [pow_two] using Nat.mul_le_mul (hcol l) (hcol l))
    simpa [n] using hh
  have hheavy : 2 * H * A.card ≤ n * n := by
    apply le_of_mul_le_mul_right (a := C) _ hc
    calc
      _ = A.card * (2 * H * C) := by ac_rfl
      _ ≤ n * D ^ 2 := hmass
      _ ≤ n * (C * n) := Nat.mul_le_mul_left _ hD
      _ = _ := by ac_rfl
  have heq : univ.filter (fun p : V × V => p.1 = p.2 ∨ 2 * H * C < cdeg R p.1 p.2) =
      (univ : Finset V).diag ∪ A := by
    ext; simp [A, mem_diag]
  have hdiag : (2 * H) * n ≤ n * n := Nat.mul_le_mul_right _ hn
  rw [heq]
  calc
    _ ≤ H * (n + A.card) := Nat.mul_le_mul_left _ (by simpa [n] using card_union_le (univ : Finset V).diag A)
    _ ≤ n ^ 2 := by nlinarith only [hheavy, hdiag]

/-- If a linear-sized pool has high minimum incidence degree, a bounded
incidence budget on the forbidden lines cannot block every large star. -/
private theorem line_outside (R : V → V → Prop) (S G : Finset V) (q a t D : ℕ)
    (hn : 0 < Fintype.card V) (hS : Fintype.card V ≤ a * S.card)
    (hrow : ∀ x ∈ S, a * (t + q + 1) ≤ (lineNbr R x).card)
    (hcol : ∀ z, (pointNbr R z).card ≤ D) (hG : G.card * D ≤ Fintype.card V * t) :
    ∃ l ∉ G, q ≤ (S.filter (R · l)).card := by
  let n := Fintype.card V
  let d (l : V) := (S.filter (R · l)).card
  have hmass : n * (t + q + 1) ≤ ∑ l, d l := calc
    _ ≤ (a * S.card) * (t + q + 1) := Nat.mul_le_mul_right _ hS
    _ = S.card * (a * (t + q + 1)) := by ac_rfl
    _ ≤ ∑ x ∈ S, (lineNbr R x).card := S.card_nsmul_le_sum _ _ hrow
    _ = ∑ l, d l := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  by_contra hnone
  have h₁ : ∑ l ∈ G, d l ≤ n * t := by
    apply le_trans _ hG
    apply G.sum_le_card_nsmul
    intro l _
    exact (card_le_card (show S.filter (R · l) ⊆ pointNbr R l from
      fun x hx => mem_pointNbr.mpr (mem_filter.mp hx).2)).trans (hcol l)
  have h₂ : ∑ l ∈ Gᶜ, d l ≤ n * q := calc
    _ ≤ Gᶜ.card * q := Gᶜ.sum_le_card_nsmul _ _ (fun l hl =>
      (lt_of_not_ge (fun h => hnone ⟨l, mem_compl.mp hl, h⟩)).le)
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
  have hh := add_le_add h₁ h₂
  rw [sum_add_sum_compl] at hh
  have hn' : 0 < n := hn
  nlinarith only [hmass, hh, hn']

/-- Remove the line labels of the even centers, and all points on lines shared
by distinct centers. This ensures both kinds of disjointness needed for the
simultaneous choice of witnesses in each group. -/
private theorem separate_pool {Y : Type*} [Fintype Y] (R : V → V → Prop) (y : Y ↪ V)
    (S : Finset V) (L D : ℕ)
    (hdeg : ∀ v, (lineNbr R v).card ≤ D ∧ (pointNbr R v).card ≤ D)
    (hpair : Pairwise fun i j => cdeg R (y i) (y j) ≤ L) :
    ∃ U P : Finset V, (∀ i, lineNbr R (y i) ⊆ U) ∧ U.card ≤ Fintype.card Y * D ∧
      P ⊆ S ∧ S.card ≤ P.card + (Fintype.card Y + (Fintype.card Y) ^ 2 * L) * D ∧
      (∀ x ∈ P, ∀ x' ∈ P, ∀ i j : Y, i ≠ j → Disjoint (joint R x (y i)) (joint R x' (y j))) ∧
      (∀ x ∈ P, ∀ i : Y, Disjoint P (joint R x (y i))) := by
  let m := Fintype.card Y
  let U := univ.biUnion (fun i : Y => lineNbr R (y i))
  let I := univ.filter (fun ij : Y × Y => ij.1 ≠ ij.2)
  let Z := I.biUnion (fun ij => joint R (y ij.1) (y ij.2))
  let W := Z.biUnion (pointNbr R)
  let P := S \ (U ∪ W)
  have hU : U.card ≤ m * D := by
    simpa [U, m] using card_biUnion_le_card_mul univ (fun i => lineNbr R (y i)) D
      (fun i _ => (hdeg (y i)).1)
  have hI : I.card ≤ m ^ 2 := by simpa [m, pow_two] using I.card_le_univ
  have hZ : Z.card ≤ m ^ 2 * L := calc
    _ ≤ I.card * L := card_biUnion_le_card_mul _ _ _ (fun ij hij => hpair (mem_filter.mp hij).2)
    _ ≤ _ := Nat.mul_le_mul_right _ hI
  have hW : W.card ≤ m ^ 2 * L * D := calc
    _ ≤ Z.card * D := card_biUnion_le_card_mul _ _ _ (fun l _ => (hdeg l).2)
    _ ≤ _ := Nat.mul_le_mul_right _ hZ
  refine ⟨U, P, fun i => subset_biUnion_of_mem (fun j => lineNbr R (y j)) (mem_univ i),
    hU, sdiff_subset, ?_, ?_, ?_⟩
  · calc
      _ ≤ P.card + (U ∪ W).card := card_le_card_sdiff_add_card
      _ ≤ P.card + (U.card + W.card) := Nat.add_le_add_left (card_union_le ..) _
      _ ≤ P.card + (m + m ^ 2 * L) * D := by
        rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.add_le_add hU hW) _
  · intro x hx x' _ i j hij
    apply disjoint_left.mpr
    intro z h₁ h₂
    have hz : z ∈ Z := mem_biUnion.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij⟩,
      mem_joint.mpr ⟨(mem_joint.mp h₁).2, (mem_joint.mp h₂).2⟩⟩
    exact (mem_sdiff.mp hx).2 (mem_union_right U (mem_biUnion.mpr
      ⟨z, hz, mem_pointNbr.mpr (mem_joint.mp h₁).1⟩))
  · intro x _ i
    apply disjoint_left.mpr
    intro z hz hj
    exact (mem_sdiff.mp hz).2 (mem_union_left W (mem_biUnion.mpr
      ⟨i, mem_univ _, mem_lineNbr.mpr (mem_joint.mp hj).2⟩))

/-- A bounded set `F` excludes both its labels and all points incident to
those labels. The remaining pool still occupies at least `1/(2*K)` of the
ambient type. Forbidden old lines have incidence budget at most `(m+f)*C*n`. -/
private theorem fresh_star {Y : Type*} [Fintype Y] (R : V → V → Prop) (y : Y ↪ V)
    (U P : Finset V) (q f b K C D : ℕ) (hn : 0 < Fintype.card V)
    (hUinc : ∀ i, lineNbr R (y i) ⊆ U) (hU : U.card ≤ Fintype.card Y * D)
    (hpre : Fintype.card V ≤ K * (P.card + b * D))
    (hbudget : 2 * K * (b + f) * (D + 1) ≤ Fintype.card V)
    (hrow : ∀ x ∈ P, 2 * K * ((Fintype.card Y + f) * C + q + 1) ≤ (lineNbr R x).card)
    (hcol : ∀ z, (pointNbr R z).card ≤ D) (hD : D ^ 2 ≤ C * Fintype.card V)
    (hloop : ∀ x, ¬ R x x) (F : Finset V) (hF : F.card ≤ f) :
    ∃ l ∉ F, (∀ i, ¬ R (y i) l) ∧ q ≤
      (P.filter (fun x => x ∉ F ∧ x ≠ l ∧ R x l ∧ ∀ z ∈ F, ¬ R x z)).card := by
  let n := Fintype.card V
  let m := Fintype.card Y
  let W := F.biUnion (pointNbr R)
  let S := P \ (F ∪ W)
  let G := U ∪ F
  have hW : W.card ≤ f * D :=
    (card_biUnion_le_card_mul _ _ _ (fun z _ => hcol z)).trans (Nat.mul_le_mul_right _ hF)
  have hloss : P.card ≤ S.card + f * (D + 1) := calc
    _ ≤ S.card + (F ∪ W).card := card_le_card_sdiff_add_card
    _ ≤ S.card + (f + f * D) := Nat.add_le_add_left ((card_union_le ..).trans (Nat.add_le_add hF hW)) _
    _ = _ := by ring
  have hraw : n ≤ K * (S.card + (b + f) * (D + 1)) :=
    hpre.trans (Nat.mul_le_mul_left _ (by linarith only [hloss, Nat.zero_le b]))
  change 2 * K * (b + f) * (D + 1) ≤ n at hbudget
  have hS : n ≤ (2 * K) * S.card := by linarith only [hraw, hbudget]
  have hG : G.card * D ≤ n * ((m + f) * C) := calc
    _ ≤ (m * D + f) * D := Nat.mul_le_mul_right _ ((card_union_le ..).trans (Nat.add_le_add hU hF))
    _ = m * D ^ 2 + f * D := by ring
    _ ≤ m * D ^ 2 + f * D ^ 2 := by
      gcongr
      exact Nat.le_self_pow (by decide) D
    _ = (m + f) * D ^ 2 := (Nat.add_mul ..).symm
    _ ≤ (m + f) * (C * n) := Nat.mul_le_mul_left _ hD
    _ = _ := by ac_rfl
  obtain ⟨l, hl, hstar⟩ := line_outside R S G q (2 * K) ((m + f) * C) D hn hS
    (fun x hx => hrow x (mem_sdiff.mp hx).1) hcol hG
  refine ⟨l, fun hf => hl (mem_union_right _ hf),
    fun i hi => hl (mem_union_left _ (hUinc i (mem_lineNbr.mpr hi))), hstar.trans (card_le_card ?_)⟩
  intro x hx
  obtain ⟨hxS, hxl⟩ := mem_filter.mp hx
  obtain ⟨hxP, hav⟩ := mem_sdiff.mp hxS
  exact mem_filter.mpr ⟨hxP, fun hf => hav (mem_union_left _ hf), fun he => hloop l (he ▸ hxl),
    hxl, fun z hz hxz => hav (mem_union_right F (mem_biUnion.mpr ⟨z, hz, mem_pointNbr.mpr hxz⟩))⟩

/-- A positive density of ordered distinct pairs of codegree at least `k`
forces the layout, under the two-sided degree cap `D` with `D² ≤ C n`. -/
theorem global_plant {Y X A E : Type*} [Fintype Y] [Fintype X] [Fintype A] [Fintype E]
    (T : Layout Y X A E) (k C B : ℕ) (hy : 2 ≤ Fintype.card Y) (hk : 0 < k)
    (hc : 0 < C) (hb : 0 < B) :
    ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (R : V → V → Prop) (D : ℕ),
      N ≤ Fintype.card V → D ^ 2 ≤ C * Fintype.card V →
      (∀ x, (lineNbr R x).card ≤ D ∧ (pointNbr R x).card ≤ D) → (∀ x, ¬ R x x) →
      (Fintype.card V) ^ 2 ≤ B * ((univ : Finset (V × V)).filter
        (fun p => p.1 ≠ p.2 ∧ k ≤ cdeg R p.1 p.2)).card → Nonempty (Placement T k R) := by
  let m := Fintype.card Y
  let q := Fintype.card X
  let f := Fintype.card (Label Y X A E k)
  let c := 2 * B
  -- A cutoff independent of `n` suffices for the bad-pair bound.
  let H := 4 * c ^ m * (m + 1) ^ 2
  let L := 2 * H * C
  -- Before pruning the common pool has size at least `n/K`; at most `b*D`
  -- points are lost to the even centers. `d` is the row degree needed after pruning.
  let K := c * (2 * c ^ m)
  let b := m + m ^ 2 * L
  let d := 2 * K * ((m + f) * C + q + 1)
  let M := 2 * K * (b + f) + c * d
  refine ⟨(2 * M + (2 * M) ^ 2 * C) + (2 * H + 1), ?_⟩
  intro V _ R D hlarge hD hdeg hloop hqual
  let n := Fintype.card V
  change (2 * M + (2 * M) ^ 2 * C) + (2 * H + 1) ≤ n at hlarge
  have hn : 0 < n := by omega
  have hscale := scale_bound M C n D (by omega) hD
  have hbudget : 2 * K * (b + f) * (D + 1) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ (c * d))).trans hscale
  have hmin : c * d * (D + 1) ≤ n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ (2 * K * (b + f)))).trans hscale
  have hcpos : 0 < c := Nat.mul_pos (by decide) hb
  let Q (x v : V) := x ≠ v ∧ k ≤ cdeg R x v
  let Bad (v w : V) := v = w ∨ L < cdeg R v w
  obtain ⟨rows, hmany, hdegQ⟩ := many_rows Q B hn (by convert! hqual)
  have hbad := bad_pairs_le R D C H hc (show 2 * H ≤ n by omega) hD (fun z => (hdeg z).2)
  obtain ⟨y, _, hpair, hcommon⟩ := exists_port_tuple Y rows univ Q Bad c hy
    (by simpa only [card_univ] using hn) hcpos (fun x hx => by simpa only [card_univ] using hdegQ x hx)
    (fun _ _ => Or.inl rfl) (by
      rw [univ_product_univ, card_univ]
      convert! hbad)
  let S := rows.filter (fun x => ∀ i, Q x (y i))
  have hsize : n ≤ K * S.card := calc
    _ ≤ c * rows.card := hmany
    _ ≤ c * (2 * c ^ m * S.card) := Nat.mul_le_mul_left _ (by convert! hcommon)
    _ = _ := (Nat.mul_assoc ..).symm
  obtain ⟨U, P, hUinc, hU, hP, hprune, hdisj, hpoints⟩ := separate_pool R y S L D hdeg
    (fun _ _ hij => le_of_not_gt fun h => hpair hij (Or.inr h))
  have hrow (x : V) (hx : x ∈ P) : d ≤ (lineNbr R x).card := by
    have hdeg₁ : n ≤ c * ((lineNbr R x).card * D) :=
      (hdegQ x (mem_filter.mp (hP hx)).1).trans (Nat.mul_le_mul_left _
        (by convert! qualifying_row_le R x k D hk (fun z => (hdeg z).2)))
    have hcmp : c * d * (D + 1) ≤ (c * (lineNbr R x).card) * (D + 1) :=
      hmin.trans (hdeg₁.trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)))
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hcmp (by omega)) hcpos
  obtain ⟨p, _, _⟩ := exists_placement_global T k R y P
    (fun x hx i => ((mem_filter.mp (hP hx)).2 i).2) hdisj hpoints
    (fresh_star R y U P q f b K C D hn hUinc hU (hsize.trans (Nat.mul_le_mul_left _ hprune))
      hbudget hrow (fun z => (hdeg z).2) hD hloop)
  exact ⟨p⟩

end E713.Ports
