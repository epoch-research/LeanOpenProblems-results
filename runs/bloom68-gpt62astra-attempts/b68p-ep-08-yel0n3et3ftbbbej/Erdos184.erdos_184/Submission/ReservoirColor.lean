import Submission.Core

/-!
# An undirected edge reservoir by finite counting

Color the edges with `q` colors. At every vertex keep the edges of a most frequent
incident color; take the **union** of these stars. A surviving `K_{t,t}` must have all
its edges in the palette of its `2*t` vertices. We count colorings of the original
undirected edges, not independent membership events in the resulting reservoir.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

/-- No two disjoint sets of `t` vertices have every cross edge present. -/
def KttFree (t : ℕ) (R : ES V) : Prop :=
  ∀ A B : Finset V, A.card = t → B.card = t → Disjoint A B →
    ¬ (∀ x ∈ A, ∀ y ∈ B, s(x,y) ∈ R)

omit [DecidableEq V] in
theorem KttFree.mono {t : ℕ} {F R : ES V} (h : KttFree t R) (hF : F ⊆ R) :
    KttFree t F := fun A B hA hB hd hab => h A B hA hB hd (fun x hx y hy => hF (hab x hx y hy))

namespace Reservoir

private def cross (A B : Finset V) : ES V := (A ×ˢ B).image (fun p => s(p.1,p.2))

private theorem card_cross {A B : Finset V} (hd : Disjoint A B) :
    (cross A B).card = A.card * B.card := by
  rw [cross, card_image_of_injOn, card_product]
  intro p hp r hr h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Prod.ext h.1 h.2
  · exact (disjoint_left.mp hd (mem_product.mp hp).1 (h.1 ▸ (mem_product.mp hr).2)).elim

/-- Count a cylinder in the product of color choices. Multiplying through instead of
using probabilities also works when the family of candidate bicliques is empty. -/
private theorem cylinder {ι : Type*} [DecidableEq ι] {D C : Finset ι} (hC : C ⊆ D)
    {q : ℕ} (P : Finset (Fin q)) :
    (D.pi (fun e => if e ∈ C then P else univ)).card * q^C.card = P.card^C.card * q^D.card := by
  classical
  have h₁ : D.filter (· ∈ C) = C := by ext; simp only [mem_filter]; exact and_iff_right_of_imp (@hC _)
  have h₂ : (D.filter fun e => e ∉ C) = D \ C := by ext; simp
  rw [card_pi]
  simp_rw [apply_ite Finset.card]
  rw [prod_ite (fun _ => P.card) (fun _ => (univ : Finset (Fin q)).card), h₁, h₂]
  simp only [prod_const, card_univ, Fintype.card_fin, card_sdiff_of_subset hC]
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (card_le_card hC)]

private theorem avoid_union {ι Ω : Type*} [DecidableEq Ω] (I : Finset ι) (S : Finset Ω)
    (bad : ι → Finset Ω) (m n : ℕ) (hS : 0 < S.card) (htotal : I.card*m < n)
    (hbad : ∀ i ∈ I, (bad i).card * n ≤ m * S.card) : ∃ x ∈ S, ∀ i ∈ I, x ∉ bad i := by
  classical
  have h : (I.biUnion bad).card * n < S.card * n := calc
    _ ≤ (∑ i ∈ I, (bad i).card) * n := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ I, (bad i).card * n := sum_mul ..
    _ ≤ ∑ _i ∈ I, m * S.card := sum_le_sum hbad
    _ = (I.card*m)*S.card := by simp [mul_assoc]
    _ < n*S.card := Nat.mul_lt_mul_of_pos_right htotal hS
    _ = _ := mul_comm ..
  obtain ⟨x,hx,hn⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_right h)
  exact ⟨x,hx,fun i hi hxi => hn (mem_biUnion.mpr ⟨i,hi,hxi⟩)⟩

/-- Some coloring admits no full `t` by `t` cross product using at most `2*t` colors. -/
private theorem color_avoiding (W : Finset V) (E : ES V) (q t : ℕ) (hq : 0 < q)
    (hpal : 2*t ≤ q) (hcount : (W.card*q)^(2*t) * (2*t)^(t*t) < q^(t*t)) :
    ∃ c : Sym2 V → Fin q, ∀ A ∈ powersetCard t W, ∀ B ∈ powersetCard t W,
      Disjoint A B → cross A B ⊆ E → ∀ P : Finset (Fin q), P.card ≤ 2*t →
        ¬ (∀ e ∈ cross A B, c e ∈ P) := by
  classical
  let C : Finset (Fin q) := univ
  let S := E.pi (fun _ => C)
  let T := powersetCard t W
  let D := (T ×ˢ T).filter (fun p => Disjoint p.1 p.2 ∧ cross p.1 p.2 ⊆ E)
  let I := D ×ˢ powersetCard (2*t) C
  let bad (i : (Finset V × Finset V) × Finset (Fin q)) :=
    E.pi (fun e => if e ∈ cross i.1.1 i.1.2 then i.2 else C)
  have hS : S.card = q^E.card := by simp [S, C]
  have hI : I.card ≤ (W.card*q)^(2*t) := calc
    _ ≤ ((T ×ˢ T).card) * (powersetCard (2*t) C).card := by
      rw [show I.card = D.card * (powersetCard (2*t) C).card from card_product ..]
      exact Nat.mul_le_mul_right _ (card_filter_le ..)
    _ ≤ (W.card^t * W.card^t) * q^(2*t) := by
      simp only [card_product, T, C, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_pow ..) (Nat.choose_le_pow ..))
        (Nat.choose_le_pow ..)
    _ = _ := by rw [mul_pow, ← pow_add, two_mul]
  have hbad (i) (hi : i ∈ I) : (bad i).card * q^(t*t) ≤ (2*t)^(t*t) * S.card := by
    obtain ⟨hiD, hiP⟩ := mem_product.mp hi
    obtain ⟨hp, hd, hE⟩ := mem_filter.mp hiD
    obtain ⟨hA,hB⟩ := mem_product.mp hp
    have hc : (cross i.1.1 i.1.2).card = t*t := by
      rw [card_cross hd, (mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2]
    simpa only [bad, C, hc, (mem_powersetCard.mp hiP).2, hS] using (cylinder hE i.2).le
  obtain ⟨f, _, hf⟩ := avoid_union I S bad ((2*t)^(t*t)) (q^(t*t))
    (hS ▸ Nat.pow_pos hq) ((Nat.mul_le_mul_right _ hI).trans_lt hcount) hbad
  let c (e : Sym2 V) : Fin q := if he : e ∈ E then f e he else ⟨0,hq⟩
  refine ⟨c, ?_⟩
  intro A hA B hB hd hE P hP hc
  obtain ⟨Q,hPQ,hQC,hQ⟩ := exists_subsuperset_card_eq (subset_univ P) hP
    (by simpa [C] using hpal : 2*t ≤ C.card)
  apply hf ((A,B),Q) (mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hA,hB⟩,hd,hE⟩,
    mem_powersetCard.mpr ⟨hQC,hQ⟩⟩)
  apply mem_pi.mpr
  intro e he
  by_cases h : e ∈ cross A B
  · simpa [bad, h, c, he] using (hPQ (hc e h))
  · simp [h, C]

omit [DecidableEq V] in
private theorem popular {q : ℕ} (hq : 0 < q) (N : Finset V) (col : V → Fin q) :
    ∃ z, N.card ≤ q * (N.filter (fun y => col y = z)).card := by
  classical
  let d (z : Fin q) := (N.filter (fun y => col y = z)).card
  obtain ⟨z, _, hz⟩ := (univ : Finset (Fin q)).exists_max_image d ⟨⟨0,hq⟩,mem_univ _⟩
  refine ⟨z, ?_⟩
  calc
    _ = ∑ k : Fin q, d k := card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _k : Fin q, d z := sum_le_sum hz
    _ = _ := by simp [d]

/-- Finite selection criterion. In fact the degree guarantee holds at every vertex,
not only on a prescribed set of high-degree vertices. -/
theorem exists_discrete (W : Finset V) (E : ES V) (hOn : On W E) (q t : ℕ) (ht : 0 < t)
    (hpal : 2*t ≤ q) (hcount : (W.card*q)^(2*t) * (2*t)^(t*t) < q^(t*t)) :
    ∃ R ⊆ E, KttFree t R ∧ ∀ x, (nb W E x).card ≤ q * (nb W R x).card := by
  classical
  have hq : 0 < q := by omega
  obtain ⟨c,hc⟩ := color_avoiding W E q t hq hpal hcount
  choose z hz using fun x => popular hq (nb W E x) (fun y => c s(x,y))
  let R := E.filter fun e => ∃ v ∈ e, c e = z v
  have hRE : R ⊆ E := filter_subset ..
  refine ⟨R,hRE,?_,?_⟩
  · intro A B hA hB hd hall
    obtain ⟨a,ha⟩ := card_pos.mp (hA ▸ ht : 0 < A.card)
    obtain ⟨b,hb⟩ := card_pos.mp (hB ▸ ht : 0 < B.card)
    have hAW : A ⊆ W := fun x hx => (hOn _ (hRE (hall x hx b hb))).2
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
    have hBW : B ⊆ W := fun y hy => (hOn _ (hRE (hall a ha y hy))).2
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..))
    have hCR : cross A B ⊆ R := by
      intro e he
      obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp he
      exact hall _ (mem_product.mp hp).1 _ (mem_product.mp hp).2
    let P := (A ∪ B).image z
    have hP : P.card ≤ 2*t := card_image_le.trans ((card_union_le A B).trans_eq (by rw [hA,hB,two_mul]))
    apply hc A (mem_powersetCard.mpr ⟨hAW,hA⟩) B (mem_powersetCard.mpr ⟨hBW,hB⟩) hd
      (hCR.trans hRE) P hP
    intro e he
    obtain ⟨v, hv, hvz⟩ := (mem_filter.mp (hCR he)).2
    apply mem_image.mpr ⟨v, ?_, hvz.symm⟩
    obtain ⟨⟨x,y⟩, hp, rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_union_left _ (mem_product.mp hp).1
    · exact mem_union_right _ (mem_product.mp hp).2
  · intro x
    apply (hz x).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro y hy
    obtain ⟨hy, hcol⟩ := mem_filter.mp hy
    obtain ⟨hyW, he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hyW, mem_filter.mpr ⟨he, x, Sym2.mem_mk_left .., hcol⟩⟩

end Reservoir
end EG
