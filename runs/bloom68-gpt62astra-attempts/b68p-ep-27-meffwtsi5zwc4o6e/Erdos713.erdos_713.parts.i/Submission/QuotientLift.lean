import Submission.QuotientSlots
import Submission.QuotientSelect

/-! Lift an ordinary split on fifteen disjoint clusters. Only bounded simultaneous
degree tests are used for the line labels and point placements. -/
namespace E713.Quotient
open Gate Finset SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

private def testReq {k} (t : Test k) : Finset (Gate.Small k) :=
  insert (.inl (.inr t)) ((support t).image fun l => .inr (.inl (t,l)))
private def req {k} : Big k → Finset (Gate.Small k)
  | .inl (.inr t) => testReq t
  | .inr ⟨.inr t,_,_⟩ => testReq t
  | _ => ∅
private theorem testReq_card {k} (t : Test k) : (testReq t).card ≤ 9 := by
  have h := card_le_univ (s := support t); simp only [Fintype.card_fin] at h
  exact (card_insert_le ..).trans (by have := card_image_le (s := support t) (f := fun l => (Sum.inr (Sum.inl (t,l)) : Gate.Small k)); omega)
private theorem req_card {k} (b : Big k) : (req b).card ≤ 9 := by
  rcases b with (l|t)|⟨l|t,_,_⟩ <;> first | exact testReq_card _ | simp [req]
private theorem testReq_row {k} {t : Test k} {a} (ha : a ∈ testReq t) : placeS a ∈ row (role t) := by
  rcases mem_insert.mp ha with rfl|hh
  · exact home_mem t
  · obtain ⟨l,hl,rfl⟩ := mem_image.mp hh; exact support_sub t hl
private theorem req_row {k} {b : Big k} {p a} (hp : site b = .inl p) (ha : a ∈ req b) : placeS a ∈ row p := by
  rcases b with (l|t)|⟨l|t,z,i⟩
  · contradiction
  · obtain rfl := Sum.inl.inj hp; exact testReq_row ha
  · contradiction
  · dsimp only [site] at hp; split_ifs at hp; obtain rfl := Sum.inl.inj hp; exact testReq_row ha

private theorem test_port {k} {t : Test k} {z} (hz : attached (.inr t) z) : Sum.inr z ∈ testReq t := by
  rcases z with ⟨t',l⟩|z
  · obtain ⟨rfl,hl⟩ := hz; exact mem_insert_of_mem (mem_image.mpr ⟨l,hl,rfl⟩)
  · contradiction
private theorem local_inc {k} {b : Big k} {p a} (hp : site b = .inl p) (ha : incidence a b) : a ∈ req b := by
  rcases b with (l|t)|⟨l|t,⟨z,hz⟩,i⟩ <;> try contradiction
  · rcases a with f|w
    · obtain rfl : f = .inr t := ha; exact mem_insert_self ..
    · exact test_port ha
  · rcases a with f|w
    · obtain rfl : f = .inr t := ha; exact mem_insert_self ..
    · obtain rfl : w = z := ha; exact test_port hz
private theorem joint_inc {k} {b : Big k} {l a} (hp : site b = .inr l) (ha : incidence a b) : placeS a = l := by
  rcases b with (j|t)|⟨j|t,⟨z,hz⟩,i⟩
  · obtain rfl := Sum.inr.inj hp; rcases a with f|w
    · obtain rfl : f = .inl j := ha; rfl
    · exact ha
  · contradiction
  · obtain rfl := Sum.inr.inj hp; rcases a with f|w
    · obtain rfl : f = .inl j := ha; rfl
    · obtain rfl : w = z := ha; exact hz
  · dsimp only [site] at hp; split_ifs at hp with he; obtain rfl := Sum.inr.inj hp
    rcases a with f|w
    · obtain rfl : f = .inr t := ha; rfl
    · obtain rfl : w = z := ha; exact he

variable {X : Type*} [Fintype X] {G : SimpleGraph X}

/-- The finite lift itself. `P` and `L` may have unequal sizes; their fifteen sets
are pairwise disjoint. All the densities refer to actual ordered blocks. -/
theorem lift {k : ℕ} (hk : 1000 ≤ k) (P : Fin 7 → Finset X) (L : Fin 8 → Finset X)
    (dp : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (dl : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (dc : ∀ i j, Disjoint (P i) (L j))
    (sp : ∀ i, 99*(r k : ℝ) ≤ 100*(P i).card) (sl : ∀ j, 99*(r k : ℝ) ≤ 100*(L j).card)
    (den : ∀ i j, j ∈ row i → Dense G (L j) (P i)) (supply : ∀ j, h k < (joint G (L j)).card) : graph k ⊑ G := by
  have hr : 0 < (r k : ℝ) := by unfold r; exact_mod_cast Nat.mul_pos (by decide : 0<200) (pow_pos (by omega) _)
  let lines (l : Fin 8) := (univ : Finset (Fin 7)).filter (fun p => l ∈ row p)
  let bad (l : Fin 8) (p : Fin 7) := badRow G (L l) (P p)
  let good (l : Fin 8) := L l \ (lines l).biUnion (bad l)
  have gs (l : Fin 8) : Fintype.card {a : Gate.Small k // placeS a = l} ≤ (good l).card := by
    have hb (p) (hp : p ∈ lines l) : ((bad l p).card : ℝ) ≤ (L l).card/1000 := by
      have hP : 0 < ((P p).card : ℝ) := by linarith [sp p]
      have := badRow_size G (Nat.cast_pos.mp hP) (den p l (mem_filter.mp hp).2); linarith
    have hgood := survivors (L l) (lines l) (bad l) _ hb
    have hc : ((lines l).card : ℝ) ≤ 7 := by exact_mod_cast (card_le_univ (s := lines l))
    have hc' := mul_le_mul_of_nonneg_right hc (show 0 ≤ ((L l).card : ℝ)/1000 by positivity)
    have load : 100 * (Fintype.card {a : Gate.Small k // placeS a = l} : ℝ) ≤ 96*r k := by
      exact_mod_cast (Nat.mul_le_mul_left 100 (small_load k l)).trans (guards hk).1
    exact_mod_cast (by change _ ≤ ((L l \ _).card : ℝ); linarith [sl l] : (Fintype.card {a : Gate.Small k // placeS a = l} : ℝ) ≤ (good l).card)
  obtain ⟨s,hs⟩ := grouped (@placeS k) L (fun a => good (placeS a)) dl (fun _ => sdiff_subset) (fun a => gs _)
  have inL (a) : s a ∈ L (placeS a) := (mem_sdiff.mp (hs a)).1
  have good_at (a) (p) (hp : placeS a ∈ row p) : ((nonNbr G (P p) (s a)).card : ℝ) ≤ (P p).card/1000 := by
    have hn := (mem_sdiff.mp (hs a)).2
    have no : s a ∉ bad (placeS a) p := fun h => hn (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,hp⟩,h⟩)
    have := not_lt.mp (fun h => no (mem_filter.mpr ⟨inL a,h⟩)); linarith
  let isP (b : Big k) := ∃ p, site b = .inl p
  let idx (b : {b // isP b}) := b.prop.choose
  have idx_eq (b : {b // isP b}) : site b.val = .inl (idx b) := b.prop.choose_spec
  let S (b : {b // isP b}) := P (idx b) \ (req b.val).biUnion (fun a => nonNbr G (P (idx b)) (s a))
  have fit (b : {b // isP b}) : Fintype.card {c : {b // isP b} // idx c = idx b} ≤ (S b).card := by
    let toF (c : {c : {b // isP b} // idx c = idx b}) : {c : Big k // site c = .inl (idx b)} := ⟨c.val.val,(idx_eq _).trans (congrArg Sum.inl c.prop)⟩
    have ci := Fintype.card_le_of_injective toF (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : {c : Big k // site c = .inl (idx b)} => z.val) he)))
    apply ci.trans
    have load : 100 * (Fintype.card {c : Big k // site c = .inl (idx b)} : ℝ) ≤ 96*r k := by
      exact_mod_cast (Nat.mul_le_mul_left 100 (point_load k _)).trans (guards hk).2.1
    have hd := survivors (P (idx b)) (req b.val) (fun a => nonNbr G (P (idx b)) (s a)) _ (fun a ha => good_at a _ (req_row (idx_eq b) ha))
    have h9 : ((req b.val).card : ℝ) ≤ 9 := by exact_mod_cast req_card b.val
    have h9' := mul_le_mul_of_nonneg_right h9 (show 0 ≤ ((P (idx b)).card : ℝ)/1000 from div_nonneg (Nat.cast_nonneg _) (by norm_num))
    apply (Nat.cast_le (α := ℝ)).mp; change _ ≤ ((S b).card : ℝ) at hd; linarith only [sp (idx b),load,h9',hd]
  obtain ⟨f,hf⟩ := grouped idx P S dp (fun _ => sdiff_subset) fit
  let U := univ.map s
  let lin (b : Big k) := (site b).elim (fun _ => (0 : Fin 8)) id
  let J (b : Big k) := joint G (L (lin b)) \ U
  have heL (b : Big k) (hn : ¬isP b) : site b = .inr (lin b) := by
    cases e : site b with
    | inl p => exact False.elim (hn ⟨p,e⟩)
    | inr l => simp [lin,e]
  obtain ⟨g,hgP,hgL⟩ := extendOn isP f J (fun b _ => by
    have hh := supply (lin b); change Fintype.card (Gate.Small k ⊕ Big k) < _ at hh
    rw [Fintype.card_sum] at hh; have := card_le_card_sdiff_add_card (s := joint G (L (lin b))) (t := U)
    have hu : U.card = Fintype.card (Gate.Small k) := by simp [U]
    dsimp only [J]; omega)
  have cross (a b) : s a ≠ g b := by
    by_cases hp : isP b
    · rw [show g b = _ from hgP ⟨b,hp⟩]; exact fun he => disjoint_left.mp (dc _ _) (mem_sdiff.mp (hf ⟨b,hp⟩)).1 (he ▸ inL a)
    · exact fun he => (mem_sdiff.mp (hgL b hp)).2 (he ▸ mem_map.mpr ⟨a,mem_univ _,rfl⟩)
  let eval : Vertex k → X := Sum.elim s g
  have inj : Function.Injective eval := by
    rintro (a|b) (a'|b') he
    · exact congrArg Sum.inl (s.injective he)
    · exact False.elim (cross _ _ he)
    · exact False.elim (cross _ _ he.symm)
    · exact congrArg Sum.inr (g.injective he)
  apply haveCopy ⟨eval,inj⟩; intro a b ha; change G.Adj (s a) (g b)
  by_cases hp : isP b
  · let c : {b // isP b} := ⟨b,hp⟩
    rw [show g b = _ from hgP c]; have hm := mem_sdiff.mp (hf c)
    by_contra hn; exact hm.2 (mem_biUnion.mpr ⟨a,local_inc (idx_eq c) ha,mem_filter.mpr ⟨hm.1,hn⟩⟩)
  · apply (mem_filter.mp (mem_sdiff.mp (hgL b hp)).1).2
    rw [← joint_inc (heL b hp) ha]; exact inL a

end
end E713.Quotient
