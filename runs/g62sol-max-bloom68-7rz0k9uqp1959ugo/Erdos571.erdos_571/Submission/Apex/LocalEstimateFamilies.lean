import Submission.Apex.TransferInterfaces

/-!
# Localizing clean path families

Fix the two outer endpoints and retain a common positional colouring. The
middle endpoint pairs and each fixed middle pin are then bounded fibres.
A maximal packing of the resulting conflict relation preserves a fixed
fraction of the paths.
-/

namespace Apex.LocalEstimateAux

open Finset Function SimpleGraph
open scoped BigOperators Classical

noncomputable section

set_option autoImplicit false

private theorem exists_max_fibre {α β : Type*} [Fintype β] [Nonempty β]
    (P : Finset α) (f : α → β) :
    ∃ b : β, P.card ≤ Fintype.card β * (P.filter (fun a ↦ f a = b)).card := by
  obtain ⟨b, _, hb⟩ := exists_max_image (univ : Finset β)
    (fun b ↦ (P.filter (fun a ↦ f a = b)).card) univ_nonempty
  refine ⟨b, ?_⟩
  calc
    P.card = ∑ i : β, (P.filter (fun a ↦ f a = i)).card :=
      card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _i : β, (P.filter (fun a ↦ f a = b)).card := sum_le_sum hb
    _ = _ := by simp

private theorem card_prescribed_colourings {ι W C : Type*}
    [Fintype ι] [Fintype W] [Fintype C] (f : ι → W) (hf : Injective f) (target : ι → C) :
    ((univ : Finset (W → C)).filter (fun c ↦ ∀ i, c (f i) = target i)).card =
      Fintype.card C ^ (Fintype.card W - Fintype.card ι) := by
  let A := (univ : Finset ι).image f
  have hA : A.card = Fintype.card ι := by simp [A, card_image_of_injective _ hf]
  let choices (w : W) : Finset C :=
    if h : ∃ i, f i = w then {target (Classical.choose h)} else univ
  have hprod : (univ : Finset (W → C)).filter (fun c ↦ ∀ i, c (f i) = target i) =
      Fintype.piFinset choices := by
    ext c
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc w
      by_cases hw : ∃ i, f i = w
      · simpa only [choices, dif_pos hw, mem_singleton, Classical.choose_spec hw] using
          hc (Classical.choose hw)
      · simp [choices, hw]
    · intro hc i
      have hi : ∃ j, f j = f i := ⟨i, rfl⟩
      have he : Classical.choose hi = i := hf (Classical.choose_spec hi)
      simpa only [choices, dif_pos hi, mem_singleton, he] using hc (f i)
  have hchoice (w : W) : (choices w).card = if w ∉ A then Fintype.card C else 1 := by
    by_cases hw : ∃ i, f i = w <;> simp [choices, A, hw]
  have hcompl : (univ : Finset W).filter (fun w ↦ w ∉ A) = Aᶜ := by ext w; simp
  rw [hprod, Fintype.card_piFinset]
  simp_rw [hchoice]
  rw [← prod_filter, hcompl, prod_const, card_compl, hA]

/-- Averaging all colourings costs a factor of `|C|^|ι|`, independently of
how many host vertices are outside the prescribed positions. -/
private theorem exists_prescribed_colouring {α ι W C : Type*}
    [Fintype ι] [Fintype W] [Fintype C] [Nonempty C]
    (P : Finset α) (f : α → ι → W) (hf : ∀ p ∈ P, Injective (f p)) (target : ι → C) :
    ∃ c : W → C, P.card ≤ Fintype.card C ^ Fintype.card ι *
      (P.filter (fun p ↦ ∀ i, c (f p i) = target i)).card := by
  let Q (c : W → C) := P.filter (fun p ↦ ∀ i, c (f p i) = target i)
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset (W → C))
    (fun c ↦ (Q c).card) univ_nonempty
  refine ⟨c, ?_⟩
  by_cases hP : P.Nonempty
  · obtain ⟨p, hp⟩ := hP
    have hcard := Fintype.card_le_of_injective _ (hf p hp)
    let b := Fintype.card C ^ (Fintype.card W - Fintype.card ι)
    have hpos : 0 < b := pow_pos Fintype.card_pos _
    have hpow : Fintype.card (W → C) = Fintype.card C ^ Fintype.card ι * b := by
      rw [Fintype.card_fun, ← pow_add, Nat.add_sub_of_le hcard]
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      P.card * b = ∑ _p ∈ P, b := by simp
      _ = ∑ p ∈ P, ((univ : Finset (W → C)).filter
          (fun g ↦ ∀ i, g (f p i) = target i)).card :=
        sum_congr rfl (fun p hp ↦ (card_prescribed_colourings (f p) (hf p hp) target).symm)
      _ = ∑ g : W → C, (Q g).card := by
        simp_rw [Q, card_eq_sum_ones, sum_filter]
        exact sum_comm
      _ ≤ ∑ _g : W → C, (Q c).card := sum_le_sum hc
      _ = (Fintype.card C ^ Fintype.card ι * (Q c).card) * b := by
        simp [hpow, Nat.mul_right_comm]
  · simp [(not_nonempty_iff_eq_empty.mp hP)]

/-- A maximal compatible family covers the entire original family by conflict
neighbourhoods. The reflexive conflict counts the chosen paths themselves. -/
private theorem exists_packing {α : Type*} (P : Finset α) (R : α → α → Prop)
    (hSymm : ∀ ⦃p q⦄, R p q → R q p) (hIrrefl : ∀ p, ¬ R p p) (D : ℕ)
    (hcap : ∀ p ∈ P, (P.filter (fun q ↦ ¬ R p q)).card ≤ D) :
    ∃ S : Finset α, S ⊆ P ∧ (S : Set α).Pairwise R ∧ P.card ≤ S.card * D := by
  let candidates := P.powerset.filter (fun S : Finset α ↦ (↑S : Set α).Pairwise R)
  obtain ⟨S, hS, hmax⟩ := exists_max_image candidates card
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨hSP, hpw⟩ := mem_filter.mp hS
  have hSP := mem_powerset.mp hSP
  have hcover : P ⊆ S.biUnion (fun p ↦ P.filter (fun q ↦ ¬ R p q)) := by
    intro p hp
    by_contra hout
    have hcompat : ∀ q ∈ S, R q p := by
      intro q hq
      by_contra h
      exact hout (mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hp, h⟩⟩)
    have hnot : p ∉ S := fun h ↦ hIrrefl p (hcompat p h)
    have hins : ((insert p S : Finset α) : Set α).Pairwise R := by
      intro a ha b hb hab
      have has := mem_insert.mp (mem_coe.mp ha)
      have hbs := mem_insert.mp (mem_coe.mp hb)
      rcases has with rfl | has <;> rcases hbs with rfl | hbs
      · exact (hab rfl).elim
      · exact hSymm (hcompat b hbs)
      · exact hcompat a has
      · exact hpw has hbs hab
    have hle := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hSP), hins⟩)
    rw [card_insert_of_notMem hnot] at hle
    omega
  refine ⟨S, hSP, hpw, ?_⟩
  calc
    _ ≤ (S.biUnion (fun p ↦ P.filter (fun q ↦ ¬ R p q))).card := card_le_card hcover
    _ ≤ ∑ p ∈ S, (P.filter (fun q ↦ ¬ R p q)).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, D := sum_le_sum fun p hp ↦ hcap p (hSP hp)
    _ = _ := by simp

variable {W : Type*}

/-- Coordinate in the tail list, so `0` is the left original, not the apex. -/
def coord (x : W) (p : List W) (i : ℕ) : W := p[i]?.getD x

private theorem coord_eq_getElem {p : List W} {i : ℕ} (x : W) (hi : i < p.length) :
    coord x p i = p[i] := by simp [coord, List.getElem?_eq_getElem hi]

private theorem take_last_eq_coord {p : List W} {i : ℕ} (x : W) (hi : i < p.length) :
    (p.take (i+1)).getLastD x = coord x p i := by
  rw [List.take_succ_eq_append_getElem hi, List.getLastD_concat, coord_eq_getElem x hi]

theorem last_eq_coord {p : List W} {j : ℕ} (x : W) (hlen : p.length = j+1) :
    p.getLastD x = coord x p j := by
  rw [← take_last_eq_coord x (by omega : j < p.length), ← hlen, List.take_length]

theorem coord_inj {G : SimpleGraph W} {x : W} {p : List W} {t i j : ℕ}
    (h : PathFrom G x t p) (hi : i < t) (hj : j < t) (he : coord x p i = coord x p j) : i = j := by
  rw [coord_eq_getElem x (h.length_eq ▸ hi), coord_eq_getElem x (h.length_eq ▸ hj)] at he
  exact ((List.nodup_cons.mp h.nodup).2.getElem_inj_iff).mp he

theorem coord_ne_start {G : SimpleGraph W} {x : W} {p : List W} {t i : ℕ}
    (h : PathFrom G x t p) (hi : i < t) : coord x p i ≠ x := by
  rw [coord_eq_getElem x (h.length_eq ▸ hi)]
  intro e
  exact (List.nodup_cons.mp h.nodup).1 (e ▸ List.getElem_mem (h.length_eq ▸ hi))

theorem coord_step {G : SimpleGraph W} {x : W} {p : List W} {t i : ℕ}
    (h : PathFrom G x t p) (hi : i+1 < t) : G.Adj (coord x p i) (coord x p (i+1)) := by
  have hi' : i+1 < p.length := h.length_eq ▸ hi
  rw [coord_eq_getElem x (by omega : i < p.length), coord_eq_getElem x hi']
  exact List.isChain_iff_getElem.mp h.chain.tail i hi'

theorem start_adj_coord {G : SimpleGraph W} {x : W} {p : List W} {t : ℕ}
    (h : PathFrom G x t p) (ht : 0 < t) : G.Adj x (coord x p 0) := by
  cases p with
  | nil =>
    have hzero : t = 0 := h.length_eq.symm
    omega
  | cons u p =>
    simpa [coord] using (List.isChain_cons_cons.mp h.chain).1

/-- The ordered original endpoints are coordinates 0 and `k+1` in the tail. -/
def endpoints (x : W) (k : ℕ) (p : List W) : W × W := (coord x p 0, coord x p (k+1))

/-- A distinct prescribed colour for each of the `k+2` non-apex positions. -/
def Respects (x : W) (k : ℕ) (c : W → Fin (k+2)) (p : List W) : Prop :=
  ∀ i : Fin (k+2), c (coord x p i.val) = i

/-- Distinct endpoint pairs and no collision at a common interior coordinate.
For paths respecting the same colouring, different coordinates cannot collide. -/
def Separated (x : W) (k : ℕ) (p q : List W) : Prop :=
  endpoints x k p ≠ endpoints x k q ∧
    ∀ i : Fin k, coord x p (i.val+1) ≠ coord x q (i.val+1)

variable [Fintype W]

private theorem exists_outer_fibre [Nonempty W] (G : SimpleGraph W)
    (Good : ℕ → W → List W → Prop) (k : ℕ) :
    ∃ (x y : W) (P : Finset (List W)),
      (cleanPaths G Good (k+1)).card ≤ (Fintype.card W)^2 * P.card ∧
      ∀ p ∈ P, Clean G Good (k+1) x p ∧ p.getLastD x = y := by
  let T := cleanPaths G Good (k+1)
  let f (p : W × List W) := (p.1, p.2.getLastD p.1)
  obtain ⟨⟨x, y⟩, hxy⟩ := exists_max_fibre T f
  let U := T.filter (fun p ↦ f p = (x,y))
  let P := U.image Prod.snd
  have hfirst {p : W × List W} (hp : p ∈ U) : p.1 = x :=
    congrArg Prod.fst (mem_filter.mp hp).2
  have hcard : P.card = U.card :=
    card_image_of_injOn (fun _ hp _ hq he ↦ Prod.ext ((hfirst hp).trans (hfirst hq).symm) he)
  refine ⟨x, y, P, ?_, ?_⟩
  · rw [hcard, pow_two]
    rw [Fintype.card_prod] at hxy
    refine hxy.trans_eq (congrArg (Fintype.card W * Fintype.card W * ·) ?_)
    congr 1
    ext q
    simp [U]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    have h₁ := hfirst hq
    have h₂ : q.2.getLastD q.1 = y := congrArg Prod.snd (mem_filter.mp hq).2
    rw [← h₁]
    exact ⟨mem_cleanPaths.mp (mem_filter.mp hq).1, h₂⟩

private theorem clean_middle {G : SimpleGraph W} {Good : ℕ → W → List W → Prop}
    {k : ℕ} {x y : W} {p : List W} (hp : Clean G Good (k+1) x p) (hy : p.getLastD x = y) :
    let q := (p.take (k+2)).tail
    p = [coord x p 0] ++ q ++ [y] ∧
      q ∈ CriticalFamily.fibre Good (k+1) (coord x p 0) (coord x p (k+1)) := by
  have hlen : p.length = k+3 := hp.1.length_eq
  have hidx : k+2 < p.length := by omega
  have hd : p.drop (k+2) = [y] := by
    rw [List.drop_eq_getElem_cons hidx, ← hlen, List.drop_length]
    have he : coord x p (k+2) = y := (last_eq_coord x hlen).symm.trans hy
    rw [coord_eq_getElem x hidx] at he
    exact congrArg (fun w ↦ [w]) he
  let q := (p.take (k+2)).tail
  have he : [coord x p 0] ++ q = p.take (k+2) := by
    cases p with
    | nil => simp at hlen
    | cons a t => simp [q, coord, show k+2 = (k+1)+1 from rfl]
  have hq : q.length = k+1 := by
    have hl := congrArg List.length he
    rw [List.length_append, List.length_singleton, List.length_take, hlen,
      Nat.min_eq_left (by omega : k+2 ≤ k+3)] at hl
    omega
  have hall : p = [coord x p 0] ++ q ++ [y] := by
    rw [he, ← hd, List.take_append_drop]
  refine ⟨hall, CriticalFamily.mem_fibre.mpr ⟨hq, ?_, ?_⟩⟩
  · simpa only [hq, List.getLastD_cons, List.getLastD_nil] using
      hp.2 _ _ _ hall (by omega) (by omega)
  · calc
      q.getLastD (coord x p 0) = ([coord x p 0] ++ q).getLastD x := by
        simp only [List.singleton_append, List.getLastD_cons]
      _ = _ := by rw [he, take_last_eq_coord x (by omega : k+1 < p.length)]

private theorem card_endpoint_fibre_le {G : SimpleGraph W} {Good : ℕ → W → List W → Prop}
    {k B : ℕ} {x y : W} {P : Finset (List W)}
    (hP : ∀ p ∈ P, Clean G Good (k+1) x p ∧ p.getLastD x = y)
    (hcap : ∀ u v, (CriticalFamily.fibre Good (k+1) u v).card ≤ B) (e : W × W) :
    (P.filter (fun p ↦ endpoints x k p = e)).card ≤ B := by
  let mid (p : List W) := (p.take (k+2)).tail
  have hm {p : List W} (hp : p ∈ P.filter (fun p ↦ endpoints x k p = e)) :
      p = [e.1] ++ mid p ++ [y] ∧ mid p ∈ CriticalFamily.fibre Good (k+1) e.1 e.2 := by
    obtain ⟨hp, he⟩ := mem_filter.mp hp
    rw [← he]
    exact clean_middle (hP p hp).1 (hP p hp).2
  exact (card_le_card_of_injOn mid (fun _ hp ↦ (hm hp).2) (fun _ hp _ hq he ↦
    (hm hp).1.trans (he ▸ (hm hq).1.symm))).trans (hcap _ _)

private theorem card_inner_pin_le {G : SimpleGraph W} {Good : ℕ → W → List W → Prop}
    {k B : ℕ} {x y : W} {P : Finset (List W)}
    (hP : ∀ p ∈ P, Clean G Good (k+1) x p ∧ p.getLastD x = y)
    (hcap : ∀ t, 0 < t → t ≤ k+1 → ∀ u v, (CriticalFamily.fibre Good t u v).card ≤ B)
    (i : Fin k) (v : W) : (P.filter (fun p ↦ coord x p (i.val+1) = v)).card ≤ B * B := by
  have hi := i.isLt
  have hsplit : i.val+2 < k+3 := by omega
  refine CriticalFamily.card_split_fibre_le (j := k+3) (k := i.val+2) hsplit
    (fun p hp ↦ ?_) (hcap _ (by omega) (by omega) x v) (hcap _ (by omega) (by omega) v y)
  obtain ⟨hp, hpin⟩ := mem_filter.mp hp
  obtain ⟨⟨hpath, hsub⟩, hy⟩ := hP p hp
  have hlen : p.length = k+3 := hpath.length_eq
  have hpin' : (p.take (i.val+2)).getLastD x = v :=
    (take_last_eq_coord x (by omega : i.val+1 < p.length)).trans hpin
  have hpre : (p.take (i.val+2)).length = i.val+2 :=
    List.length_take_of_le (by omega)
  have hsuf : (p.drop (i.val+2)).length = k+3-(i.val+2) := by simp [hlen]
  refine ⟨hlen, hy, hpin', ?_, ?_⟩
  · simpa only [hpre, List.getLastD_nil] using
      hsub [] (p.take (i.val+2)) (p.drop (i.val+2)) (List.take_append_drop _ _).symm
        (by omega) (by omega)
  · simpa only [hsuf, hpin'] using
      hsub (p.take (i.val+2)) (p.drop (i.val+2)) [] (by simp) (by omega) (by omega)

private theorem pack_clean_paths {G : SimpleGraph W} {Good : ℕ → W → List W → Prop}
    {k B : ℕ} {x y : W} {P : Finset (List W)}
    (hP : ∀ p ∈ P, Clean G Good (k+1) x p ∧ p.getLastD x = y)
    (hcap : ∀ t, 0 < t → t ≤ k+1 → ∀ u v, (CriticalFamily.fibre Good t u v).card ≤ B) :
    ∃ S : Finset (List W), S ⊆ P ∧ (S : Set (List W)).Pairwise (Separated x k) ∧
      P.card ≤ S.card * (B + k * (B*B) + 1) := by
  refine exists_packing P (Separated x k) (by
    intro _ _ h
    exact ⟨Ne.symm h.1, fun i ↦ Ne.symm (h.2 i)⟩) (fun _ h ↦ h.1 rfl) _ (fun p _ ↦ ?_)
  let E := P.filter (fun q ↦ endpoints x k q = endpoints x k p)
  let I (i : Fin k) := P.filter (fun q ↦ coord x q (i.val+1) = coord x p (i.val+1))
  have hsub : P.filter (fun q ↦ ¬ Separated x k p q) ⊆ E ∪ univ.biUnion I := by
    intro q hq
    obtain ⟨hq, hn⟩ := mem_filter.mp hq
    by_cases he : endpoints x k q = endpoints x k p
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, he⟩)
    · have hi : ∃ i : Fin k, coord x q (i.val+1) = coord x p (i.val+1) := by
        by_contra! h
        exact hn ⟨fun e ↦ he e.symm, fun i e ↦ h i e.symm⟩
      obtain ⟨i, hi⟩ := hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hq, hi⟩⟩)
  have he : E.card ≤ B := card_endpoint_fibre_le hP (hcap _ (by omega) le_rfl) _
  have hi : (univ.biUnion I).card ≤ k * (B*B) := calc
    _ ≤ ∑ i : Fin k, (I i).card := card_biUnion_le
    _ ≤ ∑ _i : Fin k, B*B := sum_le_sum (fun i _ ↦ card_inner_pin_le hP hcap i _)
    _ = _ := by simp
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add he hi).trans (Nat.le_succ _)))

/-- Fix the apices, separate all non-apex positions by colours, and pack
private witnesses. The budget is uniform in the host and the apices. -/
theorem localize [Nonempty W] (G : SimpleGraph W) (Good : ℕ → W → List W → Prop) (k B : ℕ)
    (hcap : ∀ t, 0 < t → t ≤ k+1 → ∀ x y, (CriticalFamily.fibre Good t x y).card ≤ B) :
    ∃ (x y : W) (c : W → Fin (k+2)) (S : Finset (List W)),
      (∀ p ∈ S, PathFrom G x (k+3) p ∧ p.getLastD x = y ∧ Respects x k c p) ∧
      (S : Set (List W)).Pairwise (Separated x k) ∧
      (cleanPaths G Good (k+1)).card ≤
        ((k+2)^(k+2) * (B + k * (B*B) + 1)) * (Fintype.card W)^2 * S.card := by
  obtain ⟨x, y, P, hmass, hP⟩ := exists_outer_fibre G Good k
  obtain ⟨c, hc⟩ := exists_prescribed_colouring P (fun p (i : Fin (k+2)) ↦ coord x p i.val)
    (fun p hp i j he ↦ Fin.ext (coord_inj (hP p hp).1.1 (by omega) (by omega) he)) id
  let Q := P.filter (Respects x k c)
  have hQ : ∀ p ∈ Q, Clean G Good (k+1) x p ∧ p.getLastD x = y :=
    fun p hp ↦ hP p (mem_filter.mp hp).1
  obtain ⟨S, hSQ, hpw, hs⟩ := pack_clean_paths hQ hcap
  refine ⟨x, y, c, S, fun p hp ↦ ⟨(hQ p (hSQ hp)).1.1, (hQ p (hSQ hp)).2,
    (mem_filter.mp (hSQ hp)).2⟩, hpw, ?_⟩
  have hc' : P.card ≤ (k+2)^(k+2) * Q.card := by
    simp only [Fintype.card_fin] at hc
    refine hc.trans_eq (congrArg ((k+2)^(k+2) * ·) (congrArg card ?_))
    ext p
    simp [Q, Respects]
  calc
    _ ≤ (Fintype.card W)^2 * P.card := hmass
    _ ≤ (Fintype.card W)^2 * ((k+2)^(k+2) * Q.card) := Nat.mul_le_mul_left _ hc'
    _ ≤ (Fintype.card W)^2 * ((k+2)^(k+2) * (S.card * (B + k * (B*B) + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
    _ = _ := by ac_rfl

end

end Apex.LocalEstimateAux
