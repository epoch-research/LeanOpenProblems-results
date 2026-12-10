import FormalConjecturesUtil

/-! A rainbow edge coloring of the bipartite incidence graph of the middle layers
of the thirteen-element Boolean lattice. At either endpoint each color occurs once. -/

namespace E97Mid
open Finset
open Fin.NatCast
noncomputable section
abbrev U := Fin 13
abbrev L := {s : Finset U // s.card = 7}
abbrev R := {s : Finset U // s.card = 6}
abbrev E := L × Fin 7

def rk (s : Finset U) (i : U) : ℕ := ((Finset.Iio i).filter (· ∈ s)).card

private theorem rk_lt_card (s : Finset U) {i : U} (hi : i ∈ s) : rk s i < s.card := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun x hx ↦ (Finset.mem_filter.mp hx).2)).mpr
  exact ⟨i, hi, by simp⟩

private theorem rk_strict (s : Finset U) {i j : U} (hi : i ∈ s) (h : i < j) : rk s i < rk s j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨i, by simpa using And.intro h hi, by simp⟩
  · intro x hx
    obtain ⟨hlt, hmem⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp hlt) h), hmem⟩

def rankPerm (s : Finset U) (hs : s.card = 7) : ↥s ≃ Fin 7 :=
  let f : ↥s → Fin 7 := fun i ↦ ⟨rk s i.val, hs ▸ rk_lt_card s i.property⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr ⟨by
    apply StrictMono.injective
    intro a b hab
    exact rk_strict s a.property hab, by simp [hs]⟩

private theorem rankPerm_cast (s : Finset U) (hs : s.card = 7) (i : s) :
    rankPerm s hs i = (Nat.cast (rk s i.val) : Fin 7) := by
  ext; change rk s i.val = ↑(Nat.cast (rk s i.val) : Fin 7); simp [Fin.val_natCast, Nat.mod_eq_of_lt (hs ▸ rk_lt_card s i.property)]

def label (s : Finset U) : Fin 7 := ∑ j ∈ s, (Nat.cast j.val : Fin 7)

def eraseColor (a : L) : ↥a.val ≃ Fin 7 :=
  (rankPerm a.val a.property).trans (Equiv.subRight (label a.val))

private theorem eraseColor_val (a : L) (i : a.val) :
    eraseColor a i = (Nat.cast (rk a.val i.val) : Fin 7) - label a.val := by
  change rankPerm a.val a.property i - label a.val = _; rw [rankPerm_cast]

private theorem compl_card (b : R) : b.valᶜ.card = 7 := by simp [Finset.card_compl, b.property]

def insColor (b : R) : ↥(b.valᶜ : Finset U) ≃ Fin 7 :=
  ((rankPerm b.valᶜ (compl_card b)).trans (Equiv.neg _)).trans (Equiv.subRight (label b.val))

private theorem insColor_val (b : R) (i : (b.valᶜ : Finset U)) :
    insColor b i = -(Nat.cast (rk b.valᶜ i.val) : Fin 7) - label b.val := by
  change -(rankPerm b.valᶜ (compl_card b) i) - label b.val = _; rw [rankPerm_cast]

private theorem comp_and_rk (s : Finset U) (i : U) : rk s i + rk sᶜ i = i.val := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.Iio i) (fun j ↦ j ∈ s)
  simpa [rk] using h

private theorem rk_erase (s : Finset U) (i : U) : rk (s.erase i) i = rk s i := by
  unfold rk
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_erase]
  grind

private theorem color_coherent (a : L) (b : R) (i : a.val) (h : b.val = a.val.erase i.val)
    (h' : i.val ∈ (b.valᶜ : Finset U)) : eraseColor a i = insColor b ⟨i.val, h'⟩ := by
  rw [eraseColor_val, insColor_val]
  have h1 : (Nat.cast (rk a.val i.val) : Fin 7) + (Nat.cast (rk b.valᶜ i.val) : Fin 7) = (Nat.cast i.val.val : Fin 7) := by
    rw [← Nat.cast_add, ← rk_erase a.val, ← h, comp_and_rk]
  have h2 : label b.val + (Nat.cast i.val.val : Fin 7) = label a.val := by
    rw [h]; exact Finset.sum_erase_add a.val _ i.property
  dsimp only
  rw [← h2, ← h1]
  abel

def idx (e : E) : U := ((eraseColor e.1).symm e.2).val

theorem idx_mem (e : E) : idx e ∈ e.1.val := ((eraseColor _).symm _).property

def dst (e : E) : R := ⟨e.1.val.erase (idx e), by
  rw [Finset.card_erase_of_mem (idx_mem e), e.1.property]⟩

theorem dst_val (e : E) : (dst e).val = e.1.val.erase (idx e) := rfl

def srcOf (b : R) (c : Fin 7) : L :=
  let i := (insColor b).symm c
  ⟨insert i.val b.val, by rw [Finset.card_insert_of_notMem <| Finset.mem_compl.mp i.property, b.property]⟩

private theorem idx_from (b : R) (c : Fin 7) : idx (srcOf b c, c) = ((insColor b).symm c).val := by
  let i := (insColor b).symm c
  let a := srcOf b c
  have ha : a.val = insert i.val b.val := rfl
  have hi : i.val ∈ a.val := ha ▸ Finset.mem_insert_self _ _
  have h : b.val = a.val.erase i.val := by rw [ha, Finset.erase_insert (Finset.mem_compl.mp i.property)]
  have hc := color_coherent a b ⟨i.val,hi⟩ h i.property
  have hc' : eraseColor a ⟨i.val,hi⟩ = c := hc.trans ((insColor b).apply_symm_apply c)
  exact congrArg Subtype.val ((eraseColor a).symm_apply_eq.mpr hc'.symm)

theorem dst_from (b : R) (c : Fin 7) : dst (srcOf b c, c) = b := by
  apply Subtype.ext
  rw [dst_val, idx_from]
  exact Finset.erase_insert (Finset.mem_compl.mp (((insColor b).symm c).property))

private theorem from_dst (a : L) (c : Fin 7) : srcOf (dst (a,c)) c = a := by
  let i := (eraseColor a).symm c
  let b := dst (a,c)
  have hb : b.val = a.val.erase i.val := rfl
  have hi : i.val ∈ b.valᶜ := by rw [hb]; simp
  have hc := color_coherent a b i hb hi
  have hc' : c = insColor b ⟨i.val,hi⟩ := ((eraseColor a).apply_symm_apply c).symm.trans hc
  have he := (insColor b).symm_apply_eq.mpr hc'
  apply Subtype.ext
  change insert (((insColor b).symm c).val) b.val = a.val
  rw [he]; change insert i.val b.val = a.val; rw [hb, Finset.insert_erase i.property]

def matchEquiv (c : Fin 7) : L ≃ R where
  toFun a := dst (a,c)
  invFun b := srcOf b c
  left_inv a := from_dst a c
  right_inv b := dst_from b c

theorem ends_inj : Function.Injective (fun e : E ↦ (e.1, dst e)) := by
  intro ⟨a,c⟩ ⟨a',c'⟩ h
  obtain ⟨rfl, hd⟩ := Prod.mk.inj h
  congr 1
  apply (eraseColor a).symm.injective
  apply Subtype.ext
  exact (Finset.erase_inj _ (idx_mem (a,c))).mp (congrArg Subtype.val hd)

def vote (e : E) : Bool := decide (3 ≤ e.2.val)

theorem left_count (a : L) : (Finset.univ.filter (fun e : E ↦ e.1 = a ∧ vote e = false)).card = 3 := by
  let t := Finset.univ.filter (fun c : Fin 7 ↦ c.val < 3)
  have h : (Finset.univ.filter (fun e : E ↦ e.1 = a ∧ vote e = false)) = t.image (a, ·) := by
    ext ⟨l,c⟩; simp [t, vote]; tauto
  rw [h, Finset.card_image_of_injective _ (by intro x y hc; exact (Prod.mk.inj hc).2)]
  decide

theorem right_count (b : R) : (Finset.univ.filter (fun e : E ↦ dst e = b ∧ vote e = true)).card = 4 := by
  let t := Finset.univ.filter (fun c : Fin 7 ↦ 3 ≤ c.val)
  have h : (Finset.univ.filter (fun e : E ↦ dst e = b ∧ vote e = true)) = t.image (fun c ↦ (srcOf b c,c)) := by
    ext ⟨a,c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, vote, decide_eq_true_eq,
      Finset.mem_image, t, Prod.mk.injEq]; constructor
    · rintro ⟨he, hc⟩; exact ⟨c, hc, he ▸ from_dst a c, rfl⟩
    · rintro ⟨c',hc,hx,rfl⟩; subst a; exact ⟨dst_from _ _, hc⟩
  rw [h, Finset.card_image_of_injective _ (by intro x y hc; exact (Prod.mk.inj hc).2)]
  decide

instance : Nonempty R := ⟨⟨{0,1,2,3,4,5}, by decide⟩⟩
instance : Nonempty L := ⟨⟨{0,1,2,3,4,5,6}, by decide⟩⟩

end
end E97Mid
