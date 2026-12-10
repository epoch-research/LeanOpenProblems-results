import FormalConjecturesUtil

/-! # Stratified sampling of contiguous residue-class fibers -/

namespace Erdos138.Sample
open Finset
open scoped BigOperators
variable {α : Type*}

/-- First position of the residue-aligned block containing `t`. -/
def source (k q H : ℕ) (t : Fin k) : Fin k :=
  ⟨t.val % q + q * (t.val / q / H * H), by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _).trans_lt
      ((Nat.mod_add_div t.val q).trans_lt t.isLt)⟩

def sites (k q H : ℕ) : Finset (Fin k) := univ.image (source k q H)

@[simp] theorem source_val {k q H : ℕ} (t : Fin k) :
    (source k q H t).val = t.val % q + q*(t.val/q/H*H) := rfl

@[simp] theorem source_div {k q H : ℕ} (hq : 0 < q) (t : Fin k) :
    (source k q H t).val / q = t.val / q / H * H := by
  rw [source_val, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (Nat.mod_lt _ hq), zero_add]

@[simp] theorem source_mod {k q H : ℕ} (t : Fin k) :
    (source k q H t).val % q = t.val % q := by simp [Nat.add_mul_mod_self_left]

theorem sites_le (k q H : ℕ) (hq : 0 < q) (hH : 0 < H) :
    (sites k q H).card ≤ k/H + q := by
  have hsubset : (sites k q H).map Fin.valEmbedding ⊆
      (range q ×ˢ range (k / (q*H)+1)).image (fun x : ℕ × ℕ => x.1 + q * (x.2*H)) := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hx
    obtain ⟨s,_,rfl⟩ := mem_image.mp ht
    apply mem_image.mpr
    refine ⟨(s.val % q, s.val/q/H), mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩, rfl⟩
    rw [Nat.div_div_eq_div_mul]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right s.isLt.le))
  have h1 := (card_le_card hsubset).trans card_image_le
  rw [card_map,card_product,card_range,card_range, Nat.mul_add,Nat.mul_one] at h1
  refine h1.trans (Nat.add_le_add_right ((Nat.le_div_iff_mul_le hH).mpr ?_) _)
  simpa [mul_assoc,mul_left_comm,mul_comm] using Nat.div_mul_le_self k (q*H)

def height (k A r : ℕ) : ℕ := max 1 (k/(A*r))

lemma height_pos (k A r : ℕ) : 0 < height k A r := Nat.zero_lt_one.trans_le (le_max_left ..)

lemma sites_le_of_height {k q A r : ℕ} (hA : 0 < A) (hq : 0 < q) (hqr : q ≤ r) :
    (sites k q (height k A r)).card ≤ (2*A+1)*r := by
  have hr : 0 < r := hq.trans_le hqr
  have hAr := Nat.mul_pos hA hr
  have hH := height_pos k A r
  apply (sites_le _ _ _ hq hH).trans
  have hmid := Nat.lt_mul_div_succ k hAr
  have hfac : k/(A*r)+1 ≤ 2*height k A r := by dsimp [height]; omega
  have hlt : k < (2*(A*r))*height k A r := by
    calc k < A*r*(k/(A*r)+1) := hmid
         _ ≤ A*r*(2*height k A r) := Nat.mul_le_mul_left _ hfac
         _ = _ := by ring
  have hd := (Nat.div_lt_iff_lt_mul hH).mpr hlt
  calc k/height k A r + q ≤ 2*(A*r)+r := Nat.add_le_add hd.le hqr
       _ = _ := by ring

lemma height_error_budget {k A r : ℕ} : r*(height k A r - 1) ≤ k/A := by
  by_cases ha : A=0
  · simp [ha,height]
  apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ha)).mpr
  have hh : height k A r - 1 ≤ k/(A*r) := by dsimp [height]; generalize k/(A*r) = a; omega
  calc (r*(height k A r - 1))*A = (height k A r - 1)*(A*r) := by ring
       _ ≤ _ := (Nat.mul_le_mul_right _ hh).trans (Nat.div_mul_le_self _ _)

variable [DecidableEq α]

def count {k : ℕ} (f : Fin k → α) (z : α) : ℕ := (univ.filter fun t => f t = z).card

def labels {k : ℕ} (f : Fin k → α) : Finset α := univ.image f

def Intervals {k : ℕ} (f : Fin k → α) (q : ℕ) : Prop :=
  ∀ z, ∃ j lo hi : ℕ, ∀ t : Fin k, f t = z ↔ t.val%q = j ∧ lo ≤ t.val/q ∧ t.val/q < hi

def ConvexFibers {k : ℕ} (f : Fin k → α) (q : ℕ) : Prop :=
  (∀ s t, f s = f t → s.val%q = t.val%q) ∧
  (∀ a b t : Fin k, f a = f b → a.val ≤ t.val → t.val ≤ b.val → t.val%q = a.val%q → f t = f a)

theorem intervals_of_convex {k q : ℕ} {f : Fin k → α} (h : ConvexFibers f q) : Intervals f q := by
  classical
  intro z
  let T := univ.filter fun t : Fin k => f t = z
  by_cases he : T.Nonempty
  · let a := T.min' he
    let b := T.max' he
    have hfa : f a = z := (mem_filter.mp (T.min'_mem he)).2
    have hfb : f b = z := (mem_filter.mp (T.max'_mem he)).2
    refine ⟨a.val%q, a.val/q, b.val/q+1, fun t => ⟨?_,?_⟩⟩
    · intro ht
      have hm : t ∈ T := by simp [T,ht]
      exact ⟨h.1 _ _ (ht.trans hfa.symm),Nat.div_le_div_right (T.min'_le t hm), Nat.lt_succ_of_le (Nat.div_le_div_right (T.le_max' t hm))⟩
    · rintro ⟨hmod, hlo, hhi⟩
      have hmodb := h.1 _ _ (hfa.trans hfb.symm)
      have hle1 : a.val ≤ t.val := by
        calc a.val = a.val%q + q*(a.val/q) := (Nat.mod_add_div ..).symm
             _ ≤ t.val%q + q*(t.val/q) := by rw [hmod]; gcongr
             _ = _ := Nat.mod_add_div ..
      have hle2 : t.val ≤ b.val := by
        calc t.val = t.val%q + q*(t.val/q) := (Nat.mod_add_div ..).symm
             _ ≤ b.val%q + q*(b.val/q) := by rw [hmod,hmodb]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hhi)) _
             _ = _ := Nat.mod_add_div ..
      exact (h.2 a b t (hfa.trans hfb.symm) hle1 hle2 hmod).trans hfa
  · refine ⟨0,0,0,fun t => ?_⟩
    simp only [Nat.not_lt_zero, and_false, iff_false]
    exact fun ht => he ⟨t,by simp [T,ht]⟩

private theorem card_le_width {k q : ℕ} {U : Finset (Fin k)} {j l w : ℕ}
    (h : ∀ t ∈ U, t.val % q = j ∧ l ≤ t.val/q ∧ t.val/q < l+w) : U.card ≤ w := by
  let V := Ico l (l+w)
  have hc : U.card ≤ V.card := by
    apply card_le_card_of_injOn (fun t : Fin k => t.val/q)
    · intro t ht
      exact mem_Ico.mpr (h t ht).2
    · intro s hs t ht he
      change s.val / q = t.val / q at he
      have hj := (h s hs).1.trans (h t ht).1.symm
      apply Fin.ext
      calc s.val = s.val%q + q*(s.val/q) := (Nat.mod_add_div ..).symm
           _ = _ := by rw [hj,he,Nat.mod_add_div]
  simpa [V] using hc

theorem sample_count_bounds {k q H : ℕ} (hq : 0 < q) (hH : 0 < H) {f : Fin k → α}
    (h : Intervals f q) (z : α) :
    count f z ≤ count (f ∘ source k q H) z + (H-1) ∧ count (f ∘ source k q H) z ≤ count f z + (H-1) := by
  classical
  obtain ⟨j,lo,hi,hz⟩ := h z
  let S := univ.filter fun t : Fin k => f t = z
  let T := univ.filter fun t : Fin k => f (source k q H t) = z
  suffices U : (S \ T).card ≤ H-1 ∧ (T \ S).card ≤ H-1 by
    have h1 : S.card ≤ (S \ T).card + T.card := card_le_card_sdiff_add_card
    have h2 : T.card ≤ (T \ S).card + S.card := card_le_card_sdiff_add_card
    change S.card ≤ T.card+(H-1) ∧ T.card ≤ S.card+(H-1)
    omega
  have havg (t : Fin k) : (source k q H t).val/q ≤ t.val/q ∧ t.val/q < (source k q H t).val/q + H := by
    rw [source_div hq]
    exact ⟨Nat.div_mul_le_self .., by have hv := Nat.lt_mul_div_succ (t.val/q) hH; rwa [Nat.mul_add, Nat.mul_one, Nat.mul_comm H (t.val/q/H)] at hv⟩
  constructor
  · apply card_le_width (j := j) (l := lo)
    intro t ht
    obtain ⟨hs,ht⟩ := mem_sdiff.mp ht
    obtain ⟨hr,hl,hu⟩ := (hz t).mp (mem_filter.mp hs).2
    have hnot : ¬ f (source k q H t) = z := by simpa [T] using ht
    have hsmod : (source k q H t).val%q = j := (source_mod _).trans hr
    have hlo' : (source k q H t).val/q < lo := by
      have := mt (hz (source k q H t)).mpr hnot
      have := havg t
      omega
    have := havg t
    exact ⟨hr,hl,by omega⟩
  · apply card_le_width (j := j) (l := hi)
    intro t ht
    obtain ⟨ht,hs⟩ := mem_sdiff.mp ht
    obtain ⟨hr,hl,hu⟩ := (hz (source k q H t)).mp (mem_filter.mp ht).2
    have hnot : ¬ f t = z := by simpa [S] using hs
    have hmod : t.val%q=j := (source_mod _).symm.trans hr
    have hhi' : hi ≤ t.val/q := by
      have := mt (hz t).mpr hnot
      have := havg t
      omega
    have := havg t
    exact ⟨hmod,hhi',by omega⟩

theorem hist_l1_error {k q H : ℕ} (hq : 0 < q) (hH : 0 < H) {f : Fin k → α}
    (hf : Intervals f q) : ∑ z ∈ labels f,
      |(count f z : ℝ) - (count (f ∘ source k q H) z : ℝ)| ≤ (labels f).card * ((H-1 : ℕ) : ℝ) := by
  calc _ ≤ ∑ _z ∈ labels f, ((H-1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro z _
        obtain ⟨l,r⟩ := sample_count_bounds hq hH hf z
        exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (by exact_mod_cast (Nat.add_comm .. ▸ l)),sub_le_iff_le_add.mpr (by exact_mod_cast (Nat.add_comm .. ▸ r))⟩
       _ = _ := by simp

theorem hist_l1_height {k q A : ℕ} (hq : 0 < q) {f : Fin k → α}
    (hf : Intervals f q) : ∑ z ∈ labels f,
      |(count f z : ℝ) - (count (f ∘ source k q (height k A (labels f).card)) z : ℝ)| ≤ (k/A : ℕ) := by
  exact (hist_l1_error hq (height_pos ..) hf).trans (by exact_mod_cast (height_error_budget (k:=k) (A:=A) (r:=(labels f).card)))

end Erdos138.Sample