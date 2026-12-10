import Submission.E713.ShadowRows

/-! # One owner per distinct ordered shadow pair

Only small *row-owner fibers* are discarded. There is one charge per
(owner, incident vertex) rather than per square on the owner.
-/
namespace E713.Shadow
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (t r : ℝ)

def eligible (W : V × V) := W.1 ≠ W.2 ∧ t ≤ (cn G W.1 W.2 : ℝ)
def touched (x y : V) := x ≠ y ∧ ∃ W, eligible G t W ∧ x ∈ mates G W.1 W.2 ∧ y ∈ mates G W.1 W.2
lemma touched_symm {x y : V} (h : touched G t x y) : touched G t y x := by
  obtain ⟨hne,W,hw,hx,hy⟩ := h; exact ⟨hne.symm,W,hw,hy,hx⟩
lemma shadow_eq : shadow G t = (univ.filter fun p : V × V ↦ touched G t p.1 p.2).card := by
  unfold shadow; congr 1; ext ⟨x,y⟩; simp only [mem_filter,mem_univ,true_and,touched,eligible,Prod.exists,mates,mem_inter,G.mem_neighborFinset]; constructor
  · rintro ⟨hne,a,b,hab,ht,⟨hxa,hya⟩,hxb,hyb⟩; exact ⟨hne,a,b,⟨hab,ht⟩,⟨hxa.symm,hxb.symm⟩,hya.symm,hyb.symm⟩
  · rintro ⟨hne,a,b,⟨hab,ht⟩,⟨hax,hbx⟩,hay,hby⟩; exact ⟨hne,a,b,hab,ht,⟨hax.symm,hay.symm⟩,hbx.symm,hby.symm⟩

def owner (x y : V) : V × V := if h : touched G t x y then h.2.choose else Classical.arbitrary _
lemma owner_valid {x y : V} (h : touched G t x y) : let W := owner G t x y; eligible G t W ∧ x ∈ mates G W.1 W.2 ∧ y ∈ mates G W.1 W.2 := by
  simpa [owner,h] using h.2.choose_spec

def fiber (x : V) (W : V × V) := univ.filter fun y ↦ touched G t x y ∧ owner G t x y = W

def largeBag (x y : V) : Finset V := let F := fiber G t x (owner G t x y); if r ≤ (F.card : ℝ) then F else ∅
lemma mem_large {x y h : V} : h ∈ largeBag G t r x y ↔
    r ≤ ((fiber G t x (owner G t x y)).card : ℝ) ∧ touched G t x h ∧ owner G t x h = owner G t x y := by
  unfold largeBag; dsimp only; split <;> simp_all [fiber]

/-- Unused pairs get empty bags, including pairs on which `owner` has merely
its arbitrary default value. -/
def rowData : Rows G r where
  bag x y := if touched G t x y then largeBag G t r x y else ∅
  group := by
    intro x y h hh; split_ifs at hh with hy; swap; simp at hh
    obtain ⟨_,ht,ho⟩ := (mem_large G t r).mp hh; simp [hy,ht,largeBag,ho]
  self := by
    intro x y h hh; split_ifs at hh with hy; swap; simp at hh
    simp only [hy,if_true]; exact (mem_large G t r).mpr ⟨((mem_large G t r).mp hh).1,hy,rfl⟩
  big := by
    intro x y hh; split_ifs at hh with hy; swap; simp at hh
    have hl := ((mem_large G t r).mp hh).1; simpa [hy,largeBag,hl] using hl
  wit x y := ![(owner G t x y).1,(owner G t x y).2]
  sep := by
    intro x y hh; split_ifs at hh with hy; swap; simp at hh
    have hn := (owner_valid G t hy).1.1
    intro i j he; fin_cases i <;> fin_cases j <;> first | rfl | exact (hn he).elim | exact (hn he.symm).elim
  left := by
    intro x y hh i; split_ifs at hh with hy; swap; simp at hh
    obtain ⟨a,b⟩ := mem_inter.mp (owner_valid G t hy).2.1
    fin_cases i <;> exact (G.mem_neighborFinset ..).mp (by assumption)
  right := by
    intro x y h hh i; split_ifs at hh with hy; swap; simp at hh
    obtain ⟨_,ht,ho⟩ := (mem_large G t r).mp hh
    have hv := (owner_valid G t ht).2.2; rw [ho] at hv
    obtain ⟨a,b⟩ := mem_inter.mp hv
    fin_cases i <;> exact (G.mem_neighborFinset ..).mp (by assumption)

private lemma arc_spec {x y : V} : (rowData G t r).arc x y ↔
    touched G t x y ∧ r ≤ ((fiber G t x (owner G t x y)).card : ℝ) := by
  change y ∈ (if _ then _ else ∅) ↔ _
  split_ifs <;> simp_all [mem_large]

private lemma missing_bound (hr : 0 < r) :
    (∑ x, ∑ y, bit (touched G t x y ∧ ¬ (rowData G t r).arc x y)) ≤ r * tail G t := by
  let s x := univ.filter fun y ↦ touched G t x y ∧ ¬ (rowData G t r).arc x y
  let e (W : V × V) x := eligible G t W ∧ x ∈ mates G W.1 W.2
  have hrow (x W) : (((s x).filter fun y ↦ owner G t x y = W).card : ℝ) ≤ r * bit (e W x) := by
    by_cases hn : ((s x).filter fun y ↦ owner G t x y = W).Nonempty
    · obtain ⟨y,hy⟩ := hn; obtain ⟨hm,rfl⟩ := mem_filter.mp hy; obtain ⟨ht,hn⟩ := (mem_filter.mp hm).2
      have hval := owner_valid G t ht
      have hh : e (owner G t x y) x := ⟨hval.1,hval.2.1⟩
      simp only [bit,if_pos hh,mul_one]
      apply le_trans _ (le_of_lt (lt_of_not_ge fun h ↦ hn ((arc_spec G t r).mpr ⟨ht,h⟩)))
      exact_mod_cast card_le_card (show ((s x).filter fun z ↦ owner G t x z = owner G t x y) ⊆ fiber G t x (owner G t x y) from fun z hz ↦ mem_filter.mpr ⟨mem_univ _,((mem_filter.mp (mem_filter.mp hz).1).2).1,(mem_filter.mp hz).2⟩)
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]; exact mul_nonneg hr.le (bit_nn _)
  have hinc (W : V × V) : ∑ x, bit (e W x) = (if t ≤ (cn G W.1 W.2 : ℝ) then (cn G W.1 W.2 : ℝ) else 0) := by
    by_cases he : eligible G t W
    · rw [if_pos he.2]; simp only [e,he,true_and,bit]
      rw [Finset.sum_ite_mem_eq]; simp [cn,he.1,mates]
    · by_cases hn : W.1 = W.2
      · simp [e,he,bit,cn,hn]
      · have ht : ¬ t ≤ (cn G W.1 W.2 : ℝ) := fun ht ↦ he ⟨hn,ht⟩
        simp [e,he,bit,ht]
  calc
    _ = ∑ x, ((s x).card : ℝ) := by
      apply sum_congr rfl; intro x _; unfold bit s; convert! sum_boole (R := ℝ) (fun y ↦ touched G t x y ∧ ¬ (rowData G t r).arc x y) univ using 3
    _ = ∑ x, ∑ W, (((s x).filter fun y ↦ owner G t x y = W).card : ℝ) := by
      apply sum_congr rfl; intro x _; norm_cast; rw [sum_card_fiberwise_eq_card_filter]; simp
    _ ≤ ∑ x, ∑ W, r * bit (e W x) := sum_le_sum fun x _ ↦ sum_le_sum fun W _ ↦ hrow x W
    _ = _ := by rw [sum_comm]; simp only [← mul_sum,hinc,Fintype.sum_prod_type,tail,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

theorem owner_bound (hr : 0 < r) : (shadow G t : ℝ) / (size V)^2 ≤
    (rowData G t r).density + 2 * r * tail G t / (size V)^2 := by
  let R := rowData G t r
  let loss x y := bit (touched G t x y ∧ ¬ R.arc x y)
  have h (x y) : bit (touched G t x y) ≤ bit (R.coupled x y) + loss x y + loss y x := by
    by_cases ht : touched G t x y
    · have hy := touched_symm G t ht; by_cases a : R.arc x y <;> by_cases b : R.arc y x <;> simp [Rows.coupled,loss,bit,ht,hy,a,b]
    · exact (show bit (touched G t x y) = 0 by simp [bit,ht]).le.trans (by exact add_nonneg (add_nonneg (bit_nn _) (bit_nn _)) (bit_nn _))
  have hle := av_mono fun x ↦ av_mono (h x)
  change av (fun x ↦ av fun y ↦ bit (touched G t x y)) ≤ _ at hle
  simp only [av_add] at hle
  have hswap := av_swap loss
  have heq : av (fun x ↦ av fun y ↦ bit (touched G t x y)) = (shadow G t : ℝ) / size V ^ 2 := by
    rw [← av_prod (fun p ↦ bit (touched G t p.1 p.2)),av_set,shadow_eq,size,Fintype.card_prod,Nat.cast_mul,sq]
  rw [heq] at hle
  have hres : av (fun x ↦ av (loss x)) ≤ r*tail G t / (size V)^2 := by
    simp only [av,← sum_div,div_div,sq]; apply div_le_div_of_nonneg_right (missing_bound G t r hr) (by positivity)
  change _ ≤ R.density + _
  change _ ≤ R.density + av (fun x ↦ av (loss x)) + av (fun y ↦ av fun x ↦ loss x y) at hle
  rw [← hswap] at hle
  calc _ ≤ _ := hle
       _ ≤ R.density + r*tail G t/(size V)^2 + r*tail G t/(size V)^2 := add_le_add (add_le_add_right hres _) hres
       _ = _ := by ring

end
end E713.Shadow
