import Submission.ShadowMomentSampling
import Submission.ShadowMomentPattern

/-! Clean lists, their bounded-multiplicity coordinates, qualitative KST
inside a star (also for multisets with bounded fibres), and cyclic hexagons. -/

namespace Shadow713.Moment
open Finset Function SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {X I S Z : Type*} [Fintype X] [Fintype I] [Fintype S]

def Clash (u : S → X → Z) (f : I → X) : Prop :=
  ∃ (i j : I) (a b : S), i ≠ j ∧ u a (f i) = u b (f j)

theorem clash_bound [DecidableEq I] [Nonempty X] (u : S → X → Z) (b : ℝ)
    (hb : 0 ≤ b) (hu : ∀ a z, prob (fun x ↦ u a x = z) ≤ b) :
    prob (Clash (I := I) u) ≤ (Fintype.card I : ℝ)^2 * (Fintype.card S : ℝ)^2 * b := by
  let bad (k : (I × I) × (S × S)) (f : I → X) := k.1.1 ≠ k.1.2 ∧ u k.2.1 (f k.1.1) = u k.2.2 (f k.1.2)
  calc
    _ ≤ ∑ k, prob (bad k) := prob_union_bound _ _ fun _ ⟨i,j,a,b,h⟩ ↦ ⟨((i,j),a,b),mem_univ _,h⟩
    _ ≤ ∑ _ : (I × I) × (S × S), b := by
      apply sum_le_sum; rintro ⟨⟨i,j⟩,a,d⟩ _; by_cases h : i = j
      · subst j; simpa [bad,prob_eq] using hb
      · exact (prob_mono fun _ hh ↦ hh.2).trans (collision (u a) (u d) b (hu d) i j h)
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]; ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def starCut (δ : ℝ) := (16^2 * 64 : ℝ) / δ^64

/-- Qualitative hereditary KST. `f` need not be injective; the extraction
is on the actual labels `f x`, not just on indices. -/
theorem star_sparse (hG : J.Free G) (p : V) (f : X → V) (hs : ∀ x, G.Adj (f x) p)
    (hf : ∀ v, (univ.filter fun x ↦ f x = v).card ≤ 64) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : starCut δ < (Fintype.card X : ℝ)) : edgeProb (fun x y ↦ ¬ Light G (f x) (f y)) ≤ δ := by
  have hpos : 0 < (Fintype.card X : ℝ) := lt_trans (by unfold starCut; positivity) hlarge
  have : Nonempty X := Fintype.card_pos_iff.mp (by exact_mod_cast hpos)
  let R (x y : X) := ¬ Light G (f x) (f y)
  let u (_ : Unit) := f
  have hc : prob (Box (a := 8) (b := 8) R) ≤ prob (Clash (I := Fin 8 ⊕ Fin 8) u) := by
    apply prob_mono; intro t h; by_contra hh
    have ht : Injective (f ∘ t) := by
      intro i j e; by_contra hij; exact hh ⟨i,j,(),(),hij,e⟩
    exact hG (contains_of_rich_box p (f ∘ t) ht (fun i ↦ hs _) h)
  have hc' := clash_bound (I := Fin 8 ⊕ Fin 8) u (64 / (Fintype.card X : ℝ)) (by positivity) (by
    intro _ v; rw [prob_eq]; gcongr; exact_mod_cast hf v)
  norm_num at hc'
  by_contra! h
  have hh := (box_lower 7 7 R).trans (hc.trans hc')
  change (edgeProb R ^ 8)^8 ≤ 256 * (64 / (Fintype.card X : ℝ)) at hh
  have h1 : δ^64 ≤ (16^2 * 64) / (Fintype.card X : ℝ) := by
    calc δ^64 ≤ edgeProb R ^64 := pow_le_pow_left₀ hδ.le h.le _
         _ = (edgeProb R ^ 8)^8 := pow_mul _ 8 8
         _ ≤ _ := hh.trans_eq (by ring)
  have := (le_div_iff₀ hpos).mp h1
  have := (div_lt_iff₀ (pow_pos hδ 64)).mp hlarge
  linarith only [‹δ ^ 64 * _ ≤ _›, ‹_ < _ * δ^64›]

abbrev Pair (V : Type*) := V × V

def Clean (G : SimpleGraph V) (p z : V) (e : Pair V) : Prop :=
  Path3 G p e.1 e.2 z ∧ Light G p e.2 ∧ Light G z e.1

def cleanList (G : SimpleGraph V) (p z : V) := univ.filter (Clean G p z)
abbrev Entry (G : SimpleGraph V) (p z : V) := ↥(cleanList G p z)
def cap (G : SimpleGraph V) (p z : V) : ℝ := (cleanList G p z).card

theorem ent {p z : V} (i : Entry G p z) : Clean G p z i.val := (mem_filter.mp i.2).2

theorem card_entry (p z : V) : (Fintype.card (Entry G p z) : ℝ) = cap G p z := by simp [cap]

theorem cap_nonneg (p z : V) : 0 ≤ cap G p z := by unfold cap; positivity

theorem root_fibre (p z v : V) : (univ.filter fun e : Entry G p z ↦ e.val.1 = v).card ≤ 64 := by
  by_cases h : Light G z v
  · refine le_trans (card_le_card_of_injOn (t := common G z v) (fun e : Entry G p z ↦ e.val.2) ?_ ?_) h.2.le
    · intro e he; rw [← (mem_filter.mp he).2]; exact mem_filter.mpr ⟨mem_univ _,(ent e).1.2.2.1.symm,(ent e).1.2.1⟩
    · intro e he f hf h'; exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h')
  · have hem : (univ.filter fun e : Entry G p z ↦ e.val.1 = v) = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦
        h ((mem_filter.mp he).2 ▸ (ent e).2.2)
    rw [hem]; simp

theorem mid_fibre (p z v : V) : (univ.filter fun e : Entry G p z ↦ e.val.2 = v).card ≤ 64 := by
  by_cases h : Light G p v
  · refine le_trans (card_le_card_of_injOn (t := common G p v) (fun e : Entry G p z ↦ e.val.1) ?_ ?_) h.2.le
    · intro e he; rw [← (mem_filter.mp he).2]; exact mem_filter.mpr ⟨mem_univ _,(ent e).1.1,(ent e).1.2.1.symm⟩
    · intro e he f hf h'; exact Subtype.ext (Prod.ext h' ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm))
  · have hem : (univ.filter fun e : Entry G p z ↦ e.val.2 = v) = ∅ := eq_empty_iff_forall_notMem.mpr fun e he ↦
        h ((mem_filter.mp he).2 ▸ (ent e).2.1)
    rw [hem]; simp

def coord {p z : V} (s : Bool) (e : Entry G p z) : V := if s then e.val.2 else e.val.1

theorem coord_bound (p z : V) (s : Bool) (v : V) : prob (fun e : Entry G p z ↦ coord s e = v) ≤ 64 / cap G p z := by
  rw [prob_eq, card_entry]; apply div_le_div_of_nonneg_right _ (cap_nonneg _ _)
  cases s
  · exact_mod_cast root_fibre (G := G) p z v
  · exact_mod_cast mid_fibre (G := G) p z v

/-- The three columns of a cyclic word are its antipodal pairs, always
written with the new pole first. -/
def Link (G : SimpleGraph V) (a b : Pair V) : Prop :=
  Light G a.1 b.1 ∧ Light G a.2 b.2 ∧ G.Adj a.1 b.2 ∧ G.Adj b.1 a.2

theorem link_symm {a b : Pair V} (h : Link G a b) : Link G b a :=
  ⟨(light_comm ..).mp h.1,(light_comm ..).mp h.2.1,h.2.2.2,h.2.2.1⟩

def Hex (G : SimpleGraph V) (a b c : Pair V) : Prop := a.1 ≠ a.2 ∧ b.1 ≠ b.2 ∧ c.1 ≠ c.2 ∧
  Link G a b ∧ Link G b c ∧ Link G c a

theorem hex_rot {a b c : Pair V} (h : Hex G a b c) : Hex G b c a :=
  ⟨h.2.1,h.2.2.1,h.1,h.2.2.2.2.1,h.2.2.2.2.2,h.2.2.2.1⟩

theorem hex_swap {a b c : Pair V} (h : Hex G a b c) : Hex G a c b :=
  ⟨h.1,h.2.2.1,h.2.1,link_symm h.2.2.2.2.2,link_symm h.2.2.2.2.1,link_symm h.2.2.2.1⟩

theorem hex_entry {a b c : Pair V} (h : Hex G a b c) : Clean G a.1 a.2 (c.2,b.1) := by
  rcases h with ⟨ha,_,_,ab,bc,ca⟩
  exact ⟨⟨ca.2.2.2,bc.2.2.1.symm,ab.2.2.2,ha,ab.1.1,ca.2.1.1⟩,ab.1,(light_comm ..).mp ca.2.1⟩

def Clear (G : SimpleGraph V) (p z : V) (e f : Pair V) : Prop := Hex G (p,z) (e.2,f.1) (f.2,e.1)

def Compat (G : SimpleGraph V) (p z : V) (e f : Pair V) : Prop :=
  Clear G p z e f ∧ cap G e.2 f.1 ≤ cap G p z ∧ cap G f.2 e.1 ≤ cap G p z

theorem compat_symm {p z : V} {e f : Pair V} (h : Compat G p z e f) : Compat G p z f e :=
  ⟨hex_swap h.1,h.2.2,h.2.1⟩

/-- The paid-for path really belongs to the rotated list. -/
theorem switched {p z : V} {e f : Pair V} (h : Compat G p z e f) : Clean G e.2 f.1 (z,f.2) :=
  hex_entry (hex_rot h.1)

theorem clear_of_entries {p z : V} (e f : Entry G p z) (hr : Light G e.val.1 f.val.1)
    (hm : Light G e.val.2 f.val.2) (hef : e.val.2 ≠ f.val.1) (hfe : f.val.2 ≠ e.val.1) : Clear G p z e.val f.val := by
  obtain ⟨⟨ep,em,ez,epz,_⟩,el,er⟩ := ent e
  obtain ⟨⟨fp,fm,fz,_⟩,fl,fr⟩ := ent f
  exact ⟨epz,hef,hfe,⟨el,fr,fp,ez⟩,⟨hm,(light_comm ..).mp hr,em.symm,fm.symm⟩,
    ⟨(light_comm ..).mp fl,(light_comm ..).mp er,fz,ep⟩⟩

end
end Shadow713.Moment
