import Submission.EGBase

/-! # Support, degree, cut and partial-packing arithmetic for thinning -/
namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]
abbrev Edges (V : Type*) := Finset (Sym2 V)

def nbr (E : Edges V) (S : Finset V) (v : V) : Finset V := S.filter fun w ↦ s(v,w) ∈ E
@[simp] theorem mem_nbr {E : Edges V} {S : Finset V} {v w : V} : w ∈ nbr E S v ↔ w ∈ S ∧ s(v,w) ∈ E := mem_filter

theorem nbr_mono {E F : Edges V} {S T : Finset V} (h : E ⊆ F) (g : S ⊆ T) (v : V) : nbr E S v ⊆ nbr F T v :=
  fun _ hm ↦ mem_nbr.mpr ⟨g (mem_nbr.mp hm).1,h (mem_nbr.mp hm).2⟩

theorem nbr_sub (E F : Edges V) (S : Finset V) (v : V) : nbr (E\F) S v = nbr E S v \ nbr F S v := by ext; simp; tauto

def cross (E : Edges V) (A B : Finset V) : Edges V := E ∩ ((A ×ˢ B).image fun q ↦ s(q.1,q.2))
abbrev inside (E : Edges V) (A : Finset V) := cross E A A
@[simp] theorem mem_cross {E : Edges V} {A B : Finset V} {x y : V} : s(x,y) ∈ cross E A B ↔
    s(x,y) ∈ E ∧ ((x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)) := by
  simp only [cross, mem_inter, mem_image, Prod.exists, mem_product, Sym2.eq_iff]; aesop
@[simp] theorem mem_inside {E : Edges V} {S : Finset V} {x y : V} : s(x,y) ∈ inside E S ↔ s(x,y) ∈ E ∧ x ∈ S ∧ y ∈ S := by rw [mem_cross]; tauto

theorem cross_sub (E : Edges V) (A B : Finset V) : cross E A B ⊆ E := inter_subset_left

omit [DecidableEq V] in
theorem edge_ext {E F : Edges V} (h : ∀ x y, s(x,y) ∈ E ↔ s(x,y) ∈ F) : E = F := Finset.ext (fun e ↦ Sym2.inductionOn e h)
omit [DecidableEq V] in
theorem edge_sub {E F : Edges V} (h : ∀ x y, s(x,y) ∈ E → s(x,y) ∈ F) : E ⊆ F := fun e ↦ Sym2.inductionOn e h

theorem cross_comm (E : Edges V) (A B : Finset V) : cross E A B = cross E B A := edge_ext (by intro x y; simp only [mem_cross]; tauto)
theorem cross_union (E : Edges V) (A B C : Finset V) : cross E (A∪B) C = cross E A C ∪ cross E B C := edge_ext (by intro x y; simp; tauto)
theorem cross_right_union (E : Edges V) (A B C : Finset V) : cross E A (B∪C) = cross E A B ∪ cross E A C := by
  rw [cross_comm, cross_union, cross_comm E B A, cross_comm E C A]

theorem across_cross (E : Edges V) (A B : Finset V) : Across (cross E A B) A B := by
  intro x y he; rcases (mem_cross.mp he).2 with h|h <;> tauto

omit [DecidableEq V] in
theorem on_sub {E F : Edges V} {S : Finset V} (hE : On E S) (hF : F ⊆ E) : On F S := fun x y h ↦ hE x y (hF h)
theorem on_inside {E : Edges V} {S : Finset V} (hE : On E S) (A : Finset V) : On (inside E A) A := by
  intro x y h; obtain ⟨he,hx,hy⟩ := mem_inside.mp h; exact ⟨hx,hy,(hE x y he).2.2⟩

theorem inner_cut_disj (E : Edges V) {A B : Finset V} (hd : Disjoint A B) : Disjoint (inside E A) (cross E A B) := by
  rw [disjoint_left]; intro e; induction e using Sym2.inductionOn with | _ x y =>
    have hxx : x ∈ A → x ∉ B := fun h ↦ disjoint_left.mp hd h; have hxy : y ∈ A → y ∉ B := fun h ↦ disjoint_left.mp hd h; simp; tauto

theorem inner_disj (E : Edges V) {A B : Finset V} (hd : Disjoint A B) : Disjoint (inside E A) (inside E B) := by
  rw [disjoint_left]; intro e; induction e using Sym2.inductionOn with | _ x y =>
    have hxx : x ∈ A → x ∉ B := fun h ↦ disjoint_left.mp hd h; simp; tauto

theorem split_edges {E : Edges V} {S A B : Finset V} (hE : On E S) (hs : A∪B = S) :
    (inside E A ∪ cross E A B) ∪ inside E B = E := by
  apply edge_ext; intro x y; simp only [mem_union, mem_inside, mem_cross]; constructor
  · tauto
  · intro he; obtain ⟨hx,hy,_⟩ := hE x y he; rw [← hs,mem_union] at hx hy; tauto

theorem nbr_inside (E : Edges V) {A : Finset V} {v : V} (hv : v ∈ A) : nbr (inside E A) A v = nbr E A v := by ext; simp [hv]; tauto

theorem nbr_cross (E : Edges V) {A B : Finset V} {v : V} (hv : v ∈ A) : nbr (cross E A B) B v = nbr E B v := by ext; simp [hv]; tauto

theorem star_card (E : Edges V) (B : Finset V) (v : V) : (cross E {v} B).card = (nbr E B v).card := by
  have h : cross E {v} B = (nbr E B v).image (fun w ↦ s(v,w)) := by
    apply edge_ext; intro x y
    simp only [mem_cross, mem_singleton, mem_image, mem_nbr, Sym2.eq_iff]
    grind [Sym2.eq_swap]
  rw [h, card_image_of_injective]; intro a b he; rcases Sym2.eq_iff.mp he with h|h <;> grind

/-- A maximum cut, choosing its smaller shore second. This supplies the local inequalities
on *every* vertex, not just an average inequality. -/
theorem max_cut (E : Edges V) (S : Finset V) (hE : On E S) : ∃ A B : Finset V, A∪B=S ∧
    Disjoint A B ∧ B.card ≤ A.card ∧ (∀ v ∈ A, (nbr E A v).card ≤ (nbr E B v).card) ∧
    (∀ v ∈ B, (nbr E B v).card ≤ (nbr E A v).card) := by
  classical
  let f := fun A ↦ (cross E A (S\A)).card
  obtain ⟨A,ha,hbest⟩ := S.powerset.exists_max_image f (powerset_nonempty S)
  let B := S\A
  have hAS : A ⊆ S := mem_powerset.mp ha
  have hs : A ∪ B = S := union_sdiff_of_subset hAS
  have hd : Disjoint A B := disjoint_sdiff
  have best {C D : Finset V} (hC : C∪D=S) (hD : Disjoint C D) : (cross E C D).card ≤ (cross E A B).card := by
    have h := hbest C (mem_powerset.mpr (hC ▸ subset_union_left : C ⊆ S))
    have he : S\C = D := by rw [←hC]; ext v; have hDC : v ∈ C → v ∉ D := fun h ↦ disjoint_left.mp hD h; simp; tauto
    simpa only [f, B, he] using h
  have single {C D : Finset V} (hC : C∪D=S) (hD : Disjoint C D) (be : ∀ C' D' : Finset V, C'∪D'=S → Disjoint C' D' → (cross E C' D').card ≤ (cross E C D).card)
      (v : V) (hv : v ∈ C) : (nbr E C v).card ≤ (nbr E D v).card := by
    let C' := C.erase v
    have he : C' ∪ {v} = C := by ext; dsimp [C']; simp; grind
    have hvn := disjoint_left.mp hD hv
    have hvn' : v ∉ C' := by simp [C']
    have hs' : C' ∪ (D∪{v}) = S := by rw [←hC,←he]; ac_rfl
    have hd' : Disjoint C' (D∪{v}) := by
      rw [Finset.disjoint_union_right]; exact ⟨hD.mono_left (erase_subset ..), by simpa using hvn'⟩
    have b := be _ _ hs' hd'
    rw [cross_right_union, ←he, cross_union] at b
    have dis₁ : Disjoint (cross E C' D) (cross E C' {v}) := disjoint_left.mpr (by
      intro e; induction e using Sym2.inductionOn with | _ x y =>
        have hc' : ∀ w ∈ C', w ≠ v := fun w hw ↦ (mem_erase.mp hw).1
        simp only [mem_cross, mem_singleton]; grind)
    have dis₂ : Disjoint (cross E C' D) (cross E {v} D) := disjoint_left.mpr (by
      intro e; induction e using Sym2.inductionOn with | _ x y =>
        have hc' : ∀ w ∈ C', w ≠ v := fun w hw ↦ (mem_erase.mp hw).1
        simp only [mem_cross, mem_singleton]; grind)
    rw [card_union_of_disjoint dis₁,card_union_of_disjoint dis₂, cross_comm E C' {v}, star_card, star_card] at b
    have eqn : nbr E C' v = nbr E C v := by
      ext w; simp only [mem_nbr, C', mem_erase]; have := fun h ↦ (hE v w h).2.2; tauto
    rw [eqn] at b; omega
  have sa := single hs hd (fun _ _ h d ↦ best h d)
  have sb := single (union_comm A B ▸ hs) hd.symm (fun _ _ h d ↦ by rw [cross_comm E B A]; exact best h d)
  by_cases h : B.card ≤ A.card
  · exact ⟨A,B,hs,hd,h,sa,sb⟩
  · exact ⟨B,A,union_comm A B ▸ hs,hd.symm,by omega,sb,sa⟩

/-- Pack all but `m` edges in at most `a` pieces. -/
def Partial (E : Edges V) (a m : ℕ) : Prop := ∃ R ⊆ E, R.card ≤ m ∧ Pack (E\R) a

theorem Partial.ofPack {E : Edges V} {a : ℕ} (p : Pack E a) : Partial E a 0 := ⟨∅, empty_subset _, by simp, by simpa using p⟩
theorem Partial.drop (E : Edges V) : Partial E 0 E.card := ⟨E, Subset.rfl, le_rfl, by simpa using (Pack.empty (V:=V))⟩
theorem Partial.mono {E : Edges V} {a b m n : ℕ} (p : Partial E a m) (ha : a ≤ b) (hm : m ≤ n) : Partial E b n := by
  obtain ⟨R,hs,hc,hp⟩ := p; exact ⟨R,hs,hc.trans hm,hp.mono ha⟩
theorem Partial.join {E F : Edges V} {a b m n : ℕ} (p : Partial E a m) (q : Partial F b n) (hd : Disjoint E F) : Partial (E∪F) (a+b) (m+n) := by
  obtain ⟨R,hr,hc,hp⟩ := p; obtain ⟨T,ht,htc,hq⟩ := q
  refine ⟨R∪T, union_subset_union hr ht,(card_union_le ..).trans (Nat.add_le_add hc htc),?_⟩
  have he : (E∪F)\(R∪T) = (E\R)∪(F\T) := by
    ext e; have hd' : e ∈ E → e ∉ F := fun h ↦ disjoint_left.mp hd h; have := @hr e; have := @ht e; simp; tauto
  exact he ▸ hp.join hq (hd.mono sdiff_subset sdiff_subset)

end EG.Thin
