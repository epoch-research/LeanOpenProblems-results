import Submission.SplitApexRichPruning
import Submission.OrientedThetaGeometry

/-! # Physical path tails, fixed-start hit counts, and literal concatenation -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta RootedPacking Rich
variable {V : Type*} {G : SimpleGraph V}

/-- All physical vertices after the starting vertex, including the tip. -/
def tailSet {n : ℕ} (p : Path G n) : Finset V := p.support.erase p.first

@[simp] theorem mem_tailSet {n : ℕ} (p : Path G n) (v : V) :
    v ∈ tailSet p ↔ v ∈ p.support ∧ v ≠ p.first := by simp [tailSet,and_comm]

theorem tailSet_subset {n : ℕ} (p : Path G n) : tailSet p ⊆ p.support := erase_subset _ _

theorem card_tailSet {n : ℕ} (p : Path G n) : (tailSet p).card = n := by
  rw [tailSet,card_erase_of_mem (p.apply_mem_support 0),Path.card_support]
  omega

theorem tailSet_eq_image {n : ℕ} (p : Path G n) :
    tailSet p = univ.image (fun i : Fin n => p i.succ) := by
  ext v
  simp only [mem_tailSet,Path.mem_support,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨⟨i,rfl⟩,hi⟩
    have h0 : i ≠ 0 := fun h => hi (h ▸ rfl)
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq.mpr h0
    exact ⟨k,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.succ,rfl⟩,fun h => Fin.succ_ne_zero i (p.injective h)⟩

theorem support_eq_insert_tailSet {n : ℕ} (p : Path G n) :
    p.support = insert p.first (tailSet p) := (insert_erase (p.apply_mem_support 0)).symm

theorem last_mem_tailSet {n : ℕ} (p : Path G n) (hn : 0 < n) : p.last ∈ tailSet p :=
  (mem_tailSet p _).mpr ⟨p.apply_mem_support _,(p.first_ne_last hn).symm⟩

/-- The one-vertex path, used for zero suffix followed by positive even padding. -/
def singletonPath (v : V) : Path G 0 where
  toHom := { toFun := fun _ => v, map_rel' := by intro i k h; fin_cases i; fin_cases k; exact (h.ne rfl).elim }
  injective' := by intro i k _; apply Fin.ext; have := i.isLt; have := k.isLt; omega

@[simp] theorem singletonPath_first (v : V) : (singletonPath (G := G) v).first = v := rfl
@[simp] theorem singletonPath_last (v : V) : (singletonPath (G := G) v).last = v := rfl
@[simp] theorem singletonPath_tailSet (v : V) : tailSet (singletonPath (G := G) v) = ∅ := by
  apply card_eq_zero.mp
  rw [card_tailSet]

theorem subpath_support_subset {n : ℕ} (p : Path G n) (k r : ℕ) (h : r+k ≤ n) :
    (p.subpath k r h).support ⊆ p.support := by
  intro v hv
  obtain ⟨i,rfl⟩ := (Path.mem_support _ _).mp hv
  exact p.apply_mem_support _

/-- Concatenation with a single physical intersection. No induced-copy
condition is imposed, and the entire physical support is retained. -/
theorem concat_paths {n m : ℕ} (p : Path G n) (q : Path G m)
    (he : p.last = q.first)
    (hd : ∀ v ∈ p.support, v ∈ q.support → v = p.last) :
    ∃ r : Path G (n+m), r.first = p.first ∧ r.last = q.last ∧
      r.support = p.support ∪ q.support := by
  induction n generalizing m with
  | zero =>
    rw [Nat.zero_add]
    have hp : p.first = p.last := congrArg p (Fin.ext (by rfl))
    refine ⟨q,(hp.trans he).symm,rfl,?_⟩
    apply (union_eq_right.mpr ?_).symm
    intro v hv
    obtain ⟨i,rfl⟩ := (Path.mem_support _ _).mp hv
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [hi,←Path.first,hp,he]
    exact q.apply_mem_support _
  | succ n ih =>
    let p0 := p.subpath n 0 (by omega)
    have hp0 : p0.first = p.first := by simp [p0,Path.subpath_first]
    have hp1 : p0.last = p ⟨n,by omega⟩ := by simp [p0,Path.subpath_last]
    have hv : p0.last ≠ p.last := by
      intro hh
      have hn := congrArg Fin.val (p.injective (hp1.symm.trans hh))
      change n = n+1 at hn
      omega
    have hvq : p0.last ∉ q.support := by
      intro hh
      exact hv (hd _ (hp1 ▸ p.apply_mem_support ⟨n,by omega⟩) hh)
    have ha : G.Adj p0.last q.first := by
      rw [←he,hp1]
      exact p.toHom.map_rel (show (pathGraph (n+2)).Adj ⟨n,by omega⟩ (Fin.last (n+1)) by
        rw [pathGraph_adj]; exact Or.inl rfl)
    let q0 := q.cons p0.last ha hvq
    have hd0 : ∀ v ∈ p0.support, v ∈ q0.support → v = p0.last := by
      intro v hvp hvq0
      rw [Path.support_cons] at hvq0
      rcases mem_insert.mp hvq0 with heq | hvq0
      · exact heq
      · have hvl := hd v (subpath_support_subset p n 0 (by omega) hvp) hvq0
        obtain ⟨i,hi⟩ := (Path.mem_support p0 v).mp hvp
        have hh := congrArg Fin.val (p.injective (hi.trans hvl))
        change 0+i.val = n+1 at hh
        have := i.isLt
        omega
    obtain ⟨r,hr0,hr1,hrS⟩ := ih p0 q0 rfl hd0
    have hsup : p.support = insert p.last p0.support := by
      ext v
      simp only [Path.mem_support,mem_insert]
      constructor
      · rintro ⟨i,rfl⟩
        by_cases hi : i.val = n+1
        · exact Or.inl (congrArg p (Fin.ext hi))
        · exact Or.inr ⟨⟨i.val,by have := i.isLt; omega⟩,by
            apply congrArg p; apply Fin.ext; simp [p0,Path.subpath_apply]⟩
      · rintro (rfl | ⟨i,rfl⟩)
        · exact ⟨Fin.last (n+1),rfl⟩
        · exact ⟨⟨i.val,by have := i.isLt; omega⟩,by simp [p0,Path.subpath_apply]⟩
    have hs : r.support = p.support ∪ q.support := by
      rw [hrS,show q0.support = insert p0.last q.support from Path.support_cons _ _ _ _,hsup]
      ext v
      simp only [mem_union,mem_insert]
      have hmem0 : p0.last ∈ p0.support := p0.apply_mem_support _
      have hmem1 : p.last ∈ q.support := he.symm ▸ q.apply_mem_support 0
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inr hmem0)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inr hmem1)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    have hlen : n+1+m = n+(m+1) := by omega
    rw [hlen]
    exact ⟨r,hr0.trans hp0,by simpa [q0] using hr1,hs⟩

variable [Fintype V] (G) [DecidableRel G.Adj]

/-- Fixing both ends of a positive path saves one maximum-degree factor. -/
theorem endpoint_count_le (Δ : ℕ) (hmax : ∀ v, G.degree v ≤ Δ)
    (n : ℕ) (hn : 0 < n) (x y : V) :
    (univ.filter (fun p : Path G n => p.first = x ∧ p.last = y)).card ≤ Δ^(n-1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let C := univ.filter (fun p : Path G (m+1) => p.first = x ∧ p.last = y)
  have hm : Set.MapsTo (fun p : Path G (m+1) => p.subpath m 0 (by omega))
      (C : Set _) (starting G m x : Set _) := by
    intro p hp
    apply (mem_starting G m x _).mpr
    simpa only [Path.subpath_first,Nat.zero_add,Fin.mk_zero] using (mem_filter.mp hp).2.1
  have hi : Set.InjOn (fun p : Path G (m+1) => p.subpath m 0 (by omega)) (C : Set _) := by
    intro p hp q hq he
    apply Path.prefix_last_injective m
    exact Prod.ext he ((mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm)
  exact (card_le_card_of_injOn _ hm hi).trans (starting_card_le G Δ hmax m x)

/-- A specified later physical vertex in a fixed-start suffix costs precisely
one degree factor. The endpoint of the suffix is allowed to vary. -/
theorem fixed_start_position_bound (Δ : ℕ) (hmax : ∀ v, G.degree v ≤ Δ)
    (q i : ℕ) (hi : 0 < i) (hiq : i ≤ q) (x v : V)
    (C : Finset (Path G q)) (hC : ∀ p ∈ C, p.first = x) :
    (C.filter (fun p => p ⟨i,by omega⟩ = v)).card ≤ Δ^(q-1) := by
  let A := univ.filter (fun p : Path G i => p.first = x ∧ p.last = v)
  let B := starting G (q-i) v
  let D := C.filter (fun p => p ⟨i,by omega⟩ = v)
  let f (p : Path G q) := (p.subpath i 0 (by omega),p.subpath (q-i) i (by omega))
  have hm : Set.MapsTo f (D : Set _) ((A.product B) : Set _) := by
    intro p hp
    obtain ⟨hpC,hpv⟩ := mem_filter.mp hp
    apply mem_product.mpr
    dsimp only [f]
    constructor
    · simp only [A,mem_filter,mem_univ,true_and,Path.subpath_first,Path.subpath_last,Nat.zero_add,Fin.mk_zero]
      exact ⟨hC p hpC,hpv⟩
    · simpa only [B,mem_starting,Path.subpath_first] using hpv
  calc
    D.card ≤ (A.product B).card := card_le_card_of_injOn f hm (Path.split_injective i hiq).injOn
    _ = A.card*B.card := card_product _ _
    _ ≤ Δ^(i-1)*Δ^(q-i) := Nat.mul_le_mul (endpoint_count_le G Δ hmax i hi x v)
      (starting_card_le G Δ hmax (q-i) v)
    _ = Δ^(q-1) := by rw [←pow_add]; congr 1; omega

/-- Physical union bound over all later suffix positions. -/
theorem suffix_spoiled_count (Δ : ℕ) (hmax : ∀ v, G.degree v ≤ Δ)
    (q : ℕ) (x : V) (C : Finset (Path G q)) (hC : ∀ p ∈ C, p.first = x)
    (Z : Finset V) :
    (C.filter (fun p => ¬Disjoint (tailSet p) Z)).card ≤ Z.card*q*Δ^(q-1) := by
  let D := C.filter (fun p => ¬Disjoint (tailSet p) Z)
  apply (card_le_cover_mul D (fun p (i : Fin q) => p i.succ) Z (B := Δ^(q-1)) ?_ ?_).trans_eq (by simp)
  · intro p hp
    have hn := (mem_filter.mp hp).2
    rw [Finset.disjoint_left] at hn
    push Not at hn
    obtain ⟨v,hvp,hvZ⟩ := hn
    rw [tailSet_eq_image] at hvp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hvp
    exact ⟨i,hvZ⟩
  · intro i v
    exact fixed_start_position_bound G Δ hmax q (i.val+1) (by omega)
      (by have := i.isLt; omega) x v D (fun p hp => hC p (mem_filter.mp hp).1)

/-- The useful strict version of the suffix bound. -/
theorem suffix_avoiding (Δ : ℕ) (hΔ : 0 < Δ) (hmax : ∀ v, G.degree v ≤ Δ)
    (q R : ℕ) (hq : 0 < q) (x : V) (C : Finset (Path G q))
    (hC : ∀ p ∈ C, p.first = x) (hlarge : R*Δ^(q-1) ≤ C.card)
    (Z : Finset V) (hZ : Z.card*q < R) :
    ∃ p ∈ C, Disjoint (tailSet p) Z := by
  by_contra hn
  have hf : C.filter (fun p => ¬Disjoint (tailSet p) Z) = C := by
    ext p
    simp only [mem_filter]
    exact and_iff_left_of_imp (fun hp hdis => hn ⟨p,hp,hdis⟩)
  have hh := suffix_spoiled_count G Δ hmax q x C hC Z
  rw [hf] at hh
  have hlt := Nat.mul_lt_mul_of_pos_right hZ (pow_pos hΔ (q-1))
  omega

end Erdos571.SplitApex.Forcing
