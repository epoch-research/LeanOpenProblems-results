import Mathlib

/-! Finite angular phase obstruction on the six-site unit hexagon. -/
namespace HN.Phase34

/-- A type-0 site carries the spare fifth shade. Types 1 and 2 carry the opposite pairs. -/
abbrev Word := Fin 6 → Fin 3

def Good (w : Word) : Prop := ∀ i, w i ≠ w (i+1) ∧ ¬ (w i = 1 ∧ w (i+3) = 2)
instance (w : Word) : Decidable (Good w) := by unfold Good; infer_instance

def Compatible (w v : Word) : Prop :=
  (∀ (i : Fin 6) (c : Fin 3), c ≠ 0 → (w i = c ∨ v i = c) →
    w (i+1) ≠ c ∧ v (i+1) ≠ c) ∧
  (∀ (i : Fin 6), (w i = 1 ∨ v i = 1) → w (i+3) ≠ 2 ∧ v (i+3) ≠ 2)
instance (w v : Word) : Decidable (Compatible w v) := by unfold Compatible; infer_instance

def rotate (w : Word) : Word := fun i => w (i+1)

def classCode (w : Word) : ℕ :=
  if w 0 ≠ 0 ∧ w 2 ≠ 0 ∧ w 4 ≠ 0 then 0
  else if w 1 ≠ 0 ∧ w 3 ≠ 0 ∧ w 5 ≠ 0 then 1
  else 2 + (w 0).val + 3 * (w 1).val + 9 * (w 2).val

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem rotate_changes : ∀ w : Word, Good w → classCode (rotate w) ≠ classCode w := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem compatible_agree : ∀ w : Word, Good w → ∀ v : Word, Good v →
    Compatible w v → classCode w = classCode v := by decide

open Set

/-- Finite closed-overlap criterion. Covers need be dense, not exhaustive. The only
    geometric input here is pairwise germ compatibility and an occurrence of the rotated word. -/
theorem closed_piece_obstruction {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (P : Word → Set A) (hd : Dense (⋃ w, P w))
    (hg : ∀ w, (P w).Nonempty → Good w)
    (hc : ∀ w v, (closure (P w) ∩ closure (P v)).Nonempty → Compatible w v)
    (hr : ∀ w, (P w).Nonempty → (P (rotate w)).Nonempty) : False := by
  classical
  obtain ⟨x, hx⟩ := hd.nonempty
  obtain ⟨w₀, h₀⟩ := mem_iUnion.mp hx
  have hne : (P w₀).Nonempty := ⟨x, h₀⟩
  let U := ⋃ w : {w : Word // classCode w = classCode w₀}, closure (P w.val)
  let V := ⋃ w : {w : Word // classCode w ≠ classCode w₀}, closure (P w.val)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hV : IsClosed V := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have cov₀ : (⋃ w, P w) ⊆ U ∪ V := by
    intro y hy
    obtain ⟨w, hw⟩ := mem_iUnion.mp hy
    by_cases h : classCode w = classCode w₀
    · exact Or.inl (mem_iUnion.mpr ⟨⟨w,h⟩,subset_closure hw⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨w,h⟩,subset_closure hw⟩)
  have cov : (univ : Set A) ⊆ U ∪ V := hd.closure_eq ▸ (hU.union hV).closure_subset_iff.mpr cov₀
  have dj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro y hy hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp hy
    obtain ⟨v, hv⟩ := mem_iUnion.mp hz
    have hwg := hg w (closure_nonempty_iff.mp ⟨y,hw⟩)
    have hvg := hg v (closure_nonempty_iff.mp ⟨y,hv⟩)
    exact v.property ((compatible_agree w hwg v hvg (hc w v ⟨y,hw,hv⟩)).symm.trans w.property)
  have hu : (U : Set A).Nonempty := ⟨x,mem_iUnion.mpr ⟨⟨w₀,rfl⟩,subset_closure h₀⟩⟩
  have hv : (V : Set A).Nonempty := by
    obtain ⟨y, hy⟩ := hr w₀ hne
    exact ⟨y,mem_iUnion.mpr ⟨⟨rotate w₀,rotate_changes w₀ (hg w₀ hne)⟩,subset_closure hy⟩⟩
  have hpc := (isPreconnected_iff_subset_of_disjoint_closed.mp
    (isPreconnected_univ : IsPreconnected (Set.univ : Set A))) U V hU hV cov
  have hm : (univ : Set A) ∩ (U ∩ V) = ∅ := by simpa using Set.disjoint_iff_inter_eq_empty.mp dj
  rcases hpc hm with h | h
  · obtain ⟨y,hy⟩ := hv
    exact Set.disjoint_left.mp dj (h (Set.mem_univ y)) hy
  · obtain ⟨y,hy⟩ := hu
    exact Set.disjoint_left.mp dj hy (h (Set.mem_univ y))

/-- Entry point: `Q j c` bounds the parameter sets where angular position `j` carries type `c`.
Strict separation is needed only for identical *nonzero* types at consecutive positions and
opposite types 1,2 at antipodal positions. No separation for the spare type 0 is assumed. -/
theorem strict_gap_obstruction {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (P : Word → Set A) (Q : Fin 6 → Fin 3 → Set A) (hd : Dense (⋃ w, P w))
    (hg : ∀ w, (P w).Nonempty → Good w)
    (hr : ∀ w, (P w).Nonempty → (P (rotate w)).Nonempty)
    (hq : ∀ w j, P w ⊆ Q j (w j))
    (ha : ∀ j c, c ≠ 0 → Disjoint (closure (Q j c)) (closure (Q (j+1) c)))
    (hb : ∀ j, Disjoint (closure (Q j 1)) (closure (Q (j+3) 2))) : False := by
  apply closed_piece_obstruction P hd hg _ hr
  rintro w v ⟨x,hw,hv⟩
  have W (i : Fin 6) : x ∈ closure (Q i (w i)) := closure_mono (hq w i) hw
  have V (i : Fin 6) : x ∈ closure (Q i (v i)) := closure_mono (hq v i) hv
  have mem (i : Fin 6) (c : Fin 3) (h : w i = c ∨ v i = c) : x ∈ closure (Q i c) := by
    rcases h with h|h; exact h ▸ W i; exact h ▸ V i
  constructor
  · intro i c hc h
    have hno := Set.disjoint_left.mp (ha i c hc) (mem i c h)
    exact ⟨fun h' => hno (mem _ _ (Or.inl h')),fun h' => hno (mem _ _ (Or.inr h'))⟩
  · intro i h
    have hno := Set.disjoint_left.mp (hb i) (mem i 1 h)
    exact ⟨fun h' => hno (mem _ _ (Or.inl h')),fun h' => hno (mem _ _ (Or.inr h'))⟩

end HN.Phase34
/-! Angular-phase entry point for the 34-word obstruction. -/
namespace HN.Phase34
open Set

/-- Here `D 0` means 'spare color present' and `D 1`, `D 2` mean 'one of the two
    opposite root color pairs present with no spare'. No disjointness between the three
    sets is necessary for this lemma. The open sets need cover only a dense subset.
    The adjacent gap between *closures* is needed for types 1 and 2 but not type 0. -/
theorem phase_impossible (r : Circle) (hr : r ^ 6 = 1) (D : Fin 3 → Set Circle)
    (hopen : ∀ c, IsOpen (D c)) (hdense : Dense (⋃ c, D c))
    (hstep : ∀ c u, u ∈ D c → r*u ∉ D c)
    (hstrict : ∀ c : Fin 3, c ≠ 0 → ∀ u ∈ closure (D c), r*u ∉ closure (D c))
    (hopp : ∀ u ∈ closure (D 1), r^3*u ∉ closure (D 2)) : False := by
  classical
  let T : Fin 6 → Circle ≃ₜ Circle := fun j => Homeomorph.mulLeft (r ^ j.val)
  have hadd (i j : Fin 6) (u : Circle) : T i (T j u) = T (i+j) u := by
    change r ^ i.val * (r ^ j.val * u) = r ^ (i+j).val * u
    rw [← mul_assoc, ← pow_add, Fin.val_add]
    have hdiv := orderOf_dvd_of_pow_eq_one hr
    have hmod (n : ℕ) : r ^ (n % 6) = r ^ n := by
      calc r ^ (n % 6) = r ^ ((n % 6) % orderOf r) := (pow_mod_orderOf _ _).symm
           _ = r ^ (n % orderOf r) := by rw [Nat.mod_mod_of_dvd _ hdiv]
           _ = r ^ n := pow_mod_orderOf _ _
    rw [hmod]
  have hplus1 (j : Fin 6) (u : Circle) : T (j+1) u = r*(T j u) := by
    rw [add_comm, ← hadd]; change r ^ 1 * T j u = _; rw [pow_one]
  have hplus3 (j : Fin 6) (u : Circle) : T (j+3) u = r^3*(T j u) := by
    rw [add_comm, ← hadd]; rfl
  let Q : Fin 6 → Fin 3 → Set Circle := fun j c => (T j) ⁻¹' D c
  let P : Word → Set Circle := fun w => ⋂ i, Q i (w i)
  have hQ (w : Word) (j : Fin 6) : P w ⊆ Q j (w j) := iInter_subset _ j
  refine strict_gap_obstruction P Q ?_ ?_ ?_ hQ ?_ ?_
  · have h₁ : Dense (⋂ j, T j ⁻¹' ⋃ c, D c) := dense_iInter_of_isOpen
         (fun j => (isOpen_iUnion hopen).preimage (T j).continuous)
         (fun j => hdense.preimage (T j).isOpenMap)
    apply h₁.mono
    intro u hu
    have H : ∀ j, ∃ c, T j u ∈ D c := by
      intro j; exact mem_iUnion.mp (Set.mem_iInter.mp hu j)
    choose w hw using H
    exact mem_iUnion.mpr ⟨w, mem_iInter.mpr hw⟩
  · rintro w ⟨u,hu⟩ j
    have hw (i : Fin 6) : T i u ∈ D (w i) := hQ w i hu
    constructor
    · intro he
      apply hstep (w j) (T j u) (hw j)
      rw [← hplus1, he]
      exact hw _
    · rintro ⟨h1,h2⟩
      have ha := hw j; have hb := hw (j+3)
      rw [h1] at ha; rw [h2, hplus3] at hb
      exact hopp _ (subset_closure ha) (subset_closure hb)
  · rintro w ⟨u,hu⟩
    refine ⟨T 1 u, mem_iInter.mpr ?_⟩
    intro i; change T i (T 1 u) ∈ D (w (i+1))
    rw [hadd]; exact hQ w _ hu
  · intro i c hc; rw [Set.disjoint_left]; intro u hu hv
    rw [show closure (Q i c) = (T i) ⁻¹' closure (D c) from ((T i).preimage_closure _).symm] at hu
    rw [show closure (Q (i+1) c) = (T (i+1)) ⁻¹' closure (D c) from ((T (i+1)).preimage_closure _).symm] at hv
    exact hstrict c hc _ hu (hplus1 i u ▸ hv : r * T i u ∈ closure (D c))
  · intro i; rw [Set.disjoint_left]; intro u hu hv
    rw [show closure (Q i 1) = (T i) ⁻¹' closure (D 1) from ((T i).preimage_closure _).symm] at hu
    rw [show closure (Q (i+3) 2) = (T (i+3)) ⁻¹' closure (D 2) from ((T (i+3)).preimage_closure _).symm] at hv
    exact hopp _ hu (hplus3 i u ▸ hv : r ^ 3 * T i u ∈ closure (D 2))

end HN.Phase34
