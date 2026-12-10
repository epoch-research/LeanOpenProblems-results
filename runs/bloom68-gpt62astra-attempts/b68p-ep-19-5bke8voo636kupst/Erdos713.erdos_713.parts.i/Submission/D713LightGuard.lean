import Submission.D713LightDense
import Submission.D713LightPaths

/-! Guard all seven points, the selected line tokens, and the pending private
intermediates. The latter are distinct A-names, never point names. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Pack.Light
open SimpleGraph Function Finset Heavy Route
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Deck G} {θ : ℝ} {q t K : ℕ}

abbrev slots (f : Gadget.Flag) : Fin 7 × Fin 8 := (f.1,f.2.val)
theorem slots_inj : Injective slots := by
  rintro ⟨i,y⟩ ⟨j,z⟩ e; obtain ⟨rfl,e'⟩ := Prod.mk.inj e; obtain rfl := Subtype.ext e'; rfl

abbrev limit (q : ℕ) := guardBudget Gadget.Flag (7+8*q) len q

def fixed (x : Fin 7 ↪ V) (lines : Fin 8 → Finset V) := (univ.map x).disjSum (univ.biUnion lines)

omit [Fintype V] in
theorem fixed_point (x : Fin 7 ↪ V) (lines : Fin 8 → Finset V) (i : Fin 7) : Sum.inl (x i) ∈ fixed x lines :=
  inl_mem_disjSum.mpr (mem_map_of_mem _ (mem_univ _))

omit [Fintype V] in
theorem fixed_line (x : Fin 7 ↪ V) (lines : Fin 8 → Finset V) (j : Fin 8) {z} (h : z ∈ lines j) : Sum.inr z ∈ fixed x lines :=
  inr_mem_disjSum.mpr (mem_biUnion.mpr ⟨j,mem_univ _,h⟩)

variable (R : RealBeds D θ K t) (Q : Template R.toBeds (token D θ))

theorem xRole (i : Fin 7) : HasRole D V₁ (Q.x i) := (R.xr _ _ (mem_filter.mp (Q.hit i 0)).2.1).1

theorem midRole (i : Fin 7) (j : Fin 8) : HasRole D A (Q.a (i,j)) := (R.xr _ _ (mem_filter.mp (Q.hit i j)).2.1).2

theorem yRole (j : Fin 8) : HasRole D B (Q.y j) := (R.thin _ _ (mem_filter.mp (Q.hit 0 j)).2.2).2

abbrev wireType := Tracks (graph D) (label D θ) len (fun f : Gadget.Flag ↦ Q.x f.1) (fun f ↦ Q.a (slots f)) (fixed Q.x (fun j ↦ token D θ (Q.y j)))

variable (S : RealBeds D θ (limit q) t) (Q' : Template S.toBeds (token D θ))

theorem obtain_paths (H : Local (G := graph D) (label D θ) univ q) (ts : ∀ y, (token D θ y).card ≤ q) : Nonempty (wireType S Q') := by
  let lines (j : Fin 8) := token D θ (Q'.y j)
  apply replace_strong H _ _ (fixed Q'.x lines) (fun f ↦ fixed_point _ _ f.1) _ (Q'.a.injective.comp slots_inj) (b := 7+8*q)
  · rw [fixed,card_disjSum,card_map,card_univ,Fintype.card_fin]; apply Nat.add_le_add_left
    exact (card_biUnion_le_card_mul univ lines q (fun j _ ↦ ts _)).trans_eq (by simp)
  · intro f; exact S.strong _ _ (mem_filter.mp (Q'.hit f.1 f.2.val)).2.1
  · intro f h; obtain ⟨i,_,e⟩ := mem_map.mp (inl_mem_disjSum.mp h)
    change Q'.x i = Q'.a (f.1,f.2.val) at e
    exact (by decide : V₁ ≠ A) (role_unique D (e ▸ xRole S Q' i) (midRole S Q' f.1 f.2.val))
end
end D713.Pack.Light
