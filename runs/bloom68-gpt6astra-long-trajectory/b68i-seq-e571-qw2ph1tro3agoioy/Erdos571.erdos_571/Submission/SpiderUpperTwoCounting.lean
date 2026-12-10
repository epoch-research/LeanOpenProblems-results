import Submission.SpiderUpperTwoGeometry

/-!
# Physical clean-fibre bounds for the P2-only spider

After fixing the centre, every middle is in an actual bounded common-neighbour
set. After fixing a middle, the short root supplies a bounded choice for the
centre. A maximal packing cover is on PHYSICAL nonroot images, across all
roles; rolewise disjointness is not substituted for it.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SpiderUpper
open SimpleGraph Finset StationaryTree
variable {W V : Type*} [Fintype W] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Event counting on assignments agrees with counting the actual labelled
injective graph homomorphisms, retaining the entire event. -/
theorem homEventCount_injective_event (T : SimpleGraph W) [Fintype (Copy T G)] (E : (W → V) → Prop) :
    homEventCount G T (fun φ => Function.Injective φ ∧ E φ) =
      (univ.filter (fun f : Copy T G => E f)).card := by
  unfold homEventCount
  let C := univ.filter (fun φ : W → V => IsHom G T φ ∧ Function.Injective φ ∧ E φ)
  let f (φ : W → V) (hφ : φ ∈ C) : Copy T G := {
    toHom := { toFun := φ, map_rel' := fun {_ _} h => (mem_filter.mp hφ).2.1 h }
    injective' := (mem_filter.mp hφ).2.2.1 }
  have hb : C.card = (univ.filter (fun f : Copy T G => E f)).card := by
    apply Finset.card_bij f
    · intro φ hφ
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hφ).2.2.2⟩
    · intro φ hφ ψ hψ h
      funext w
      exact congrArg (fun e : Copy T G => e w) h
    · intro e he
      refine ⟨e,mem_filter.mpr ⟨mem_univ _,⟨fun {_ _} h => e.toHom.map_rel h,
        e.injective,(mem_filter.mp he).2⟩⟩,?_⟩
      exact Copy.ext (fun _ => rfl)
  convert hb using 1
  congr 1
  ext φ
  simp [C]


namespace UnitTwo
open RootedPacking RootedGraph CommonNeighbor
variable (B L : ℕ)

/-- With centre and original roots fixed, all coordinates are bounded. -/
theorem fixed_center_bound (C : Finset (Copy (graph B) G)) (w : Root B → V) (v : V)
    (hroot : ∀ f ∈ C, HasRoots f w) (hgood : ∀ f ∈ C, Good G B L f)
    (hcenter : ∀ f ∈ C, f (.inr none) = v) : C.card ≤ (L+1)^B := by
  by_cases hn : C.Nonempty
  · obtain ⟨f₀,hf₀⟩ := hn
    let A : Fin B → Finset V := fun i => commonNeighbors G v (w (some i))
    have hA (i : Fin B) : (A i).card ≤ L+1 := by
      have h := (hgood f₀ hf₀ i).1
      rw [hcenter f₀ hf₀,hroot f₀ hf₀ (some i)] at h
      exact (Nat.le_of_lt h).trans (Nat.le_succ L)
    have hfA (f : Copy (graph B) G) (hf : f ∈ C) (i : Fin B) : f (.inr (some i)) ∈ A i := by
      apply (mem_commonNeighbors G _ _ _).mpr
      constructor
      · have h := f.toHom.map_rel (show (graph B).Adj (.inr none) (.inr (some i)) by
          simp [graph,CoronaFrontier.withLeaves])
        change G.Adj (f (.inr none)) (f (.inr (some i))) at h
        rwa [hcenter f hf] at h
      · have h := f.toHom.map_rel (show (graph B).Adj (.inl (some i)) (.inr (some i)) from rfl)
        change G.Adj (f (.inl (some i))) (f (.inr (some i))) at h
        rwa [hroot f hf (some i)] at h
    let F : C → ((i : Fin B) → A i) := fun f i => ⟨f.val (.inr (some i)),hfA f.val f.property i⟩
    have hF : Function.Injective F := by
      intro f g h
      apply Subtype.ext
      apply Copy.ext
      rintro (r | (_ | i))
      · exact (hroot f.val f.property r).trans (hroot g.val g.property r).symm
      · exact (hcenter f.val f.property).trans (hcenter g.val g.property).symm
      · exact congrArg Subtype.val (congrFun h i)
    have hc := Fintype.card_le_of_injective F hF
    simp only [Fintype.card_coe,Fintype.card_pi] at hc
    exact hc.trans (by
      calc
        (∏ i : Fin B, (A i).card) ≤ ∏ _i : Fin B, (L+1) :=
          prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hA i)
        _ = (L+1)^B := by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Fixing any middle bounds the centre using the short-root crossing P2. -/
theorem fixed_middle_bound (C : Finset (Copy (graph B) G)) (w : Root B → V)
    (i : Fin B) (v : V) (hroot : ∀ f ∈ C, HasRoots f w)
    (hgood : ∀ f ∈ C, Good G B L f) (hmiddle : ∀ f ∈ C, f (.inr (some i)) = v) :
    C.card ≤ (L+1)^(B+1) := by
  by_cases hn : C.Nonempty
  · obtain ⟨f₀,hf₀⟩ := hn
    let X : Finset V := CommonNeighbor.commonNeighbors G (w none) v
    have hX : X.card ≤ L+1 := by
      have h := (hgood f₀ hf₀ i).2
      rw [hroot f₀ hf₀ none,hmiddle f₀ hf₀] at h
      exact (Nat.le_of_lt h).trans (Nat.le_succ L)
    have hmem (f : Copy (graph B) G) (hf : f ∈ C) : f (.inr none) ∈ X := by
      apply (mem_commonNeighbors G _ _ _).mpr
      constructor
      · have h := f.toHom.map_rel (show (graph B).Adj (.inl none) (.inr none) from rfl)
        change G.Adj (f (.inl none)) (f (.inr none)) at h
        rwa [hroot f hf none] at h
      · have h := f.toHom.map_rel (show (graph B).Adj (.inr (some i)) (.inr none) by
          simp [graph,CoronaFrontier.withLeaves])
        change G.Adj (f (.inr (some i))) (f (.inr none)) at h
        rwa [hmiddle f hf] at h
    have hc : C.card ≤ (L+1)^B*X.card := by
      apply Finset.card_le_mul_card_image_of_maps_to (f := fun f : Copy (graph B) G => f (.inr none)) hmem
      intro z _
      apply fixed_center_bound G B L _ w z
      · intro f hf; exact hroot f (mem_filter.mp hf).1
      · intro f hf; exact hgood f (mem_filter.mp hf).1
      · intro f hf; exact (mem_filter.mp hf).2
    exact hc.trans (by rw [pow_succ]; exact Nat.mul_le_mul_left _ hX)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- A bound for every possible physical hit role in a maximal packing cover. -/
theorem fixed_role_bound (C : Finset (Copy (graph B) G)) (w : Root B → V)
    (hroot : ∀ f ∈ C, HasRoots f w) (hgood : ∀ f ∈ C, Good G B L f)
    (u : Interior B) (v : V) :
    (C.filter (fun f => f (.inr u) = v)).card ≤ (L+1)^(B+1) := by
  cases u with
  | none =>
    have hc := fixed_center_bound G B L (C.filter (fun f => f (.inr none) = v)) w v
      (fun f hf => hroot f (mem_filter.mp hf).1)
      (fun f hf => hgood f (mem_filter.mp hf).1) (fun f hf => (mem_filter.mp hf).2)
    apply hc.trans
    rw [pow_succ]
    have h : 1 ≤ L+1 := by omega
    simpa using Nat.mul_le_mul_left ((L+1)^B) h
  | some i =>
    exact fixed_middle_bound G B L _ w i v
      (fun f hf => hroot f (mem_filter.mp hf).1)
      (fun f hf => hgood f (mem_filter.mp hf).1) (fun f hf => (mem_filter.mp hf).2)

/-- The selected root-fibre cap follows from actual forbidden-power freeness. -/
theorem clean_fibre_bound (C : Finset (Copy (graph B) G)) (w : Root B → V)
    {t : ℕ} (ht : 0 < t) (hfree : (power (graph B) (Fin t)).Free G)
    (hroot : ∀ f ∈ C, HasRoots f w) (hgood : ∀ f ∈ C, Good G B L f) :
    C.card ≤ (B+1)^2*(t-1)*(L+1)^(B+1) := by
  have h := card_copies_le_of_power_free C (rootsIndependent B) ht hfree hroot
    (fixed_role_bound G B L C w hroot hgood)
  simpa only [Interior,root_count] using h

/-- The number of clean copies has the critical `n^(B+1)` factor, not a
spurious extra free centre coordinate. -/
theorem clean_count_bound {t : ℕ} (ht : 0 < t) (hfree : (power (graph B) (Fin t)).Free G) :
    homEventCount G (graph B) (fun φ => Function.Injective φ ∧ Good G B L φ) ≤
      ((B+1)^2*(t-1)*(L+1)^(B+1)) * (Fintype.card V)^(B+1) := by
  rw [homEventCount_injective_event G (graph B) (Good G B L)]
  let C := univ.filter (fun f : Copy (graph B) G => Good G B L f)
  have hc : C.card ≤ ((B+1)^2*(t-1)*(L+1)^(B+1)) * (univ : Finset (Root B → V)).card := by
    apply Finset.card_le_mul_card_image_of_maps_to
      (s := C) (t := (univ : Finset (Root B → V)))
      (f := fun f : Copy (graph B) G => fun r : Root B => f (.inl r))
      (fun _ _ => mem_univ _) ((B+1)^2*(t-1)*(L+1)^(B+1))
    intro w _
    apply clean_fibre_bound G B L _ w ht hfree
    · intro f hf r
      exact congrFun (mem_filter.mp hf).2 r
    · intro f hf
      exact (mem_filter.mp (mem_filter.mp hf).1).2
  simpa only [C,card_univ,Fintype.card_fun,Root,root_count] using hc

/-- Quantitative stationary clean mass, with no pruning/upper assumption. -/
theorem clean_mass_bound [Nonempty V] {t : ℕ} (ht : 0 < t)
    (hfree : (power (graph B) (Fin t)).Free G) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ v, d ≤ (G.degree v : ℝ)) :
    prob G (graph B) (fun φ => Function.Injective φ ∧ Good G B L φ) ≤
      (((B+1)^2*(t-1)*(L+1)^(B+1) : ℕ) : ℝ) * (Fintype.card V : ℝ)^B / d^(2*B+1) := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have h₀ := prob_le_homEventCount_div G hd hmin (isTree B)
    (by rw [edge_count]; omega : 1 ≤ (graph B).edgeFinset.card)
    (fun φ => Function.Injective φ ∧ Good G B L φ)
  have hc := clean_count_bound G B L ht hfree
  have hc' : (homEventCount G (graph B) (fun φ => Function.Injective φ ∧ Good G B L φ) : ℝ) ≤
      (((B+1)^2*(t-1)*(L+1)^(B+1) : ℕ) : ℝ) * (Fintype.card V : ℝ)^(B+1) := by
    exact_mod_cast hc
  rw [edge_count] at h₀
  apply h₀.trans
  calc
    _ ≤ ((((B+1)^2*(t-1)*(L+1)^(B+1) : ℕ) : ℝ) * (Fintype.card V : ℝ)^(B+1)) /
        ((Fintype.card V : ℝ)*d^(2*B+1)) :=
      div_le_div_of_nonneg_right hc' (by positivity)
    _ = _ := by rw [pow_succ (Fintype.card V : ℝ) B]; field_simp

end UnitTwo
end Erdos571.SpiderUpper
