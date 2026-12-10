import Mathlib

/-!
.                                                                                

                                                                                            
                                                                                              
                                                                                          
                                                                                             
-/

namespace Erdos1083.MarkerCut10

universe u

open MvPolynomial Finset Set
open scoped Classical
noncomputable section

abbrev Point (H : ℕ) := Fin H → ℝ
abbrev Poly (H : ℕ) := MvPolynomial (Fin H) ℝ
abbrev nz {H : ℕ} (P : Poly H) : Set (Point H) := {x | eval x P ≠ 0}
abbrev cell {H : ℕ} (P : Poly H) := connectedComponentIn (nz P)

/-- .                                                                          -/
def used {H : ℕ} {α : Type*} (E : Finset α) (y : α → Point H) (P : Poly H) :
    Finset (Set (Point H)) :=
  (E.filter fun e => eval (y e) P ≠ 0).image (fun e => cell P (y e))

theorem mem_used {H : ℕ} {α : Type*} {E : Finset α} {y : α → Point H} {P : Poly H}
    {c : Set (Point H)} : c ∈ used E y P ↔ ∃ e ∈ E, eval (y e) P ≠ 0 ∧ cell P (y e) = c := by
  simp [used, and_assoc]

/-- .                                                                                   -/
def Hits {H : ℕ} (p : Poly H) (c : Set (Point H)) : Prop := ∃ x ∈ c, eval x p = 0

/-- .                                                                                       
                                                                                            -/
structure MCut {H : ℕ} (C d b : ℕ) {α : Type*} (E : Finset α) (y : α → Point H) where
  F : Fin (H*b) → Poly H
  nonzero : (∏ i, F i) ≠ 0
  degree_le : (∏ i, F i).totalDegree ≤ d * 2^b
  card_le : (used E y (∏ i, F i)).card ≤ C * (2^b)^H
  load_le : ∀ c ∈ used E y (∏ i, F i), (2^b)^H * (E.filter (fun e => y e ∈ c)).card ≤ E.card
  hits_le : ∀ p : Poly H, p ≠ 0 → p.totalDegree ≤ 2 →
    ((used E y (∏ i, F i)).filter (Hits p)).card ≤ C * (2^b)^(H-1)

namespace MCut
variable {H C d b : ℕ} {α : Type*} {E : Finset α} {y : α → Point H} (m : MCut C d b E y)

abbrev P : Poly H := ∏ i, m.F i
abbrev I : Finset (Set (Point H)) := used E y m.P

theorem mem_I {c : Set (Point H)} : c ∈ m.I ↔ ∃ e ∈ E, eval (y e) m.P ≠ 0 ∧ cell m.P (y e) = c :=
  mem_used

theorem strict_cell {e : α} (he : e ∈ E) (hne : eval (y e) m.P ≠ 0) :
    cell m.P (y e) ∈ m.I ∧ y e ∈ cell m.P (y e) :=
  ⟨m.mem_I.mpr ⟨e,he,hne,rfl⟩, mem_connectedComponentIn hne⟩

theorem cell_spec {c : Set (Point H)} (hc : c ∈ m.I) :
    IsOpen c ∧ IsConnected c ∧ c ⊆ nz m.P ∧ ∀ x ∈ c, cell m.P x = c := by
  obtain ⟨e,_,hne,rfl⟩ := m.mem_I.mp hc
  exact ⟨(isOpen_ne_fun m.P.continuous_eval continuous_const).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hne, connectedComponentIn_subset _ _,
    fun _ hx => (connectedComponentIn_eq hx).symm⟩

end MCut

/-- .                                                                                       -/
abbrev CutFamily (H C d : ℕ) : Prop := ∀ (b : ℕ) {α : Type u} (E : Finset α) (y : α → Point H),
  Nonempty (MCut C d b E y)

/-- .                                                                                   -/
def side : Bool → ℝ → Prop
  | false, r => r < 0
  | true, r => 0 < r

abbrev signCell {H t : ℕ} (F : Fin t → Poly H) (s : Fin t → Bool) (x : Point H) :=
  ∀ i, side (s i) (eval x (F i))

abbrev HamBlocks (H d : ℕ) : Prop := ∀ (b : ℕ) {α : Type u} (E : Finset α) (y : α → Point H),
  ∃ F : Fin (H*b) → Poly H, (∏ i, F i) ≠ 0 ∧ (∏ i, F i).totalDegree ≤ d * 2^b ∧
    ∀ s, (E.filter fun e => signCell F s (y e)).card ≤ E.card / 2^(H*b)

/-- .                                                                       -/
abbrev AmbientAt (H : ℕ) : Prop := ∀ (P : Poly H) (S : Finset (Point H)),
  (∀ x ∈ S, eval x P ≠ 0) → InjOn (cell P) (S : Set (Point H)) →
    S.card ≤ (4*P.totalDegree+4*H+1)^H

/-- .                                                                -/
abbrev Dep {H : ℕ} (S : Finset (Point H)) (r D : ℕ) : Prop := ∀ j : Fin (r+1) ↪ Fin H,
  ∃ p : Poly (r+1), p ≠ 0 ∧ p.totalDegree ≤ D ∧ ∀ x ∈ S, eval (x ∘ j) p = 0

/-- .                                                                                         -/
abbrev TraceAt (H r D T : ℕ) : Prop := ∀ (S : Finset (Point H)) (P : Poly H),
  Dep S r D → (∀ x ∈ S, eval x P ≠ 0) → (S.image (cell P)).card ≤ T * (P.totalDegree+1)^r

/-- .                                                                                 
                                                                   -/
theorem dep_of_wall {H D : ℕ} (hH : 1 ≤ H) {p : Poly H} (hp : p ≠ 0) (hD : p.totalDegree ≤ D)
    {S : Finset (Point H)} (hS : ∀ x ∈ S, eval x p = 0) : Dep S (H-1) D := by
  intro j
  let e := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card _).2
    ⟨j.injective, by simp only [Fintype.card_fin]; omega⟩)
  refine ⟨rename e.symm p, fun hz => hp ((rename_eq_zero_iff_of_injective _ e.symm.injective).1 hz),
    (totalDegree_rename_le _ _).trans hD, fun x hx => ?_⟩
  rw [eval_rename]
  have he : (x ∘ j) ∘ e.symm = x := by
    funext i
    exact congrArg x (e.apply_symm_apply i)
  rw [he, hS x hx]

private theorem used_card {H : ℕ} (amb : AmbientAt H) {α : Type*} (E : Finset α)
    (y : α → Point H) (P : Poly H) : (used E y P).card ≤ (4*P.totalDegree+4*H+1)^H := by
  have hs : SurjOn (cell P) (nz P) (used E y P : Set (Set (Point H))) := by
    intro c hc
    obtain ⟨e,_,he,hc⟩ := mem_used.mp hc
    exact ⟨y e,he,hc⟩
  obtain ⟨S,hS,hi,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  rw [← himg, card_image_of_injOn hi]
  exact amb P S (fun _ hx => hS hx) hi

/-- .                                                                                        
                                                                                        -/
private theorem hits_card {H D T : ℕ} (hH : 1 ≤ H) (tr : TraceAt H (H-1) D T)
    {α : Type*} (E : Finset α) (y : α → Point H) (P p : Poly H) (hp : p ≠ 0)
    (hD : p.totalDegree ≤ D) : ((used E y P).filter (Hits p)).card ≤ T * (P.totalDegree+1)^(H-1) := by
  let W := {x : Point H | eval x P ≠ 0 ∧ eval x p = 0}
  have hs : SurjOn (cell P) W (((used E y P).filter (Hits p)) : Set (Set (Point H))) := by
    intro c hc
    obtain ⟨hc, x, hxc, hxp⟩ := mem_filter.mp hc
    obtain ⟨e,_,_,rfl⟩ := mem_used.mp hc
    exact ⟨x, ⟨connectedComponentIn_subset _ _ hxc,hxp⟩, (connectedComponentIn_eq hxc).symm⟩
  obtain ⟨S,hS,_,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hs
  rw [← himg]
  exact tr S P (dep_of_wall hH hp hD (fun _ hx => (hS hx).2)) (fun _ hx => (hS hx).1)

private theorem sign_on_connected {X : Type*} [TopologicalSpace X] {c : Set X}
    (hc : IsPreconnected c) {f : X → ℝ} (hf : ContinuousOn f c) (hn : ∀ z ∈ c, f z ≠ 0)
    {a x : X} (ha : a ∈ c) (hx : x ∈ c) : side (decide (0 < f a)) (f x) := by
  by_cases h : 0 < f a
  · simp only [h, decide_true, side]
    by_contra! h'
    obtain ⟨z,hz,he⟩ := hc.intermediate_value hx ha hf (show (0 : ℝ) ∈ Icc (f x) (f a) from ⟨h',h.le⟩)
    exact hn z hz he
  · simp only [h, decide_false, side]
    by_contra! h'
    obtain ⟨z,hz,he⟩ := hc.intermediate_value ha hx hf (show (0 : ℝ) ∈ Icc (f a) (f x) from ⟨le_of_not_gt h,h'⟩)
    exact hn z hz he

private theorem component_load {H b : ℕ} {α : Type*} (E : Finset α) (y : α → Point H)
    {F : Fin (H*b) → Poly H}
    (hs : ∀ s, (E.filter fun e => signCell F s (y e)).card ≤ E.card / 2^(H*b)) :
    ∀ c ∈ used E y (∏ i, F i), (2^b)^H * (E.filter fun e => y e ∈ c).card ≤ E.card := by
  intro c hc
  obtain ⟨a,_,ha,rfl⟩ := mem_used.mp hc
  let P := ∏ i, F i
  let s := fun i => decide (0 < eval (y a) (F i))
  have sub : (E.filter fun e => y e ∈ cell P (y a)) ⊆ E.filter fun e => signCell F s (y e) := by
    intro e he
    obtain ⟨he,hc⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨he, fun i => sign_on_connected isPreconnected_connectedComponentIn
      (F i).continuous_eval.continuousOn (fun z hz => ?_) (mem_connectedComponentIn ha) hc⟩
    have hz' : eval z (∏ i, F i) ≠ 0 := connectedComponentIn_subset _ _ hz
    rw [map_prod, Finset.prod_ne_zero_iff] at hz'
    exact hz' i (mem_univ _)
  have h := (Nat.le_div_iff_mul_le (show 0 < (2 : ℕ)^(H*b) by positivity)).1
    ((Finset.card_le_card sub).trans (hs s))
  rw [← pow_mul, Nat.mul_comm b H, Nat.mul_comm (2^(H*b))]
  exact h

/-- .                                                                                    
                                                                                         
                                                                                        -/
theorem exists_of_oracles (H d : ℕ) (hH : 1 ≤ H) (ham : HamBlocks.{u} H d)
    (amb : AmbientAt H) (trace : ∃ T, TraceAt H (H-1) 2 T) :
    ∃ C : ℕ, 1 ≤ C ∧ CutFamily.{u} H C d := by
  obtain ⟨T,tr⟩ := trace
  let A := (4*d+4*H+1)^H
  let B := T*(d+1)^(H-1)
  let C := max 1 (max A B)
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro b α E y
  obtain ⟨F,hF,hdeg,hload⟩ := ham b E y
  let P := ∏ i, F i
  let k : ℕ := 2^b
  have hk : 1 ≤ k := Nat.one_le_two_pow
  change P.totalDegree ≤ d*k at hdeg
  have ha : 4*P.totalDegree+4*H+1 ≤ (4*d+4*H+1)*k := by
    have ht := Nat.le_mul_of_pos_right (4*H+1) hk
    calc _ ≤ 4*(d*k)+(4*H+1)*k := by omega
         _ = _ := by ring
  have hb : P.totalDegree+1 ≤ (d+1)*k := by rw [Nat.add_mul, one_mul]; exact Nat.add_le_add hdeg hk
  refine ⟨⟨F,hF,hdeg,?_,component_load E y hload,?_⟩⟩
  · calc (used E y P).card ≤ _ := used_card amb E y P
         _ ≤ ((4*d+4*H+1)*k)^H := Nat.pow_le_pow_left ha _
         _ = A*k^H := mul_pow ..
         _ ≤ C*k^H := Nat.mul_le_mul_right _ hAC
  · intro p hp hd
    calc ((used E y P).filter (Hits p)).card ≤ _ := hits_card hH tr E y P p hp hd
         _ ≤ T*((d+1)*k)^(H-1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
         _ = B*k^(H-1) := by rw [mul_pow, ← Nat.mul_assoc]
         _ ≤ C*k^(H-1) := Nat.mul_le_mul_right _ hBC

end
end Erdos1083.MarkerCut10
