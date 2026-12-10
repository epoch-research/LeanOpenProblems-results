import Submission.ObservedBranch
import Submission.StaticMarks

/-!
# Finite two-unary terminal from the original flip records

There is no fixed midpoint or preselected proper lift in the input. The
three-slot genuine array and the true fourth flip incidence give those, with a
projection onto a subset of actual marks. The output is either the ordinary
paired support data (in the current field) or the centered cube data needed by
a two-frame specialization, with one ground coefficient table and proper marks.
-/
noncomputable section
open Finset MvPolynomial
namespace Erdos104.RawCubeBranch
open StaticMarks PairedSupport ReflectedCarriers CarrierBridge
variable {k L I B C : Type*} [Field k] [Field L] [Algebra k L]

/-- Unaries can be given by their *original labels*, not by a field-valued
coordinate from which a label has been globally recovered. -/
private lemma by_value {U F : Type*} [Zero F] (S : Finset U) (u v : U → F) (hi : Set.InjOn u (↑S)) :
    ∃ w : F → F, ∀ a∈S, w (u a)=v a := by
  classical
  let w (z : F) := if h : ∃a∈S, u a=z then v h.choose else 0
  refine ⟨w,fun a ha => ?_⟩
  have h : ∃a'∈S, u a'=u a := ⟨a,ha,rfl⟩
  have he := hi h.choose_spec.1 ha h.choose_spec.2
  simp only [w,dif_pos h,he]

/-- Static first, then the moving roles linked to the first/second unary polynomials. -/
def roles (A : I → k) (b : I → B) (c : I → C) (x : B → L) (y : C → L) : Fin 3 → I → L :=
  ![algebraMap k L ∘ A, x ∘ b, y ∘ c]

open Classical in
/-- True unit data for the *same* three sites and same injectively labelled centers. -/
structure Actual (E : Finset I) (z : Fin 3 → I → L) (q : I → L) (σ : L ≃+* L) (n J : ℕ) : Prop where
  size : ∀ r, (E.image (z r)).card≤n
  mass : n^2≤J*E.card
  centers : Set.InjOn q ↑E
  proper : ∀ e∈E, Function.Injective (fun r => z r e)
  hit : ∀ e∈E, ∀r, UnitAt σ.toRingHom (z r e) (q e)

/-- This is the entire four-unit and distinct-lift input for ordinary-frame
specialization on precisely the retained marks; no geometric cap is assumed. -/
def Lifted (W : Finset I) (z : Fin 3 → I → L) (q : I → L) (σ : L ≃+* L) (s : L) : Prop :=
  ∀ e∈W, Function.Injective (fun r => (z r e-s/2)^2) ∧
    (∀r, UnitAt σ.toRingHom (z r e-s/2) (q e-s/2)) ∧
    UnitAt σ.toRingHom ((z 0 e-s/2)+(z 1 e-s/2)+(z 2 e-s/2)) (q e-s/2)

private theorem actual_cap {E : Finset I} {z : Fin 3 → I → L} {q : I → L} {σ : L ≃+* L} {n J : ℕ}
    (R : Actual E z q σ n J) (v w : Fin 3) (hne : v ≠ w) : Cap E (z v) (z w) 2 := by
  have hh (r : Fin 3) (e) (he : e∈E) : SevenFiber.Circle (z r e,σ (z r e)) (q e,σ (q e)) := by
    have uh := R.hit e he r
    change (z r e-q e)*σ (z r e-q e)=1 at uh
    rw [map_sub] at uh
    change (q e-z r e)*(σ (q e)-σ (z r e))=1
    linear_combination uh
  exact circle_cap E (z v) (z w) σ (fun e => (q e, σ (q e)))
    (fun _ he _ hf heq => R.centers he hf (congrArg Prod.fst heq)) (hh v) (hh w) (fun e he h => hne (R.proper e he h))

private theorem pull_cap {U V X Y : Type*} [DecidableEq U] [DecidableEq V] {E M : Finset I} (hME : M⊆E)
    (a : I → U) (b : I → V) (p : U → X) (q : V → Y) {m : ℕ}
    (H : Cap E (p ∘ a) (q ∘ b) m) : ∀ u v, (M.filter (fun i => a i=u ∧ b i=v)).card ≤ m := by
  classical
  intro u v
  apply (card_le_card _).trans (H (p u) (q v))
  intro i hi
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hME he, congrArg p h₁,congrArg q h₂⟩

def menuIndex (t : Fin 3) : Partner := ![Partner.actual,Partner.reflected,Partner.corrected] t

theorem observed_index (z w z' w' : L) (i : Fin 3) :
    observed (menuIndex i) z w z' w' = ![w,w',w'+4/(z-z')] i := by fin_cases i <;> rfl

/-- Exact row representation of the two degree-bounded unary families. The two
indices `j₁,j₂` use the same order as `ChartSeedCarrier.menu`. -/
structure PairTests (E : Finset I) (A : I → k) (b : I → B) (c : I → C) (x x' : B → L) (y y' : C → L)
    (σ₀ : k ≃+* k) (σ : L ≃+* L) (D : ℕ) where
  u : B → Entry k D
  w : C → Entry k D
  j₁ : Fin 3
  j₂ : Fin 3
  static : ∀ e∈E, eval ![A e,σ₀ (A e)] (u (b e)).val=0 ∧ eval ![A e,σ₀ (A e)] (w (c e)).val=0
  test : let Z := fun z z' (j : Fin 3) => ![z,![σ z,σ z',σ z'+4/(z-z')] j];
    ∀e∈E, eval₂ (algebraMap k L) (Z (x (b e)) (x' (b e)) j₁) (u (b e)).val=0 ∧
          eval₂ (algebraMap k L) (Z (x' (b e)) (x (b e)) j₁) (u (b e)).val=0 ∧
          eval₂ (algebraMap k L) (Z (y (c e)) (y' (c e)) j₂) (w (c e)).val=0

section
open Classical in
/-- Complete proper finite transfer following a true-row paired (two-discriminant)
square certificate; the input `fourth` is at `a+c-b'`, not the recentered sum.
The only degree budget is the degree `D` of the original unaries. -/
theorem paired [CharZero L] [IsAlgClosed k]
    (E : Finset I) (A : I → k) (b : I → B) (c : I → C) (x x' : B → L) (y y' : C → L) (q : I → L)
    (σ₀ : k ≃+* k) (σ : L ≃+* L) (hσ : Function.Involutive σ)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x)) {n J D : ℕ}
    (R : Actual E (roles A b c x y) q σ n J) (P : PairTests E A b c x x' y y' σ₀ σ D)
    (hx : Set.InjOn x ↑(E.image b)) (hy : Set.InjOn y ↑(E.image c))
    (hdx : ∀e∈E,x (b e)≠x' (b e)) (hdy : ∀e∈E,y (c e)≠y' (c e))
    (hmid : ∀e∈E,x (b e)+x' (b e)=y (c e)+y' (c e))
    (fourth : ∀e∈E, UnitAt σ.toRingHom ((algebraMap k L (A e))+y (c e)-x' (b e)) (q e))
    (hJ : 0<J) (hD : 2≤D) (room : 1024*J^4*D^2<n) :
    let z := roles A b c x y
    ∃ W ⊆ E, n^2 ≤ 512*J^4*W.card ∧
      (Supported W σ (z 0) (z 1) (z 2) ∨ ∃ s, Ground (k:=k) W σ s (z 0) (z 1) (z 2) D ∧ Lifted W z q σ s) := by
  classical
  let z := roles A b c x y
  have room' : 24*J^2≤n := by
    have hr : 1≤J^2*D^2 := Nat.mul_pos (pow_pos hJ 2) (pow_pos (by omega) 2)
    calc 24*J^2 ≤ 1024*J^2 * (1:ℕ) := by omega
         _ ≤ 1024*J^2*(J^2*D^2) := Nat.mul_le_mul_left _ hr
         _ = 1024*J^4*D^2 := by ring
         _ ≤ n := room.le
  obtain ⟨X,hX⟩ := by_value (E.image b) x x' hx
  obtain ⟨Y,hY⟩ := by_value (E.image c) y y' hy
  have hx' (i) (hi : i∈E) : X (z 1 i)=x' (b i) := hX _ (mem_image_of_mem _ hi)
  have hy' (i) (hi : i∈E) : Y (z 2 i)=y' (c i) := hY _ (mem_image_of_mem _ hi)
  obtain ⟨s,M,hME,hM,hout⟩ := StaticMarks.observed σ.toRingHom E z q X Y (Nat.zero_lt_of_lt room) room'
    R.size R.mass R.centers R.proper R.hit (fun i hi => by rw [hx' _ hi,hy' _ hi]; exact hmid _ hi)
    (fun i hi => by rw [hx' _ hi]; exact fourth _ hi)
  let a (i : I) : Fin 2 → k := ![A i,σ₀ (A i)]
  let ι := algebraMap k L
  have sA : (M.image a).card≤n := by
    have he : M.image a=(M.image A).image (fun t => ![t,σ₀ t]) := by rw [image_image]; rfl
    rw [he]
    apply Finset.card_image_le.trans
    calc (M.image A).card ≤ (E.image A).card := card_le_card (image_subset_image hME)
         _ = (E.image (z 0)).card := by rw [show z 0=ι ∘ A from rfl,← image_image,card_image_of_injective _ ι.injective]
         _ ≤ n := R.size _
  have sB : (M.image b).card≤n := (card_le_card <| image_subset_image hME).trans <| calc
    (E.image b).card = (E.image (z 1)).card := by rw [show z 1=x ∘ b from rfl,← image_image,card_image_of_injOn hx]
    _ ≤ n := R.size _
  have sC : (M.image c).card≤n := (card_le_card <| image_subset_image hME).trans <| calc
    (E.image c).card = (E.image (z 2)).card := by rw [show z 2=y ∘ c from rfl,← image_image,card_image_of_injOn hy]
    _ ≤ n := R.size _
  have Mrow : MenuRow M a b c x x' y y' σ s n (4*J^2) 2 D := {
    t₁ := menuIndex P.j₁, t₂ := menuIndex P.j₂, u := P.u, w := P.w,
    har := fun i _ => compat (A i), hx := hx.mono (image_subset_image hME), hy := hy.mono (image_subset_image hME),
    hsb := fun i hi => by simpa only [hX _ (mem_image_of_mem _ (hME hi)),show z 1 i=x (b i) from rfl] using (hout i hi).1,
    hsc := fun i hi => by simpa only [hY _ (mem_image_of_mem _ (hME hi)),show z 2 i=y (c i) from rfl] using (hout i hi).2.1,
    hvb := fun i hi => hdx _ (hME hi), hvc := fun i hi => hdy _ (hME hi),
    hA := sA, hB := sB, hC := sC, mass := hM, static := fun i hi => P.static i (hME hi),
    ab := pull_cap hME a b (fun u => ι (u 0)) x (actual_cap R 0 1 (by decide)),
    ac := pull_cap hME a c (fun u => ι (u 0)) y (actual_cap R 0 2 (by decide)),
    test := by dsimp only; intro i hi; simpa only [observed_index] using P.test i (hME hi) }
  obtain ⟨W,hWM,hW,hh⟩ := observed_branch Mrow σ₀ hσ compat hD (by positivity) (by decide) (r:=16*J^2) (by ring) (by
    calc 4*(16*J^2)^2*D^2 = 1024*J^4*D^2 := by ring
         _ < n := room)
  refine ⟨W,hWM.trans hME,?_,?_⟩
  · convert hW using 1; ring
  · rcases hh with hh|hh
    · exact Or.inl hh
    · exact Or.inr ⟨s,hh,fun i hi => (hout i (hWM hi)).2.2⟩

/-- A sharp (degree-one in the ordinate) single-discriminant unary certificate. -/
structure SingleTests (E : Finset I) (A : I → k) (b : I → B) (x : B → L)
    (σ₀ : k ≃+* k) (σ : L ≃+* L) (D : ℕ) where
  u : B → Entry k D
  linear : ∀v,(u v).val.degreeOf 1≤1
  test : ∀ e∈E, eval ![A e,σ₀ (A e)] (u (b e)).val=0 ∧
    eval₂ (algebraMap k L) ![x (b e),σ (x (b e))] (u (b e)).val=0

open Classical in
/-- Native single-discriminant alternative at either moving slot. -/
theorem single (E : Finset I) (A : I → k) (b : I → B) (x : B → L) (q : I → L)
    (σ₀ : k ≃+* k) (hσ₀ : Function.Involutive σ₀) (σ : L ≃+* L)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x)) {n J D : ℕ}
    {z : Fin 3 → I → L} (j : Fin 3) (hj : 0≠j) (hz : z 0 = algebraMap k L ∘ A) (hb : z j=x ∘ b)
    (R : Actual E z q σ n J) (P : SingleTests E A b x σ₀ σ D) (hx : Set.InjOn x ↑(E.image b))
    (hJ : 0<J) (room : 64*J^2*D^2<n) :
    ∃ W ⊆ E, n^2 ≤ 32*J^2*W.card ∧ ∃ d : Fin 4 → L, d≠0 ∧ PairOn W σ d (z 0) (z j) := by
  classical
  let a (i : I) : Fin 2 → k := ![A i,σ₀ (A i)]
  let ι := algebraMap k L
  have sA : (E.image a).card≤n := by
    rw [show E.image a=(E.image A).image (fun t => ![t,σ₀ t]) from by rw [image_image]; rfl]
    apply Finset.card_image_le.trans
    simpa only [hz,← image_image,card_image_of_injective _ (algebraMap k L).injective] using R.size 0
  have sB : (E.image b).card≤n := by simpa only [hb,← image_image,card_image_of_injOn hx] using R.size j
  have hcap := actual_cap R 0 j hj
  rw [hz,hb] at hcap
  obtain ⟨W,hWE,hW,d,hd,hPW⟩ := PairedSupport.single E a b (fun v => ![x v,σ (x v)]) σ₀ hσ₀ σ compat
    (fun _ _ => rfl) (fun _ _ => rfl) P.u P.linear hJ (κ:=2) (by decide) (r:=4*J) (by ring)
    (by calc 4*(4*J)^2*D^2 = 64*J^2*D^2 := by ring
             _ < n := room) sA sB R.mass P.test (pull_cap Subset.rfl a b (fun u => ι (u 0)) x hcap)
  exact ⟨W,hWE, by convert hW using 1; ring, d,hd, hz ▸ hb ▸ hPW⟩

/-- The raw joint-flip conclusions, before any coherent midpoint is imposed. -/
structure PairData (E : Finset I) (A : I → k) (b : I → B) (c : I → C) (x : B → L) (y : C → L) (q : I → L)
    (σ₀ : k ≃+* k) (σ : L ≃+* L) (D : ℕ) where
  x' : B → L
  y' : C → L
  family : PairTests E A b c x x' y y' σ₀ σ D
  hdx : ∀e∈E,x (b e)≠x' (b e)
  hdy : ∀e∈E,y (c e)≠y' (c e)
  hmid : ∀e∈E,x (b e)+x' (b e)=y (c e)+y' (c e)
  fourth : ∀e∈E, UnitAt σ.toRingHom ((algebraMap k L (A e))+y (c e)-x' (b e)) (q e)

open Classical in
/-- A common API for the single-left, single-right and paired flip/spread
alternatives. The proper translated records and the original-density bound
share no hidden dependence on indices, mark counts, or choice of case. -/
theorem alternatives [CharZero L] [IsAlgClosed k]
    (E : Finset I) (A : I → k) (b : I → B) (c : I → C) (x : B → L) (y : C → L) (q : I → L)
    (σ₀ : k ≃+* k) (hσ₀ : Function.Involutive σ₀) (σ : L ≃+* L) (hσ : Function.Involutive σ)
    (compat : ∀ x, algebraMap k L (σ₀ x)=σ (algebraMap k L x)) {n J D : ℕ}
    (R : Actual E (roles A b c x y) q σ n J)
    (P : Nonempty (SingleTests E A b x σ₀ σ D) ∨ Nonempty (SingleTests E A c y σ₀ σ D) ∨
      Nonempty (PairData E A b c x y q σ₀ σ D))
    (hx : Set.InjOn x ↑(E.image b)) (hy : Set.InjOn y ↑(E.image c))
    (hJ : 0<J) (hD : 2≤D) (room : 1024*J^4*D^2<n) :
    let z := roles A b c x y
    ∃ W ⊆ E, n^2 ≤ 512*J^4*W.card ∧
      (Supported W σ (z 0) (z 1) (z 2) ∨ ∃ s, Ground (k:=k) W σ s (z 0) (z 1) (z 2) D ∧ Lifted W z q σ s) := by
  have lo : 32*J^2≤512*J^4 := by calc
    _ ≤ (512*J^2)*(1:ℕ) := by omega
    _ ≤ (512*J^2)*(J^2) := Nat.mul_le_mul_left _ (pow_pos hJ _)
    _ = _ := by ring
  have small : 64*J^2*D^2<n := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) room
    calc _ ≤ (1024*J^2)*(1:ℕ) := by omega
         _ ≤ (1024*J^2)*(J^2) := Nat.mul_le_mul_left _ (pow_pos hJ _)
         _ = _ := by ring
  rcases P with h|h|h <;> obtain ⟨P⟩ := h
  · obtain ⟨W,hWE,hW,d,hd,hh⟩ := single E A b x q σ₀ hσ₀ σ compat 1 (by decide) rfl rfl R P hx hJ small
    exact ⟨W,hWE,hW.trans (Nat.mul_le_mul_right _ lo),Or.inl ⟨d,hd,Or.inl hh⟩⟩
  · obtain ⟨W,hWE,hW,d,hd,hh⟩ := single E A c y q σ₀ hσ₀ σ compat 2 (by decide) rfl rfl R P hy hJ small
    exact ⟨W,hWE,hW.trans (Nat.mul_le_mul_right _ lo),Or.inl ⟨d,hd,Or.inr (Or.inl hh)⟩⟩
  · exact paired E A b c x P.x' y P.y' q σ₀ σ hσ compat R P.family hx hy P.hdx P.hdy P.hmid P.fourth hJ hD room

/-- Direct guard for motion at the pair of ordinary frames. The ground midpoint
may vary freely between different finite input rows. -/
lemma tagged_move {W : Finset I} {A B C : I → L} {D : ℕ} {s : L} {σ : L ≃+* L}
    (H : Ground (k:=k) W σ s A B C D) {z : L} (hz : Transcendental k z) :
    Transcendental k ((z-s/2)^2) := by
  obtain ⟨h,he,_⟩ := H
  rw [←he]; exact translated_sq_trans hz _

end
end Erdos104.RawCubeBranch
