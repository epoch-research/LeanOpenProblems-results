import Mathlib

/-! # Local spanning path certificates exclude concentrated hyperplanes

In a connected ray-labelled web every marked site has a finite window in which its connected
partners span. If a genuine hyperplane hits such a site, then its mask is mixed at a nearby
site: an all-in mark propagates along any shared row until it reaches the spanning family.
This gives a deterministic estimate uniform over *all* genuine hyperplanes of a catalogue.
-/

namespace Erdos101.SpanPath15

open Set Finset Submodule Relation
open scoped BigOperators

abbrev Site := ℤ × ℤ

noncomputable def box (p : Site) (r : ℕ) : Finset Site :=
  Finset.Icc (p.1-(r:ℤ)) (p.1+r) ×ˢ Finset.Icc (p.2-(r:ℤ)) (p.2+r)

@[simp] theorem mem_box {p u : Site} {r : ℕ} :
    u ∈ box p r ↔ (p.1-(r:ℤ) ≤ u.1 ∧ u.1 ≤ p.1+r) ∧
      (p.2-(r:ℤ) ≤ u.2 ∧ u.2 ≤ p.2+r) := by simp [box,and_assoc]

@[simp] theorem mem_own (p : Site) (r : ℕ) : p ∈ box p r := by simp

theorem box_mono (p : Site) {r s : ℕ} (h : r ≤ s) : box p r ⊆ box p s := by
  intro z hz
  simp only [mem_box] at hz ⊢; omega

theorem box_symm {p u : Site} {r : ℕ} (h : u ∈ box p r) : p ∈ box u r := by
  simp only [mem_box] at h ⊢; omega

theorem box_comp {p u z : Site} {r s : ℕ} (h : u ∈ box p r) (g : z ∈ box u s) :
    z ∈ box p (r+s) := by simp only [mem_box,Nat.cast_add] at *; omega

theorem box_card (p : Site) (r : ℕ) : (box p r).card = (2*r+1)^2 := by
  simp only [box, Finset.card_product, Int.card_Icc, pow_two]
  congr 1 <;> omega

private theorem box_exists (p z : Site) : ∃ r, z ∈ box p r := by
  refine ⟨(p.1-z.1).natAbs+(p.2-z.2).natAbs,?_⟩
  simp only [mem_box, Nat.cast_add]
  omega

variable {E L I : Type*}

structure Web (E L I : Type*) where
  site : E → Site
  row : E → I → L

namespace Web
variable (W : Web E L I)

def linked (x y : E) : Prop := ∃ i j : I, W.row x i = W.row y j

def linkAt (x : E) (r : ℕ) (y z : E) : Prop :=
  W.site y ∈ box (W.site x) r ∧ W.site z ∈ box (W.site x) r ∧ W.linked y z

def localReach (x : E) (r : ℕ) := ReflTransGen (W.linkAt x r) x

theorem reach_mono (e : E) {r s : ℕ} (h : r ≤ s) : W.localReach e r ≤ W.localReach e s :=
  (ReflTransGen.mono <| fun _ _ ⟨h₁,h₂,h₃⟩ ↦
    ⟨box_mono _ h h₁,box_mono _ h h₂,h₃⟩ :
      ReflTransGen (W.linkAt e r) ≤ ReflTransGen (W.linkAt e s)) e

/-- Although globally connecting paths can reach very far, each particular pair of connected
sites is connected in some finite square centered at the first site. -/
theorem reach_local {x y : E} (h : ReflTransGen W.linked x y) : ∃ r, W.localReach x r y := by
  induction h with
  | refl => exact ⟨0,.refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨r,hr⟩ := ih
    obtain ⟨s,hs⟩ := box_exists (W.site x) (W.site a)
    obtain ⟨t,ht⟩ := box_exists (W.site x) (W.site b)
    let R := max r (max s t)
    exact ⟨R,(W.reach_mono x (by dsimp [R]; omega : r ≤ R) a hr).tail
      ⟨box_mono _ (by dsimp [R]; omega : s ≤ R) hs,
       box_mono _ (by dsimp [R]; omega : t ≤ R) ht,hab⟩⟩

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The genuine homogeneous representatives carried by the component of `x` inside its `r`-square.
Only the dimensions of their spans matter, not the chosen projective chart or representative. -/
def localRows (q : L → V) (x : E) (r : ℕ) : Set V :=
  {v | ∃ y j, W.localReach x r y ∧ q (W.row y j) = v}

variable (K) in
def certified (q : L → V) (x : E) (r : ℕ) : Prop :=
  span K (W.localRows q x r) = ⊤

omit [AddCommGroup V] in
theorem localRows_mono (q : L → V) (x : E) : Monotone (W.localRows q x) :=
  fun _ _ h _ ⟨y,j,hr,heq⟩ ↦ ⟨y,j,W.reach_mono x h y hr,heq⟩

theorem cert_mono (q : L → V) (x : E) {r s : ℕ} (h : r ≤ s) (hc : W.certified K q x r) :
    W.certified K q x s := eq_top_mono (Submodule.span_mono <| W.localRows_mono q x h) hc

/-- Pointwise eventual certification from connected finite-rank labels. Its definition uses
only bounded neighborhoods and finite rank tests, no stationary choice of projective basis. -/
theorem exists_certified [FiniteDimensional K V] (q : L → V) (x : E)
    (hc : ∀ y, ReflTransGen W.linked x y)
    (hs : span K {v | ∃ y j, q (W.row y j) = v} = ⊤) : ∃ r, W.certified K q x r := by
  classical
  obtain ⟨s,hsub,_,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K
    {v | ∃ y j, q (W.row y j) = v}
  have he (v : s) : ∃ r, (v : V) ∈ W.localRows q x r := by
    obtain ⟨y,j,hy⟩ := hsub v.property
    obtain ⟨r,hr⟩ := W.reach_local (hc y)
    exact ⟨r,y,j,hr,hy⟩
  choose rr hr using he
  refine ⟨Finset.univ.sup rr,eq_top_mono (Submodule.span_mono ?_) (hspan.trans hs)⟩
  intro v hv
  let i : s := ⟨v,hv⟩
  exact W.localRows_mono q x (Finset.le_sup (Finset.mem_univ i)) (hr i)


def hit (q : L → V) (S : Submodule K V) (x : E) : Prop := ∃ j, q (W.row x j) ∈ S

def mixed (q : L → V) (S : Submodule K V) (x : E) : Prop :=
  W.hit q S x ∧ ∃ j, q (W.row x j) ∉ S

private theorem full_of_hit_not_mixed {q : L → V} {S : Submodule K V} {x : E}
    (hh : W.hit q S x) (hm : ¬ W.mixed q S x) : ∀ j, q (W.row x j) ∈ S :=
  fun j ↦ not_not.mp fun hn ↦ hm ⟨hh,j,hn⟩

/-- Local spanning certificate implies a nearby mixed mark for any proper linear-subspace mask. -/
theorem near_mixed_of_certified {q : L → V} {S : Submodule K V} (hS : S ≠ ⊤) {e : E} {r : ℕ}
    (hc : W.certified K q e r) (hh : W.hit q S e) :
    ∃ z, W.site z ∈ box (W.site e) r ∧ W.mixed q S z := by
  classical
  by_contra! hm
  have inner (y) (hy : W.localReach e r y) : ∀ j, q (W.row y j) ∈ S := by
    induction hy with
    | refl => exact W.full_of_hit_not_mixed hh (hm _ (mem_own _ _))
    | tail h hab ih =>
      obtain ⟨_,hb,i,j,hij⟩ := hab
      exact W.full_of_hit_not_mixed ⟨j,hij ▸ ih i⟩ (hm _ hb)
  apply hS
  apply top_unique
  rw [← (hc : span K (W.localRows q e r) = ⊤),Submodule.span_le]
  rintro _ ⟨y,j,hy,rfl⟩; exact inner y hy j

/-- The set of uncertified marked sites in a finite catalogue, decided classically. -/
noncomputable def failures (q : L → V) (r : ℕ) (U : Finset E) : Finset E :=
by classical exact U.filter (fun x ↦ ¬ W.certified K q x r)

/-- Marks of `D` with at least one endpoint inside and one outside `S`. -/
noncomputable def mixedSet (q : L → V) (S : Submodule K V) (D : Finset E) : Finset E :=
by classical exact D.filter (W.mixed q S)

/-- Total number of incidence slots in the source subspace `S`, with true node multiplicities. -/
noncomputable def incidence [Fintype I] (q : L → V) (S : Submodule K V) (U : Finset E) : ℕ := by
  classical exact ∑ z ∈ U, (Finset.univ.filter fun i ↦ q (W.row z i) ∈ S).card

/-- True hyperplane incidence is bounded by the bad certificate mass plus the number of
mixed marks times the *fixed* area of the certificate window. Arbitrary choices of `S`
after seeing `U`, including on every radius separately, are permitted. -/
theorem incidence_bound [Fintype I] (hW : Function.Injective W.site) (q : L → V)
    (S : Submodule K V) (hS : S ≠ ⊤) (r : ℕ) (U D : Finset E)
    (hD : ∀ x ∈ U, ∀ y, W.site y ∈ box (W.site x) r → y ∈ D) :
    W.incidence q S U ≤ Fintype.card I *
      ((W.failures (K := K) q r U).card + (2*r+1)^2 * (W.mixedSet q S D).card) := by
  classical
  let B := W.failures (K := K) q r U
  let M := W.mixedSet q S D
  let H := U.filter (W.hit q S)
  have hsub : H.image W.site ⊆ B.image W.site ∪ M.biUnion (fun z ↦ box (W.site z) r) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hx
    by_cases hc : W.certified K q x r
    · obtain ⟨y,hy,hm⟩ := W.near_mixed_of_certified hS hc hh
      exact Finset.mem_union_right _ <| Finset.mem_biUnion.mpr
        ⟨y,Finset.mem_filter.mpr ⟨hD x hu y hy,hm⟩,box_symm hy⟩
    · exact Finset.mem_union_left _ <| Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hu,hc⟩,rfl⟩
  have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injective _ hW] at hc1
  have hc2 : (M.biUnion fun z ↦ box (W.site z) r).card ≤ (2*r+1)^2 * M.card :=
    Finset.card_biUnion_le.trans (by simp [box_card,mul_comm])
  have hh : H.card ≤ B.card + (2*r+1)^2 * M.card :=
    hc1.trans (Nat.add_le_add Finset.card_image_le hc2)
  have hWgt : W.incidence q S U ≤ Fintype.card I * H.card := by
    calc
      W.incidence q S U ≤ ∑ x ∈ U, if W.hit q S x then Fintype.card I else 0 := by
        apply Finset.sum_le_sum; intro x _
        split_ifs with h
        · exact Finset.card_le_univ _
        · have hnone : ∀ i, q (W.row x i) ∉ S := fun i hi ↦ h ⟨i,hi⟩
          simp [hnone]
      _ = Fintype.card I * H.card := by simp [← Finset.sum_filter,H,Nat.mul_comm]
  exact hWgt.trans (Nat.mul_le_mul_left _ hh)


open Filter

/-- In an expanding catalogue, uniformly rare mixed-subspace events and eventual certification
in density imply genuine weak general position, uniformly over variable proper subspaces. -/
theorem weak_general_position [Fintype I] (hW : Function.Injective W.site) (q : L → V)
    (U : ℕ → Finset E) (D : ℕ → ℕ → Finset E)
    (hD : ∀ k R x, x ∈ U R → ∀ y, W.site y ∈ box (W.site x) k → y ∈ D k R)
    (hcert : ∀ t : ℝ, 0 < t → ∃ k : ℕ, ∀ᶠ R in atTop,
      ((W.failures (K := K) q k (U R)).card : ℝ) ≤ t * (R:ℝ)^2)
    (hmix : ∀ k : ℕ, ∀ t : ℝ, 0 < t → ∀ᶠ R in atTop, ∀ S : Submodule K V, S ≠ ⊤ →
      ((W.mixedSet q S (D k R)).card : ℝ) ≤ t * (R:ℝ)^2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ S : Submodule K V, S ≠ ⊤ →
      (W.incidence q S (U R) : ℝ) ≤ ε * (R:ℝ)^2 := by
  intro ε hε
  let c : ℝ := Fintype.card I
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let t := ε/(2*(c+1))
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨k,hk⟩ := hcert t ht
  let b : ℝ := ((2*k+1:ℕ)^2:ℕ)
  have hb : 0 < b := by dsimp [b]; positivity
  filter_upwards [hk, hmix k (t/b) (by positivity)] with R h₁ h₂
  intro S hS
  have hb' : b * ((W.mixedSet q S (D k R)).card : ℝ) ≤ t*(R:ℝ)^2 := by
    have h := mul_le_mul_of_nonneg_left (h₂ S hS) hb.le
    calc
      b * _ ≤ _ := h
      _ = _ := by field_simp
  have h := W.incidence_bound hW q S hS k (U R) (D k R) (hD k R)
  have hh : (W.incidence q S (U R):ℝ) ≤ c *
      (((W.failures (K := K) q k (U R)).card : ℝ) + b * ((W.mixedSet q S (D k R)).card : ℝ)) :=
    by simpa only [c,b,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr h
  have he : 2 * (c+1)*t = ε := by dsimp only [t]; field_simp
  exact hh.trans <| (mul_le_mul_of_nonneg_left (add_le_add h₁ hb') hc).trans (by nlinarith [mul_nonneg ht.le (sq_nonneg (R:ℝ)),congrArg (· *(R:ℝ)^2) he])

/-- A finite test for certification, suitable for measurable rank data in a variable
projective space: only genuine independence predicates, not actual coordinates, are needed. -/
theorem certified_iff [FiniteDimensional K V] (q : L → V) (e : E) (r : ℕ) :
    W.certified K q e r ↔ ∃ a : Fin (Module.finrank K V) → E × I,
      (∀ j, W.localReach e r (a j).1) ∧ LinearIndependent K (fun i ↦ q (W.row (a i).1 (a i).2)) := by
  constructor
  · intro hc
    obtain ⟨v,hv,_,hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (W.localRows q e r)
    choose yz zz hpath hq using hv
    have hd : Module.finrank K (span K (W.localRows q e r)) = Module.finrank K V := by
      rw [hc,finrank_top]
    let e' := finCongr hd.symm
    refine ⟨fun i ↦ (yz (e' i),zz (e' i)),fun i ↦ hpath (e' i),?_⟩
    simpa only [hq,Function.comp_def] using hind.comp e' e'.injective
  · rintro ⟨a,ha,hi⟩
    apply eq_top_mono (Submodule.span_mono ?_)
      (hi.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _))
    rintro _ ⟨j,rfl⟩
    exact ⟨(a j).1,(a j).2,ha j,rfl⟩

end Web

section MeasurableCode

variable {Ω : Type*} [MeasurableSpace Ω]

private def pathOfLength (r : E → E → Prop) : ℕ → E → E → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, pathOfLength r n x z ∧ r z y

private theorem path_iff {r : E → E → Prop} {x y : E} :
    ReflTransGen r x y ↔ ∃ n, pathOfLength r n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | tail _ h ih => obtain ⟨n,hn⟩ := ih; exact ⟨n+1,_,hn,h⟩
  · rintro ⟨n,h⟩
    induction n generalizing y with
    | zero => exact (h : x=y) ▸ .refl
    | succ _ ih => obtain ⟨z,hz,hy⟩ := h; exact (ih hz).tail hy

/-- Reachability through any countably coded measurable relation is a measurable test. -/
theorem measurable_path [Countable E] (r : Ω → E → E → Prop)
    (h : ∀ x y, MeasurableSet {ω | r ω x y}) (x y : E) :
    MeasurableSet {ω | ReflTransGen (r ω) x y} := by
  have hh (n : ℕ) (x y : E) : MeasurableSet {ω | pathOfLength (r ω) n x y} := by
    induction n generalizing x y with
    | zero => by_cases hp : x = y <;> simp [pathOfLength,hp]
    | succ n ih =>
      simp only [pathOfLength,Set.ofPred_exists]
      exact MeasurableSet.iUnion fun z ↦ (ih x z).inter (h z y)
  simp only [path_iff,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n ↦ hh n x y

/-- The finite spanning-path certificate in `certified_iff` is measurable solely from
measurable row links and finite-coordinate basis flags. The fields/rays need not be
measurably embedded into a fixed projective chart. -/
theorem measurable_certificate [Countable E] [Countable I] (d : ℕ)
    (r : Ω → E → E → Prop) (h : ∀ x y, MeasurableSet {ω | r ω x y})
    (basis : Ω → (Fin d → E × I) → Prop) (hb : ∀ a, MeasurableSet {ω | basis ω a}) (x : E) :
    MeasurableSet {ω | ∃ a : Fin d → E × I,
      (∀ j, ReflTransGen (r ω) x (a j).1) ∧ basis ω a} := by
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion; intro a
  change MeasurableSet ({ω | ∀ j, ReflTransGen (r ω) x (a j).1} ∩ {ω | basis ω a})
  rw [Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j ↦ measurable_path r h x (a j).1).inter (hb a)

end MeasurableCode

end Erdos101.SpanPath15
