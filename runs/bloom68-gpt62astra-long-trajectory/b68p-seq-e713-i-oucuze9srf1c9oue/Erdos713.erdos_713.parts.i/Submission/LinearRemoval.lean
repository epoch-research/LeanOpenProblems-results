import Submission.LinearRemovalClean
import Submission.ShadowPattern

/-!
# Removal for the Fano plane and its six sides

* `partite_removal` is the general few-homomorphisms/deletion theorem for
  row-specific relations; `injective_removal` only needs *few injective maps*.
* `BlueFar r B ε` says every collection of unordered blue triples hitting
  all injective labeled copies costs at least `ε |X|³`.
* `blue_many` gives `c |X|^(v+1)` injective labeled copies on `v+1` roles
  from this hypothesis. A packing suffices by `blueFar_of_packing`.
* `fano_many` uses `Shadow713.rows`; `sides_many` uses exactly the first
  six rows and does not test the closing line at all.
-/

namespace Shadow713.LinearRemoval
open Finset Function
noncomputable section
universe u

open scoped Classical in
/-- Injective labeled copies for ordered, row-specific relations. -/
def Embs {m v : ℕ} {X : Type*} [Fintype X] (r : Fin m → Triple (Fin v))
    (E : Fin m → Finset (Triple X)) := (Homs r E).filter Injective

open scoped Classical in
/-- Collision estimate, independent of the relations. To count maps with a
fixed collision `x i = x j`, drop slot `i`; it is forced by slot `j`. -/
theorem collision_bound {v : ℕ} {X : Type*} [Fintype X] (S : Finset (Fin (v+1) → X)) :
    (S.filter fun x ↦ ¬Injective x).card ≤ (v+1)^2 * (Fintype.card X)^v := by
  classical
  let Q (p : Fin (v+1) × Fin (v+1)) :=
    univ.filter fun x : Fin (v+1) → X ↦ p.1 ≠ p.2 ∧ x p.1 = x p.2
  have hQ (p) : (Q p).card ≤ (Fintype.card X)^v := by
    calc _ ≤ (univ : Finset (Fin v → X)).card := by
           apply card_le_card_of_injOn (fun x ↦ x ∘ p.1.succAbove) (fun _ _ ↦ mem_univ _)
           intro x hx y hy hxy
           obtain ⟨hne,ex⟩ := (mem_filter.mp hx).2
           have ey := (mem_filter.mp hy).2.2
           have heq (l) (hl : l ≠ p.1) : x l = y l := by
             obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hl
             exact congr_fun hxy j
           funext l; rcases eq_or_ne l p.1 with rfl|hl
           · exact ex.trans ((heq p.2 hne.symm).trans ey.symm)
           · exact heq l hl
         _ = _ := by simp
  calc _ ≤ (univ.biUnion Q).card := by
         apply card_le_card; intro x hx
         obtain ⟨a,b,he,hne⟩ := not_injective_iff.mp (mem_filter.mp hx).2
         exact mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩
       _ ≤ ∑ p, (Q p).card := card_biUnion_le
       _ ≤ ∑ _p : Fin (v+1) × Fin (v+1), (Fintype.card X)^v := sum_le_sum fun p _ ↦ hQ p
       _ = _ := by simp [sq]

open scoped Classical in
/-- Few injective labeled copies suffice for partite deletion on sufficiently
large finite hosts. Even **noninjective** maps are absent after deletion. -/
theorem injective_removal {m v : ℕ} (r : Fin m → Triple (Fin (v+1))) (hr : Linear r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (X : Type u) [Fintype X], N ≤ Fintype.card X →
      ∀ E : Fin m → Finset (Triple X), ((Embs r E).card : ℝ) < c * (Fintype.card X : ℝ)^(v+1) →
        ∃ D : Fin m → Finset (Triple X), (∀ i, D i ⊆ E i) ∧
          (∑ i, ((D i).card : ℝ)) ≤ ε * (Fintype.card X : ℝ)^3 ∧
          Homs r (fun i ↦ E i \ D i) = ∅ := by
  classical
  obtain ⟨γ,hγ,hrem⟩ := partite_removal.{u} r hr ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2*((v:ℝ)+1)^2/γ)
  refine ⟨γ/2,half_pos hγ,N+1,?_⟩
  intro X _ hn E hfew
  have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  let n : ℝ := Fintype.card X
  have hn₀ : 0 ≤ n := Nat.cast_nonneg _
  have hl : ((v:ℝ)+1)^2 ≤ γ/2*n := by
    have hb := (div_lt_iff₀ hγ).mp (hN.trans_le (Nat.cast_le.mpr (show N ≤ Fintype.card X by omega)))
    dsimp only [n]; linarith
  have hcol : (Homs r E).card ≤ (Embs r E).card + (v+1)^2 * (Fintype.card X)^v := by
    rw [← card_filter_add_card_filter_not (s := Homs r E) Injective]
    exact Nat.add_le_add_left (collision_bound _) _
  apply hrem X E
  calc _ ≤ (Embs r E).card + ((v:ℝ)+1)^2*n^v := by dsimp only [n]; exact_mod_cast hcol
       _ < γ/2*n^(v+1) + γ/2*n*n^v := add_lt_add_of_lt_of_le hfew
         (mul_le_mul_of_nonneg_right hl (pow_nonneg hn₀ _))
       _ = _ := by dsimp only [n]; ring

open scoped Classical in
/-- Forget the order of an ordered triple. -/
def tripleSet {X : Type*} (t : Triple X) : Finset X := univ.image t

theorem tripleSet_eq {X : Type*} [DecidableEq X] (t : Triple X) :
    tripleSet t = {t 0, t 1, t 2} := by
  ext x
  simp [tripleSet, Fin.exists_fin_succ, eq_comm]

@[simp] theorem card_tripleSet {X : Type*} {t : Triple X} (ht : Injective t) :
    (tripleSet t).card = 3 := by
  classical
  simp [tripleSet, card_image_of_injective _ ht]

open scoped Classical in
/-- Pull an unordered triple relation back to ordered triples. -/
def blueRel {X : Type*} [Fintype X] (B : Finset (Finset X)) : Finset (Triple X) :=
  univ.filter fun t ↦ tripleSet t ∈ B

@[simp] theorem mem_blueRel {X : Type*} [Fintype X] {B : Finset (Finset X)} {t} :
    t ∈ blueRel B ↔ tripleSet t ∈ B := by simp [blueRel]

/-- All injective labeled copies in one ordinary (unordered) relation. -/
def blueCopies {m v : ℕ} {X : Type*} [Fintype X] (r : Fin m → Triple (Fin v))
    (B : Finset (Finset X)) := Embs r (fun _ ↦ blueRel B)

@[simp] theorem mem_blueCopies {m v : ℕ} {X : Type*} [Fintype X] {r : Fin m → Triple (Fin v)}
    {B : Finset (Finset X)} {x} :
    x ∈ blueCopies r B ↔ Injective x ∧ ∀ i, tripleSet (x ∘ r i) ∈ B := by
  simp [blueCopies, Embs, and_comm]

/-- Distance hypothesis for the ordinary (uncolored) blue relation: cost of
any hitting set for the injective labeled copies. -/
def BlueFar {m v : ℕ} {X : Type*} [Fintype X] (r : Fin m → Triple (Fin v))
    (B : Finset (Finset X)) (ε : ℝ) : Prop :=
  ∀ D ⊆ B, (∀ x ∈ blueCopies r B, ∃ i, tripleSet (x ∘ r i) ∈ D) →
    ε * (Fintype.card X : ℝ)^3 ≤ D.card

/-- A family of edge-disjoint copies certifies deletion distance. -/
theorem blueFar_of_packing {m v : ℕ} {X : Type*} [Fintype X] (r : Fin m → Triple (Fin v))
    (B : Finset (Finset X)) (ε : ℝ) (S : Finset (Fin v → X)) (hS : S ⊆ blueCopies r B)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ i j, tripleSet (x ∘ r i) ≠ tripleSet (y ∘ r j))
    (hsize : ε * (Fintype.card X : ℝ)^3 ≤ S.card) : BlueFar r B ε := by
  intro D _ hhit
  choose i hi using fun x : S ↦ hhit x.val (hS x.property)
  let f (x : S) : D := ⟨tripleSet (x.val ∘ r (i x)), hi x⟩
  apply hsize.trans
  have hf : Injective f := by
    intro x y he
    apply Subtype.ext; by_contra hne
    exact hdisj _ x.property _ y.property hne (i x) (i y) (congrArg Subtype.val he)
  exact_mod_cast card_le_card_of_injective hf

/-- Quantifiers and normalization in the blue supersaturation theorem; the
constants are independent of `X` and of its blue triples. -/
def BlueSupersaturation {m v : ℕ} (r : Fin m → Triple (Fin v)) (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (X : Type u) [Fintype X], N ≤ Fintype.card X →
    ∀ B : Finset (Finset X), BlueFar r B ε →
      c * (Fintype.card X : ℝ)^v ≤ (blueCopies r B).card

/-- Dense linear removal in its ordinary uncolored, injective form. -/
theorem blue_many {m v : ℕ} (r : Fin m → Triple (Fin (v+1))) (hr : Linear r)
    (ε : ℝ) (hε : 0 < ε) : BlueSupersaturation.{u} r ε := by
  classical
  obtain ⟨c,hc,N,hrem⟩ := injective_removal.{u} r hr (ε/2) (half_pos hε)
  refine ⟨c,hc,N+1,?_⟩
  intro X _ hn B hfar
  by_contra! hfew
  obtain ⟨D,hD,hcost,hfree⟩ := hrem X (by omega) (fun _ ↦ blueRel B) hfew
  let U := univ.biUnion fun i ↦ (D i).image tripleSet
  have hU : U ⊆ B := by
    intro t ht
    obtain ⟨i,_,hh⟩ := mem_biUnion.mp ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
    exact mem_blueRel.mp (hD i ha)
  have hit (x) (hx : x ∈ blueCopies r B) : ∃ i, tripleSet (x ∘ r i) ∈ U := by
    by_contra! hmiss
    have hmem : x ∈ Homs r (fun i ↦ blueRel B \ D i) := by
      apply mem_Homs.mpr; intro i
      refine mem_sdiff.mpr ⟨mem_blueRel.mpr ((mem_blueCopies.mp hx).2 i), ?_⟩
      exact fun h ↦ hmiss i (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem tripleSet h⟩)
    simp only [hfree, notMem_empty] at hmem
  have hsize : U.card ≤ ∑ i, (D i).card := card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le)
  have hsize' : (U.card : ℝ) ≤ ∑ i, ((D i).card : ℝ) := by exact_mod_cast hsize
  have hn' : 0 < (Fintype.card X : ℝ)^3 := by
    have : 0 < (Fintype.card X : ℝ) := by exact_mod_cast (show 0 < Fintype.card X by omega)
    positivity
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hε) hn'))
    ((hfar U hU hit).trans (hsize'.trans hcost))

/-- The open six sides, in exactly the order of `Shadow713.rows`. -/
def sideRows (i : Fin 6) : Triple (Fin 7) := rows i.castSucc

theorem rows_linear : Linear rows := by
  unfold Linear Injective
  decide

theorem sideRows_linear : Linear sideRows := by
  unfold Linear Injective
  decide

/-- Fano plane: all seven triples. -/
theorem fano_many (ε : ℝ) (hε : 0 < ε) : BlueSupersaturation.{u} rows ε :=
  blue_many rows rows_linear ε hε

/-- Open Fano configuration: six side triples on the same seven distinct labels. -/
theorem sides_many (ε : ℝ) (hε : 0 < ε) : BlueSupersaturation.{u} sideRows ε :=
  blue_many sideRows sideRows_linear ε hε

end
end Shadow713.LinearRemoval
