import Submission.E101.Weld.ArithmeticPrimitive

/-! # Actual homogeneous rows on named wires in a common number-field frame

`input` and `output` each have two roles. All four raw coefficients are
nonzero; the input columns are independent on the marked two-space. The
literal interpolation menu is extracted from the finite catalogue itself.
There is no compatibility assumption on a separately posited label menu. -/
namespace E101.Weld.Arithmetic
open Finset Matrix Local Function
open scoped Classical NumberField
noncomputable section
variable {K W P τ I : Type*} [Field K] {m : ℕ}

structure Table (K W P : Type*) [Field K] (m : ℕ) where
  q : W → Vec m K
  nz : ∀ w, q w ≠ 0
  input : P → Fin 2 → W
  output : P → Fin 2 → W
  raw : P → Fin 2 → Fin 2 → Kˣ
  independent : ∀ p, LinearIndependent K (q ∘ input p)
  relation : ∀ p k, q (output p k) = ∑ j, (raw p k j : K) • q (input p j)

/-- One common placement and one scalar per named wire on that block. -/
structure Block (C : Catalogue τ I K m) (q : W → Vec m K) where
  key : ↥C.menu
  wires : Finset W
  slot : W → I
  maps : Set.MapsTo slot wires (C.slots key)
  inj : Set.InjOn slot wires
  matrix : (Mat m K)ˣ
  scale : W → Kˣ
  placed : ∀ w ∈ wires, q w = (scale w : K) • (matrix : Mat m K).mulVec (C.col key (slot w))

variable (R : Table K W P m) {C : Catalogue τ I K m}

def Table.On (p : P) (w : W) := (∃ j, R.input p j = w) ∨ ∃ k, R.output p k = w

def Block.Covers (B : Block C R.q) (p : P) := ∀ w, R.On p w → w ∈ B.wires

/-- Orientation convention: the output multiplier goes in the numerator. -/
def Table.weight (s : W → Kˣ) (p : P) (k j : Fin 2) : Kˣ := R.raw p k j * s (R.output p k) / s (R.input p j)

theorem Table.rescaled (s : W → Kˣ) (p : P) (k : Fin 2) :
    (s (R.output p k) : K) • R.q (R.output p k) =
      ∑ j, (R.weight s p k j : K) • ((s (R.input p j) : K) • R.q (R.input p j)) := by
  rw [R.relation,smul_sum]; apply sum_congr rfl; intro j _
  rw [smul_smul,smul_smul]; congr 1; simp only [Table.weight,Units.val_div_eq_div_val,Units.val_mul]; field_simp

private def interpolate (x : Fin 2 → Vec m K) (y : Vec m K) : Fin 2 → K :=
  if h : ∃ a : Fin 2 → K, y = ∑ j, a j • x j then h.choose else 0

private theorem interpolate_unique {x : Fin 2 → Vec m K} {y : Vec m K} {a : Fin 2 → K}
    (ind : LinearIndependent K x) (h : y = ∑ j, a j • x j) : interpolate x y = a := by
  have ex : ∃ f : Fin 2 → K, y = ∑ j, f j • x j := ⟨a,h⟩
  rw [interpolate,dif_pos ex]; exact funext (Fintype.linearIndependent_iffₛ.mp ind _ _ (ex.choose_spec.symm.trans h))

/-- Computed purely from template triples (with ordered input pair). -/
def literals (C : Catalogue τ I K m) : Finset K :=
  C.menu.biUnion fun t => univ.biUnion fun i : Fin 2 → C.slots t => (C.slots t).biUnion fun k =>
    univ.image (interpolate (fun j => C.col t (i j)) (C.col t k))

/-- Any genuinely interpolated ordered triple contributes its actual two
coefficients to the catalogue menu, irrespective of the eventual chart. -/
theorem literal_mem (C : Catalogue τ I K m) {t : τ} (ht : t ∈ C.menu) {i : Fin 2 → I}
    (hi : ∀ j, i j ∈ C.slots t) {k : I} (hk : k ∈ C.slots t) {a : Fin 2 → K}
    (ind : LinearIndependent K (C.col t ∘ i)) (rel : C.col t k = ∑ j, a j • C.col t (i j)) (j : Fin 2) :
    a j ∈ literals C :=
  mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨fun j => ⟨i j,hi j⟩,mem_univ _,mem_biUnion.mpr
    ⟨k,hk,mem_image.mpr ⟨j,mem_univ _,congrFun (interpolate_unique ind rel) j⟩⟩⟩⟩

variable {R} (B : Block C R.q)

abbrev Block.x (w : W) := C.col B.key (B.slot w)

/-- Convert the raw coefficients into template coordinates, preserving signs. -/
theorem Block.literal {p : P} (cover : B.Covers R p) (k j : Fin 2) :
    (R.weight (fun w => (B.scale w)⁻¹) p k j : K) ∈ literals C := by
  let x := B.x ∘ R.input p
  let a (i : Fin 2) := (R.weight (fun w => (B.scale w)⁻¹) p k i : K)
  have hi (i : Fin 2) := cover _ (Or.inl ⟨i,rfl⟩)
  have hk := cover _ (Or.inr ⟨k,rfl⟩)
  have pulled (w) (hw : w ∈ B.wires) : ((B.scale w)⁻¹ : Kˣ).val • R.q w = (B.matrix : Mat m K).mulVec (B.x w) := by
    rw [B.placed w hw,Units.val_inv_eq_inv_val,inv_smul_smul₀ (B.scale w).ne_zero]
  have ind : LinearIndependent K x := by
    apply LinearIndependent.of_comp (B.matrix : Mat m K).mulVecLin
    have e : (B.matrix : Mat m K).mulVecLin ∘ x = fun i => ((B.scale (R.input p i))⁻¹ : Kˣ) • R.q (R.input p i) :=
      funext fun i => (pulled _ (hi i)).symm
    rw [e]; exact (R.independent p).units_smul _
  have rel : B.x (R.output p k) = ∑ i, a i • x i := by
    apply Matrix.mulVec_injective_of_isUnit B.matrix.isUnit
    rw [Matrix.mulVec_sum,← pulled _ hk,R.rescaled (fun w => (B.scale w)⁻¹) p k]; apply sum_congr rfl; intro i _
    rw [Matrix.mulVec_smul, pulled _ (hi i)]; rfl
  exact literal_mem C B.key.property (fun i => B.maps (hi i)) (B.maps hk) ind rel j

variable [NumberField K]

/-- The one exceptional set, before any crop or any second pass. -/
def badPrimes (C : Catalogue τ I K m) : Finset (Prime K) := classExceptions K ∪ (C.with_coefficients (literals C)).choose

theorem exceptions_sub (C : Catalogue τ I K m) : C.exceptions ⊆ badPrimes C :=
  (C.with_coefficients (literals C)).choose_spec.1.trans subset_union_right

theorem literal_unit {a : K} (ha : a ∈ literals C) (nz : a ≠ 0) {p : Prime K} (hp : p ∉ badPrimes C) : p.valuation K a = 1 :=
  (C.with_coefficients (literals C)).choose_spec.2 _ (fun h => hp (mem_union_right _ h)) _ ha nz

theorem Table.has_primitives (C : Catalogue τ I K m) (R : Table K W P m) :
    ∃ s : W → Kˣ, ∀ w, ∀ p ∉ badPrimes C, PrimitiveAt (p.valuation K) ((s w : K) • R.q w) := by
  choose s hs using fun w => primitive_section K _ (R.nz w)
  exact ⟨s,fun w p hp => hs w p (fun h => hp (mem_union_left _ h))⟩

omit [NumberField K] in
theorem PrimitiveAt.survives {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
    {x : Vec m K} (prim : PrimitiveAt v x) : reduce v ∘ x ≠ 0 := by
  obtain ⟨j,hj⟩ := prim.2
  exact Function.ne_iff.mpr ⟨j,red_ne_zero v (by rw [coe_liftInt v (prim.1 j)]; exact hj)⟩

/-- Lattice-class equality gives the `S`-unit comparison on *every* row
of a matched block. One reference multiplier `s w` per whole wire. -/
theorem Block.unit_weight_off {S : Finset (Prime K)} (larger : badPrimes C ⊆ S) {s : W → Kˣ}
    (prim : ∀ w, ∀ p ∉ S, PrimitiveAt (p.valuation K) ((s w : K) • R.q w))
    (matched : ∀ p ∉ S, Match (p.valuation K) (B.matrix : Mat m K))
    {r : P} (cover : B.Covers R r) (k j : Fin 2) : R.weight s r k j ∈ (S : Set (Prime K)).unit K := by
  intro p hp
  have clean_prime : p ∉ badPrimes C := fun h => hp (larger h)
  let v := p.valuation K
  have clean := C.clean_off (fun h => clean_prime (exceptions_sub C h)) B.key.property
  let X (w : B.wires) := liftInt v ∘ B.x w
  let q' (w : W) := (s w : K) • R.q w
  let Y (w : B.wires) := liftInt v ∘ q' w
  let d (w : B.wires) := (s w * B.scale w : Kˣ).val
  have incX (w : B.wires) : inc v ∘ X w = B.x w := funext fun l => coe_liftInt v (clean.integral (B.maps w.property) l)
  have incY (w : B.wires) : inc v ∘ Y w = q' w := funext fun l => coe_liftInt v ((prim w p hp).1 l)
  have nzX (w : B.wires) : B.x w ≠ 0 := by
    intro e; apply R.nz w; rw [B.placed w w.property]; change (B.scale w : K) • (B.matrix : Mat m K).mulVec (B.x w) = 0
    rw [e,mulVec_zero,smul_zero]
  let o : B.wires := ⟨R.output r k, cover _ (Or.inr ⟨k,rfl⟩)⟩
  let i : B.wires := ⟨R.input r j, cover _ (Or.inl ⟨j,rfl⟩)⟩
  have ratio := (matched p hp).unit_ratios X Y d (fun w => clean.primitive (B.maps w.property) (nzX w))
    (fun w => (prim w p hp).survives) (fun w => by rw [incX,incY]; dsimp only [q']; rw [B.placed w w.property,smul_smul]; rfl) o i
  let a := R.weight (fun w => (B.scale w)⁻¹) r k j
  have eqn : (R.weight s r k j : K) = (a:K) * (d o / d i) := by
    simp only [a,Table.weight,d,Units.val_mul,Units.val_inv_eq_inv_val,Units.val_div_eq_div_val,o,i]; field_simp
  rw [eqn,map_mul,literal_unit (B.literal cover k j) a.ne_zero clean_prime,ratio,one_mul]

/-- Specialization to the canonical exceptional set. -/
theorem Block.unit_weight {s : W → Kˣ} (prim : ∀ w, ∀ p ∉ badPrimes C, PrimitiveAt (p.valuation K) ((s w : K) • R.q w))
    (matched : ∀ p ∉ badPrimes C, Match (p.valuation K) (B.matrix : Mat m K))
    {r : P} (cover : B.Covers R r) (k j : Fin 2) : R.weight s r k j ∈ (badPrimes C : Set (Prime K)).unit K :=
  B.unit_weight_off (Finset.Subset.refl _) prim matched cover k j

end
end E101.Weld.Arithmetic
