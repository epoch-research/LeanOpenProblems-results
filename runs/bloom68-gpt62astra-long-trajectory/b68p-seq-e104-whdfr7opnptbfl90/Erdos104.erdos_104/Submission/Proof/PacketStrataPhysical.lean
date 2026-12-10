import Submission.Proof.PacketStrataRank
import Submission.Proof.ThreeCarriersCount
import Submission.Proof.PacketBlockSync

/-! # Measured tuple/tuple/decoration states and their physical exits
The centers are lift slots, never additional independent vertex clocks.
Every degree and distinctness assertion is about the nominated physical
marks. Equality of labels in different rows is unrestricted. -/
namespace PacketStrata.Physical
noncomputable section
open Finset Audit104 MesoPack
open scoped Classical
variable {k : ℕ}
abbrev Slot (k : ℕ) := (Fin 3 × Fin k × Fin 2) ⊕ Fin 2
abbrev Row (k : ℕ) := Slot k → ℝ
abbrev IX (a : Role) (jq : Fin k × Fin 2) : Slot k := Sum.inl (a,jq)

def pinIx (a : Role) (j : Fin k) (q : Fin 2) : Slot k := ![IX 0 (j,q),IX 1 (j,q),Sum.inr q] a
def hubIx (j : Fin k) (q : Fin 2) : Slot k := IX 2 (j,q)
def full (k : ℕ) : Profile (Slot k) := ![univ.image (IX 0),univ.image (IX 1),univ.image Sum.inr]

def atPoint (w : Row k) (i : Fin 2 → Slot k) : ℂ := ⟨w (i 0),w (i 1)⟩
def pin (w : Row k) (a : Role) (j : Fin k) := atPoint w (pinIx a j)
def hub (w : Row k) (j : Fin k) := atPoint w (hubIx j)

theorem in_full (a : Role) (j : Fin k) (q : Fin 2) : pinIx a j q ∈ full k a := by
  fin_cases a <;> exact mem_image_of_mem _ (mem_univ _)

def statePoint (a : Role) (j : Fin k) (x : full k a → ℝ) : ℂ :=
  ⟨x ⟨_,in_full a j 0⟩,x ⟨_,in_full a j 1⟩⟩

theorem dimension : dim (full k) ≤ 4*k+2 := by
  have h (a : Role) : (univ.image (IX (k := k) a)).card ≤ k*2 := by simpa using (card_image_le (s := univ) (f := IX (k := k) a))
  have h' : (univ.image (Sum.inr : Fin 2 → Slot k)).card ≤ 2 := by simpa using (card_image_le (s := univ) (f := (Sum.inr : Fin 2 → Slot k)))
  change (∑ a : Fin 3, (full k a).card) ≤ _; rw [Fin.sum_univ_three]
  change (univ.image (IX (k := k) 0)).card + (univ.image (IX (k := k) 1)).card + (univ.image (Sum.inr : Fin 2 → Slot k)).card ≤ _; have := h 0; have := h 1; omega

def Proper (w : Row k) :=
  (∀ a j, dist (pin w a j) (hub w j)=1) ∧ (∀ j, Function.Injective (fun a ↦ pin w a j)) ∧
  Function.Injective (hub w) ∧ Function.Injective (pin w 0) ∧ Function.Injective (pin w 1)

theorem read_coord (f : Fin 2 → Slot k) (q : Fin 2) : Read (fun w : Row k ↦ coord (atPoint w f) q) := by
  fin_cases q <;> exact Read.var _

private theorem eq_reg (f g : Fin 2 → Slot k) : Regular (fun w : Row k ↦ atPoint w f = atPoint w g) := by
  have e (w : Row k) : atPoint w f = atPoint w g ↔ w (f 0) = w (g 0) ∧ w (f 1) = w (g 1) := Complex.ext_iff
  simp only [e]; exact ((Read.var _).eq (Read.var _)).and ((Read.var _).eq (Read.var _))

private theorem inj_reg {i : Type} [Finite i] (f : i → Fin 2 → Slot k) : Regular (fun w : Row k ↦ Function.Injective (fun j ↦ atPoint w (f j))) := by
  change Regular (fun w ↦ ∀ j t, atPoint w (f j) = atPoint w (f t) → j=t)
  apply Regular.all; intro j; apply Regular.all; intro t
  by_cases e : j=t
  · simpa only [e,imp_true_iff] using (Regular.top (v := Slot k))
  · simpa only [e,imp_false] using (eq_reg (f j) (f t)).not

theorem proper_regular : Regular (Proper (k := k)) := by
  apply Regular.and _ ((Regular.all (fun j ↦ inj_reg (fun a ↦ pinIx a j))).and ((inj_reg hubIx).and ((inj_reg (pinIx 0)).and (inj_reg (pinIx 1)))))
  apply Regular.all; intro a; apply Regular.all; intro j; simp only [dist_one_iff]
  exact ((((Read.var _).sub (Read.var _)).pow 2).add (((Read.var _).sub (Read.var _)).pow 2)).eq Read.one

/-- A constant physical pin, constant center, or constant spoke displacement.
`false` is the center itself; `true` is center minus decoration. -/
abbrev Feature := Role ⊕ Bool
def feature (f : Feature) (w : Row k) (j : Fin k) := match f with
  | .inl a => pin w a j
  | .inr false => hub w j
  | .inr true => hub w j - pin w 2 j

theorem feature_read (f : Feature) (j : Fin k) (q : Fin 2) : Read (fun w : Row k ↦ coord (feature f w j) q) := by
  rcases f with a|(_|_)
  · exact read_coord _ _
  · exact read_coord _ _
  · fin_cases q <;> exact (Read.var _).sub (Read.var _)

/-- Output of the pair-independent classification. No numerical degree bound
is part of this assertion. All three dependent plane readings must occur at
the SAME matching position. In the other exit BOTH coordinates must be algebraic. -/
def Classified (K : IntermediateField ℚ ℝ) (w : Row k) :=
  (∃ j, ∀ a, ¬AlgebraicIndependent K (coord (pin w a j))) ∨
    ∃ j f, ∀ q, IsAlgebraic K (coord (feature f w j) q)

/-- Companion-agent contract (with optional inherited carrier ranks `R`). -/
def Generic (k : ℕ) (R : IntermediateField ℚ ℝ → Row k → Prop) := ∀ {b : Type} [Fintype b]
  (p : b → ℝ) (w : Row k), Proper w → R (Base p) w → IndependentStates (full k) p w → Classified (Base p) w

abbrev Leaf (k : ℕ) (b : Type) := (Fin k × (Role → Code b (Fin 2))) ⊕ (Fin k × Feature × (Fin 2 → Code b Unit))

def Leaf.hit {b} (c : Leaf k b) (p : b → ℝ) (w : Row k) := match c with
  | .inl (j,C) => ∀ a, (C a).Hit p (coord (pin w a j))
  | .inr (j,f,C) => ∀ q, (C q).Hit p (fun _ ↦ coord (feature f w j) q)

theorem leaf_regular {b} (c : Leaf k b) : Regular (fun z : b ⊕ Slot k → ℝ ↦ c.hit (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  rcases c with ⟨j,C⟩|⟨j,f,C⟩
  · apply Regular.all; intro a; apply (C a).regular (p := fun z : b ⊕ Slot k → ℝ ↦ z ∘ Sum.inl) (fun i ↦ Read.var (Sum.inl i)); intro q; fin_cases q <;> exact Read.var _
  · apply Regular.all; intro q; apply (C q).regular (p := fun z : b ⊕ Slot k → ℝ ↦ z ∘ Sum.inl) (fun i ↦ Read.var (Sum.inl i)); intro _
    obtain ⟨e,he⟩ := feature_read f j q
    simpa only [he] using (Read.term (u := fun z : b ⊕ Slot k → ℝ ↦ z ∘ Sum.inr) (fun i ↦ Read.var (Sum.inr (α := b) i)) e)

theorem classified_leaf {b} (p : b → ℝ) (w : Row k) (h : Classified (Base p) w) : ∃ c : Leaf k b, c.hit p w := by
  rcases h with ⟨j,h⟩|⟨j,f,h⟩
  · choose C hc using fun a ↦ Code.of_dependent p _ (h a); exact ⟨.inl (j,C),hc⟩
  · choose C hc using fun q ↦ Code.of_alg (h q); exact ⟨.inr (j,f,C),hc⟩

end
end PacketStrata.Physical
