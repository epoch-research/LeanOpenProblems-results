import Submission.Proof.PacketCurve
import Submission.Proof.MateGate

/-! # The static Seven input on ordinary numerical tables

The three states passed to the rank theorem are the two *physical tuples* and
one physical pivot, not a choice of velocity or of auxiliary plane labels.
A single coefficient prices all tables, including restricted children.
-/
namespace StaticPayoff
noncomputable section
open Finset MesoPack PacketStrata PacketStrata.Physical
open scoped Classical

abbrev k0 := denominator 30

theorem k0_pos : 0 < k0 := denominator_pos _

theorem triple_image (a b c : ℂ) : univ.image (![a,b,c]) = {c,a,b} := by
  ext z; simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · rintro ⟨j,rfl⟩; fin_cases j <;> simp
  · rintro (rfl|rfl|rfl); exact ⟨2,rfl⟩; exact ⟨0,rfl⟩; exact ⟨1,rfl⟩

/-- No simplicity requirement on a family of numerical packets. The two
physical tuple images and the pivot image are what must be small. -/
def NumericalCap (n N : ℕ) := ∀ {I : Type} (S : Finset I) (x y : I → Fin 7 → ℂ) (c : I → ℂ) (h : I → Fin 7 → ℂ),
    (S.image x).card ≤ n → (S.image y).card ≤ n → (S.image c).card ≤ n →
    (∀ i ∈ S, Proper (pack (x i) (y i) (c i) (h i))) → (∀ j, Set.InjOn (fun i ↦ h i j) S) → S.card ≤ N

theorem numerical_cap : ∃ A : ℕ, ∀ n, NumericalCap n ⌊(A:ℝ)*mass 30 n⌋₊ := by
  obtain ⟨A,hA⟩ := numerical_power 0 (unrestricted_of_corner Audit104.PacketCurve.seven_corner)
  exact ⟨A,fun n _ S x y c h hx hy hc ok inj ↦ Nat.le_floor (hA S x y c h n hx hy hc ok inj)⟩

theorem cap_of_numerical {N : ℕ} (T : Table) (cap : NumericalCap T.pins.card N) : MateGate.PacketCap T N := by
  intro E hx hy c h global matchings marked
  let x (i : E) := i.val.1; let y (i : E) := i.val.2
  let v (i : E) (j : Fin 7) := ![x i j,y i j,c i]
  have keys (i : E) (j : Fin 7) : univ.image (v i j) = T.key (h i j) :=
    (triple_image ..).trans (marked i j).2.symm
  have mem (i : E) (j : Fin 7) (a : Fin 3) : v i j a ∈ T.key (h i j) :=
    keys i j ▸ mem_image_of_mem _ (mem_univ a)
  have proper (i : E) : Proper (pack (x i) (y i) (c i) (h i)) := by
    simp only [Proper,pin_pack,hub_pack]
    refine ⟨fun a j ↦ (dist_comm ..).trans (T.dist_of_key (marked i j).1 (mem i j a)),?_,?_,(matchings i).1,(matchings i).2⟩
    · intro j; have eq : (univ.image (v i j)).card = (univ : Finset (Fin 3)).card := by
        rw [keys,T.key_card (marked i j).1,card_univ,Fintype.card_fin]
      simpa only [coe_univ,Set.injOn_univ] using card_image_iff.mp eq
    · intro a b he; exact congrArg Prod.snd (global (a₁ := (i,a)) (a₂ := (i,b)) he)
  have sizes {X : Type} [DecidableEq X] (f : MateGate.Edge → X) :
      (univ.image fun i : E ↦ f i.val) = E.image f := by ext; simp
  have hc : univ.image c ⊆ T.pins := by
    rintro z hz; obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact T.key_mem (marked i 0).1 (mem i 0 2)
  have H := cap univ x y c h ((sizes Prod.fst) ▸ hx) ((sizes Prod.snd) ▸ hy)
    (card_le_card hc) (fun i _ ↦ proper i) (fun j i _ t _ e ↦ congrArg Prod.fst (global (a₁ := (i,j)) (a₂ := (t,j)) e))
  simpa only [card_univ,Fintype.card_coe] using H

/-- Static cap itself, before rounding its real-size envelope into a power. -/
theorem packet_cap : ∃ A : ℕ, ∀ T : Table, MateGate.PacketCap T ⌊(A:ℝ)*mass 30 T.pins.card⌋₊ :=
  ⟨numerical_cap.choose,fun T ↦ cap_of_numerical T (numerical_cap.choose_spec _)⟩

/-- One absolute coefficient shared by physical and decoded-label clients. -/
def packetConstant : ℕ := numerical_cap.choose^k0

theorem numerical_seven (n : ℕ) : ∃ N, NumericalCap n N ∧ N^k0 ≤ packetConstant*n^(2*k0-1) := by
  let A := numerical_cap.choose
  refine ⟨_,numerical_cap.choose_spec n,?_⟩
  have pos : 0 ≤ (A:ℝ)*mass 30 n := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le pos) k0
  rw [mul_pow,mass_pow] at h; exact_mod_cast h

theorem static_seven : MateGate.PacketPower k0 packetConstant := by
  intro T; obtain ⟨N,cap,rate⟩ := numerical_seven T.pins.card; exact ⟨N,cap_of_numerical T cap,rate⟩

/-- Absolute coefficient; no rank, motion, or genericity hypothesis. -/
theorem packet_power : ∃ C : ℕ, MateGate.PacketPower k0 C := ⟨_,static_seven⟩

theorem few_bad : SeedAmplify.FewBad MateGate.menu := MateGate.few_bad k0_pos static_seven

open SeedAmplify in
/-- Full hereditary rational-core statement, at the one fixed numerical menu. -/
theorem rational_core (d : ℝ) (hd : 0 < d) :
    (∀ ε > (0:ℝ), ∃ N : ℕ, ∀ T : Table, N ≤ T.pins.card → Dense T d →
      ((exceptional MateGate.menu T d).card : ℝ) ≤ ε*vol T) ∧
    ∀ r : ℕ, 0 < r → ∃ C ≥ (0:ℝ), ∃ D : ℕ, 2*(r-1) ≤ D ∧ ∀ T : Table, Dense T d →
      let V := T.pins \ exceptional MateGate.menu T d
      ∃ S ⊆ V, (S.card : ℝ) ≤ C*vol T^((r:ℝ)⁻¹) ∧ ∀ p ∈ V,
        Built MateGate.menu (cut T V) S (2*(r-1)) p ∧ Readout S D p :=
  SeedAmplify.rational_core MateGate.menu few_bad d hd

end
end StaticPayoff
