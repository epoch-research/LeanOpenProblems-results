import Submission.Upper.Anchored.CleanCount

/-! # Finite role-colouring without probability axioms -/

open SimpleGraph Finset
open Classical
set_option backward.isDefEq.respectTransparency false

namespace Erdos571Proof.Anchored
open Paths

/-- Finite averaging for an arbitrary fixed role pattern on an injectively
indexed family. Overwrite the roles, storing the old colours; this gives an
injection proving the required double count. -/
theorem exists_role_coloring {A I W C : Type*} [Fintype I] [Fintype W]
    [Fintype C] [Nonempty C] (P : Finset A) (vertex : A → I → W)
    (hinj : ∀ a ∈ P, Function.Injective (vertex a)) (role : I → C) :
    ∃ φ : W → C, P.card ≤ Fintype.card C ^ Fintype.card I *
      (P.filter fun a => ∀ i, φ (vertex a i) = role i).card := by
  let R : (W → C) → Finset A := fun φ => P.filter fun a => ∀ i, φ (vertex a i) = role i
  let overwrite (a : P) (φ : W → C) := Function.extend (vertex a.val) role φ
  have hover (a : P) (φ : W → C) (i : I) : overwrite a φ (vertex a.val i) = role i :=
    (hinj a.val a.property).extend_apply role φ i
  let f : P × (W → C) → (Σ φ : W → C, R φ) × (I → C) := fun aφ =>
    (⟨overwrite aφ.1 aφ.2, ⟨aφ.1.val, Finset.mem_filter.mpr ⟨aφ.1.property, hover aφ.1 aφ.2⟩⟩⟩,
      aφ.2 ∘ vertex aφ.1.val)
  have hf : Function.Injective f := by
    rintro ⟨a, φ⟩ ⟨b, ψ⟩ heq
    have hab : a = b := Subtype.ext (congrArg (fun s : (Σ φ : W → C, R φ) × (I → C) => s.1.2.val) heq)
    subst b
    have hov : overwrite a φ = overwrite a ψ :=
      congrArg (fun s : (Σ φ : W → C, R φ) × (I → C) => s.1.1) heq
    have hrole : φ ∘ vertex a.val = ψ ∘ vertex a.val := congrArg Prod.snd heq
    have hφψ : φ = ψ := by
      funext w
      by_cases hw : ∃ i, vertex a.val i = w
      · obtain ⟨i, rfl⟩ := hw
        exact congrFun hrole i
      · have hh := congrFun hov w
        simpa only [overwrite, Function.extend_apply' _ _ _ hw] using hh
    subst ψ
    rfl
  obtain ⟨φ, hφ, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (W → C))
    (fun φ => (R φ).card) Finset.univ_nonempty
  have hsum : ∑ ψ : W → C, (R ψ).card ≤ Fintype.card (W → C) * (R φ).card := by
    calc
      _ ≤ ∑ _ψ : W → C, (R φ).card := Finset.sum_le_sum fun ψ hψ => hmax ψ hψ
      _ = _ := by simp
  have hcount := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe, Fintype.card_fun] at hcount
  have hall : 0 < Fintype.card C ^ Fintype.card W := by positivity
  refine ⟨φ, ?_⟩
  apply Nat.le_of_mul_le_mul_left (c := Fintype.card C ^ Fintype.card W) _ hall
  have hh := hcount.trans (Nat.mul_le_mul_right (Fintype.card C ^ Fintype.card I) hsum)
  simpa only [Fintype.card_fun, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, R] using hh

/-- A,L,I,...,I,R,A, with both anchors in the same role class. -/
def pathRole (m : ℕ) (i : Fin (m + 3)) : Fin 4 :=
  if i.val = 0 ∨ i.val = m + 2 then 0 else if i.val = 1 then 1 else if i.val = m + 1 then 3 else 2

variable {W : Type*} [Fintype W] {G : SimpleGraph W} {m : ℕ}

def Retained (φ : W → Fin 4) (m : ℕ) (p : Path G (m + 2)) : Prop :=
  ∀ i, φ (p i) = pathRole m i

namespace Retained

variable {φ : W → Fin 4} {p : Path G (m + 2)} (hp : Retained φ m p)
include hp

theorem start : φ p.start = 0 := by simpa [pathRole, Path.start] using hp 0

theorem finish : φ p.finish = 0 := by simpa [pathRole, Path.finish] using hp (Fin.last (m + 2))

theorem left (hm : 1 ≤ m) : φ (p ⟨1, by omega⟩) = 1 := by
  simpa [pathRole, show ¬1 = m + 2 by omega] using hp ⟨1, by omega⟩

theorem right (hm : 1 ≤ m) : φ (p ⟨m + 1, by omega⟩) = 3 := by
  simpa [pathRole, show m + 1 ≠ 0 by omega, show m + 1 ≠ m + 2 by omega,
    show m + 1 ≠ 1 by omega, show m ≠ 0 by omega] using hp ⟨m + 1, by omega⟩

theorem interior (i : Fin (m - 1)) : φ (p ⟨i.val + 2, by omega⟩) = 2 := by
  simpa [pathRole, show i.val + 2 ≠ 0 by omega, show i.val + 2 ≠ m + 2 by omega,
    show i.val + 2 ≠ 1 by omega, show i.val + 2 ≠ m + 1 by omega, show i.val ≠ m by omega] using hp ⟨i.val + 2, by omega⟩

end Retained

/-- Some four-role assignment preserves the fixed expected fraction of every
family of simple long paths. -/
theorem paths_role_coloring (P : Finset (Path G (m + 2))) :
    ∃ φ : W → Fin 4, P.card ≤ 4 ^ (m + 3) * (P.filter (Retained φ m)).card := by
  obtain ⟨φ, hφ⟩ := exists_role_coloring P (fun p => p.vertex) (fun p _ => p.injective) (pathRole m)
  refine ⟨φ, ?_⟩
  convert hφ using 1 <;> simp only [Fintype.card_fin, Retained] <;> congr!

end Erdos571Proof.Anchored
