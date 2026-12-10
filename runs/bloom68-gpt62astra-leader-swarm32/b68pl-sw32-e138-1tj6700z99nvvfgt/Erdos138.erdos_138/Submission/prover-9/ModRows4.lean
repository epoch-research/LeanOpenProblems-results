import Submission.QuadraticSamples
import Submission.SparseLocal25

/-! # Simultaneously sparse-good tables on modular quadratic profiles -/

namespace Erdos138.Q
open Finset

theorem exists_good_mod_rows_of (q k J H L : ℕ) [Fact q.Prime]
    (hsp : ∀ fam : Finset (Finset (ZMod q)), 4 * fam.card ≤ 2^L →
      (∀ S ∈ fam, 4*H*L ≤ S.card) → ∃ good : Finset (ZMod q → Fin H),
      H^(Fintype.card (ZMod q)) ≤ 2*good.card ∧ ∀ g ∈ good, ∀ S ∈ fam,
        ∀ v : Fin H, v.val < 2 → S.card ≤ 8*H*(S.filter (g · = v)).card)
    (hkp : k < q) (hJL : 8*H*L ≤ J) (hcount : 4*((k+1)*q^3) ≤ 2^L) :
    ∃ good : Finset (ZMod q → Fin H), H^q ≤ 2*good.card ∧
      ∀ g ∈ good, ∀ j : ℕ, J ≤ j → j ≤ k → ∀ A B C : ZMod q, C ≠ 0 →
      ∀ v : Fin H, v.val < 2 → j ≤ 16*H*(Finset.univ.filter (fun i : Fin j ↦
          g (A + B*(i.val : ZMod q) + C*(i.val : ZMod q)^2) = v)).card := by
  classical
  let f (j : ℕ) (A B C : ZMod q) (i : Fin j) := A + B*(i.val : ZMod q) + C*(i.val : ZMod q)^2
  let image (j : ℕ) (A B C : ZMod q) := Finset.univ.image (f j A B C)
  have hsize (j : ℕ) (hjk : j ≤ k) (A B C : ZMod q) (hC : C ≠ 0) :
      j ≤ 2*(image j A B C).card := by
    simpa [image,f] using Quantized.card_le_two_mul_quadImage (ι:=Fin j) Finset.univ
      (Quantized.fin_cast_zmod_injective (hjk.trans hkp.le)).injOn A B C hC
  let allForms := Finset.univ (α:= Fin (k+1) × ZMod q × ZMod q × ZMod q)
  let forms := allForms.filter (fun t ↦ J ≤ t.1.val ∧ t.2.2.2 ≠ 0)
  let fam := forms.image (fun t ↦ image t.1.val t.2.1 t.2.2.1 t.2.2.2)
  have famcard : fam.card ≤ (k+1)*q^3 := calc
    _ ≤ forms.card := Finset.card_image_le
    _ ≤ allForms.card := Finset.card_filter_le ..
    _ = _ := by simp [allForms, ZMod.card, pow_succ, mul_assoc]
  have hfamsize (S : Finset (ZMod q)) (hS : S ∈ fam) : 4*H*L ≤ S.card := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hj, hC⟩ := (Finset.mem_filter.mp ht).2
    have hB := hsize t.1.val (by omega) t.2.1 t.2.2.1 t.2.2.2 hC
    have hh : 2*(4*H*L) = 8*H*L := by ring
    omega
  obtain ⟨good,hg₁,hg₂⟩ := hsp fam ((Nat.mul_le_mul_left _ famcard).trans hcount) hfamsize
  refine ⟨good, by simpa only [ZMod.card] using hg₁, ?_⟩
  intro g hg j hj hjk A B C hC v hv
  have hmem : image j A B C ∈ fam := Finset.mem_image.mpr
    ⟨(⟨j,Nat.lt_succ_of_le hjk⟩,A,B,C), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,hC⟩,rfl⟩
  let z := f j A B C
  have hfil : (image j A B C).filter (g · = v) = (Finset.univ.filter (fun i : Fin j ↦ g (z i) = v)).image z := by
    ext y; simp [image,z]
    constructor
    · rintro ⟨⟨t, rfl⟩, hg⟩; exact ⟨t, hg, rfl⟩
    · rintro ⟨t, hg, rfl⟩; exact ⟨⟨t,rfl⟩,hg⟩
  have hres := hg₂ g hg _ hmem v hv
  rw [hfil] at hres
  exact (hsize j hjk A B C hC).trans <| calc
    _ ≤ 2 * (8*H*((Finset.univ.filter (fun i : Fin j ↦ g (z i) = v)).image z).card) := Nat.mul_le_mul_left 2 hres
    _ ≤ 2 * (8*H*(Finset.univ.filter (fun i : Fin j ↦ g (z i) = v)).card) := by gcongr; exact Finset.card_image_le
    _ = _ := by change _ = 16*H*(Finset.univ.filter (fun i : Fin j ↦ g (z i) = v)).card; ring

/-- There are enough locally balanced sparse tables to sample from one in each
modular row. In particular any quadratic with nonzero leading coefficient has
at least `j/(16*H)` witnesses of color code zero and of color code one. -/
theorem exists_good_mod_rows (q k J H L : ℕ) [Fact q.Prime]
    (hH : 2 ≤ H) (hL : 0 < L) (hkp : k < q) (hJL : 8*H*L ≤ J)
    (hcount : 4*((k+1)*q^3) ≤ 2^L) :
    ∃ good : Finset (ZMod q → Fin H), H^q ≤ 2*good.card ∧
      ∀ g ∈ good, ∀ j : ℕ, J ≤ j → j ≤ k → ∀ A B C : ZMod q, C ≠ 0 →
      ∀ v : Fin H, v.val < 2 → j ≤ 16*H*(Finset.univ.filter (fun i : Fin j ↦
          g (A + B*(i.val : ZMod q) + C*(i.val : ZMod q)^2) = v)).card :=
  exists_good_mod_rows_of q k J H L (SparseLocal25.exists_good hH hL) hkp hJL hcount

end Erdos138.Q
