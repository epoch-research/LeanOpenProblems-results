import Submission.E101.Additive.Sampler

/-! # Passing private names through the physical sampler

An adapter for four finite name types. The input pencil test is on the
original assigned name pairs. Witness keys off the assigned set are never
read. The core sampler simply uses the private vectors as names.
-/
noncomputable section
open Finset Matrix
open scoped Classical
namespace E101.Terminal.Sampler

structure Names (A B C D : Type*) [Fintype A] [Fintype B] [Fintype C] [Fintype D] (t : ℝ) (k n : ℕ) where
  a : A → Col
  b : B → Col
  c : C → Col
  d : D → Col
  sumKey : A × B → C
  mixKey : A × B → D
  pairs : Finset (A × B)
  size : Fintype.card A ≤ n ∧ Fintype.card B ≤ n ∧ Fintype.card C ≤ n ∧ Fintype.card D ≤ n
  mass : n*n ≤ k*pairs.card
  laws : ∀ p ∈ pairs, c (sumKey p) = a p.1+b p.2 ∧ d (mixKey p) = a p.1+t • b p.2
  two : ∀ p ∈ pairs, LinearIndependent ℝ ![a p.1,b p.2]
  distinct : (pairs : Set (A × B)).InjOn fun p => pencil (a p.1,b p.2)

namespace Names
variable {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {t : ℝ} {k n : ℕ} (N : Names A B C D t k n)

def table : Table Col t k n where
  A := univ.image N.a
  B := univ.image N.b
  C := univ.image N.c
  D := univ.image N.d
  sizeA := card_image_le.trans (by simpa using N.size.1)
  sizeB := card_image_le.trans (by simpa using N.size.2.1)
  sizeC := card_image_le.trans (by simpa using N.size.2.2.1)
  sizeD := card_image_le.trans (by simpa using N.size.2.2.2)
  cells := N.pairs.image (Prod.map N.a N.b)
  banks := by rintro _ h; obtain ⟨p,_,rfl⟩ := mem_image.mp h
              exact mk_mem_product (mem_image_of_mem _ (mem_univ _)) (mem_image_of_mem _ (mem_univ _))
  laws := by rintro _ h; obtain ⟨p,hp,rfl⟩ := mem_image.mp h
             exact ⟨mem_image.mpr ⟨_,mem_univ _,(N.laws p hp).1⟩,mem_image.mpr ⟨_,mem_univ _,(N.laws p hp).2⟩⟩
  mass := by
    rw [card_image_of_injOn (f := Prod.map N.a N.b) (fun x hx y hy e => N.distinct hx hy (congrArg pencil e))]; exact N.mass

theorem pencils : TruePencils N.table where
  rank_two := by intro w h; obtain ⟨p,hp,rfl⟩ := mem_image.mp h; exact N.two p hp
  distinct := by
    intro v h w h' e
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h; obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact congrArg (Prod.map N.a N.b) (N.distinct hp hq e)

/-- Recover the original named witnesses, not just an unassigned sumset hit.
Distinct rays within an output bank imply injective private representatives,
so these equations also identify its key uniquely at any repeated level. -/
theorem named_cell {S : Finset ℝ} {s u g : Col} (F : Frame s u g) {i j : ℝ}
    (h : (i,j) ∈ patch N.table S s u g) :
    ∃ p ∈ N.pairs, N.a p.1 = F.toPhysical ![1,0,i] ∧ N.b p.2 = F.toPhysical ![0,1,j] ∧
      N.c (N.sumKey p) = F.toPhysical ![1,1,i+j] ∧ N.d (N.mixKey p) = F.toPhysical ![1,t,i+t*j] := by
  obtain ⟨row,hc,_,hd,_⟩ := F.rows h
  obtain ⟨p,hp,e⟩ := mem_image.mp row
  obtain ⟨ha,hb⟩ := Prod.mk.inj e
  change N.a p.1 = _ at ha; change N.b p.2 = _ at hb
  exact ⟨p,hp,ha,hb,(N.laws p hp).1.trans (hc ▸ congrArg₂ (·+·) ha hb),
    (N.laws p hp).2.trans (hd ▸ congrArg₂ (fun x y : Col => x+t • y) ha hb)⟩

end Names
end E101.Terminal.Sampler
