import Submission.Local4Orbit

/-! # A small incidence census for the rank-three and rank-four layers

Starting at the empty face, extend by one unused label. At each footprint only the
at most nineteen one-label extensions of a representative need to be classified.
Every child at level `r+1` has exactly `r+1` distinct marked parents.
-/
namespace Erdos1020.Local4
open Finset
abbrev Invariant (f : Edge → ℚ) := ∀ g : G, ∀ e, f (move g e) = f e

def grow (f : Edge → ℚ) (e : Edge) : ℚ := ∑ v ∈ eᶜ, f (insert v e)

theorem grow_inv {f} (hf : Invariant f) : Invariant (grow f) := by
  intro g e
  apply Finset.sum_equiv (vert g).symm
  · intro v; simp [move,mem_map_equiv]
  · intro v _; obtain ⟨v,rfl⟩ := (vert g).surjective v
    simpa [move,map_insert] using hf g (insert v e)

theorem grow_mass (r : ℕ) (f : Edge → ℚ) :
    ∑ e ∈ layer r, grow f e = (r + 1 : ℚ) * ∑ e ∈ layer (r+1), f e := by
  change ∑ e ∈ layer r, ∑ x ∈ eᶜ, f (insert x e) = _
  calc
    _ = ∑ b ∈ layer (r+1), ∑ _v ∈ b, f b := by
      rw [sum_sigma',sum_sigma']
      apply sum_nbij' (fun ⟨e,v⟩ ↦ ⟨insert v e,v⟩) (fun ⟨b,v⟩ ↦ ⟨b.erase v,v⟩)
      · rintro ⟨e,v⟩ h; obtain ⟨he,hv⟩ := mem_sigma.mp h
        simp only [mem_powersetCard_univ] at he; simp only [mem_compl] at hv
        simp [hv,he]
      · rintro ⟨b,v⟩ h; obtain ⟨hb,hv⟩ := mem_sigma.mp h
        simp only [mem_powersetCard_univ] at hb; simp [card_erase_of_mem hv,hb]
      · rintro ⟨e,v⟩ h; have hv := mem_compl.mp (mem_sigma.mp h).2; simp [hv]
      · rintro ⟨b,v⟩ h; have hv := (mem_sigma.mp h).2; simp [hv]
      · intros; rfl
    _ = _ := by
      rw [mul_sum]; apply sum_congr rfl; intro b hb
      simp [(mem_powersetCard_univ.mp hb)]

abbrev Book := List (ℕ × Edge)
def evalBook (b : Book) (f : Edge → ℚ) := (b.map fun t ↦ (t.1 : ℚ) * f t.2).sum
@[simp] theorem evalBook_nil (f : Edge → ℚ) : evalBook [] f = 0 := rfl
@[simp] theorem evalBook_cons (a : ℕ × Edge) (b : Book) (f : Edge → ℚ) :
    evalBook (a::b) f = a.1 * f a.2 + evalBook b f := by simp [evalBook]

def bookKeys (b : Book) : Multiset Key :=
  (b.map (fun t ↦ Multiset.replicate t.1 (key t.2))).sum
private theorem bookKeys_eval (b : Book) (F : Key → ℚ) :
    ((bookKeys b).map F).sum = evalBook b (F ∘ key) := by
  induction b with
  | nil => simp [bookKeys]
  | cons t b ih => simp [bookKeys,Multiset.map_add,← ih,nsmul_eq_mul]

theorem grow_row {f : Edge → ℚ} (hf : Invariant f) (e : Edge) (b : Book)
    (hc : eᶜ.val.map (fun v ↦ key (insert v e)) = bookKeys b) : grow f e = evalBook b f := by
  have hfactor : f.FactorsThrough key := by
    intro u v h; obtain ⟨g,rfl⟩ := transport h; exact (hf g u).symm
  obtain ⟨F,rfl⟩ := (Function.factorsThrough_iff f).mp hfactor
  rw [← bookKeys_eval,← hc,Multiset.map_map]; rfl

end Erdos1020.Local4
