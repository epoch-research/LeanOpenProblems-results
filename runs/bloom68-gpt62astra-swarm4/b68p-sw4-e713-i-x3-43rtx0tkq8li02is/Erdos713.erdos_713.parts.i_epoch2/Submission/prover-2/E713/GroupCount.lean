import Submission.E713.LatinDefs

/-! Elementary predicate-counting lemmas used for matching and finite group rounding. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.RoundCount
noncomputable section
variable {A C : Type*} [Fintype A] [Fintype C]

/-- Unnormalized counting mass, with values in the reals to accommodate real error bounds. -/
def mass (p : A → Prop) : ℝ := ((univ.filter p).card : ℝ)

theorem mono {p q : A → Prop} (h : ∀ a, p a → q a) : mass p ≤ mass q := by
  unfold mass
  exact_mod_cast card_le_card (show univ.filter p ⊆ univ.filter q from
    fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩)

theorem perm (f : Equiv.Perm A) (p : A → Prop) : mass (fun x => p (f x)) = mass p := by
  unfold mass
  congr 1
  exact card_equiv f (by simp)

theorem and_lower (p q : A → Prop) : mass p + mass q - Fintype.card A ≤
    mass (fun x => p x ∧ q x) := by
  classical
  unfold mass
  have heq : @Finset.filter A (fun x => p x ∧ q x) (fun _ => Classical.propDecidable _) univ = univ.filter p ∩ univ.filter q := by
    ext x; simp only [mem_filter, mem_inter, mem_univ, true_and]
  rw [heq, sub_le_iff_le_add]
  exact_mod_cast (show (univ.filter p).card + (univ.filter q).card ≤
    (univ.filter p ∩ univ.filter q).card + Fintype.card A by
      have := card_union_add_card_inter (univ.filter p) (univ.filter q)
      have := card_le_univ (univ.filter p ∪ univ.filter q)
      omega)

theorem exists_of_pos {p : A → Prop} (h : 0 < mass p) : ∃ a, p a := by
  unfold mass at h
  have hh : 0 < (univ.filter p).card := by exact_mod_cast h
  obtain ⟨a, ha⟩ := card_pos.mp hh
  exact ⟨a, (mem_filter.mp ha).2⟩

theorem on_finset {T : Type*} (s : Finset T) (p : T → Prop) :
    mass (fun x : s => p x.val) = (s.filter p).card := by
  unfold mass
  congr 1
  apply card_nbij Subtype.val
  · intro x hx
    exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
  · exact Subtype.val_injective.injOn
  · intro x hx
    obtain ⟨hs,hp⟩ := mem_filter.mp hx
    exact ⟨⟨x,hs⟩, mem_filter.mpr ⟨mem_univ _,hp⟩, rfl⟩

theorem sum_swap (p : A → C → Prop) :
    ∑ a, mass (p a) = ∑ c, mass (fun a => p a c) := by
  simp only [mass, ← sum_boole (R := ℝ)]
  exact sum_comm

theorem le_card_of_inj {p : A → Prop} (f : A → C)
    (h : ∀ a b, p a → p b → f a = f b → a = b) : mass p ≤ Fintype.card C := by
  unfold mass
  exact_mod_cast (show (univ.filter p).card ≤ (univ : Finset C).card from
    card_le_card_of_injOn f (fun _ _ => mem_univ _) (fun a ha b hb =>
      h a b (mem_filter.mp ha).2 (mem_filter.mp hb).2))

theorem card_le_of_inj {p : A → Prop} (f : C → A) (hf : Function.Injective f)
    (h : ∀ c, p (f c)) : (Fintype.card C : ℝ) ≤ mass p := by
  unfold mass
  exact_mod_cast (show (univ : Finset C).card ≤ (univ.filter p).card from
    card_le_card_of_injOn f (fun c _ => mem_filter.mpr ⟨mem_univ _,h c⟩) hf.injOn)

/-- `Large ε p` means `p` holds outside a fraction at most `ε`. -/
def Large (ε : ℝ) (p : A → Prop) : Prop := (1-ε) * Fintype.card A ≤ mass p

theorem Large.conj {ε δ : ℝ} {p q : A → Prop} (hp : Large ε p) (hq : Large δ q) :
    Large (ε+δ) (fun a => p a ∧ q a) := by
  unfold Large at *
  linarith only [hp, hq, and_lower p q]

theorem Large.precomp {ε : ℝ} {p : A → Prop} (hp : Large ε p) (f : Equiv.Perm A) :
    Large ε (fun a => p (f a)) := by simpa [Large, perm] using hp

theorem Large.imp {ε : ℝ} {p q : A → Prop} (hp : Large ε p) (h : ∀ a, p a → q a) :
    Large ε q := hp.trans (mono h)

theorem Large.exists_mem [Nonempty A] {ε : ℝ} {p : A → Prop} (hp : Large ε p) (hε : ε < 1) :
    ∃ a, p a := exists_of_pos ((mul_pos (sub_pos.mpr hε) (by exact_mod_cast Fintype.card_pos)).trans_le hp)

end
end E713.Latin.RoundCount
