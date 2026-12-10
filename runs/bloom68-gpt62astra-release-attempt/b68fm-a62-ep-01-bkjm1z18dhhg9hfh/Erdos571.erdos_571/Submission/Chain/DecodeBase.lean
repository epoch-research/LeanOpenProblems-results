import Submission.Chain.Geometry
import Submission.Chain.LongLight

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Basic finite counting tools for the residual (no ample subcopy) argument.
A blocker lives in the **host**, while its possible hit positions live in the form. -/
namespace SC.Decode
open Finset TreeCount
open scoped Classical
noncomputable section

/-- Keep precisely the listed coordinates, so restrictions to subforms are canonical. -/
def restrict (S : Finset ℕ) (f : Lab) : Lab := fun x ↦ if x ∈ S then f x else 0

@[simp] theorem restrict_at {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) (f : Lab) :
    restrict S f x = f x := if_pos hx

lemma restrict_mem_maps {S A : Finset ℕ} {f : Lab} (h : ∀ x ∈ S, f x ∈ A) :
    restrict S f ∈ maps S A := by
  let g (x : S) : A := ⟨f x, h _ x.property⟩
  exact mem_image.mpr ⟨g, mem_univ _, by funext x; by_cases hx : x∈S <;> simp [restrict,hx,g]⟩

lemma maps_card_le (S A : Finset ℕ) : (maps S A).card ≤ A.card ^ S.card := by
  exact card_image_le.trans (by simp)

lemma fits_congr {P : Form} {H o f g} (v : P.Valid) (h : ∀ x∈P.verts, f x=g x)
    (fit : P.Fits H o f) : P.Fits H o g := by
  refine ⟨?_,fun x hx ↦ h x hx ▸ fit.2.1 x hx,?_⟩
  · intro x hx y hy eq; exact fit.1 hx hy ((h _ hx).trans (eq.trans (h _ hy).symm))
  · intro e he; obtain ⟨hx,hy,_⟩ := v.2 e he; simpa only [← h _ hx, ← h _ hy] using fit.2.2 e he

lemma restrict_row {P : Form} {H o f} (v : P.Valid) (fit : P.Fits H o f) :
    restrict P.verts f ∈ rows P H o := by
  exact mem_filter.mpr ⟨restrict_mem_maps fun x hx ↦ (fit.2.1 x hx).1,
    fits_congr v (fun _ hx ↦ (restrict_at hx _).symm) fit⟩

/-- Amplitude only sees named roots; no canonicity required. -/
lemma ample_congr {P : Form} {H o M f g} (h : rootEq P f g) :
    Ample P H o M f ↔ Ample P H o M g := by
  constructor <;> rintro ⟨F,hF,e⟩
  · exact ⟨F,hF,fun i x hx ↦ (h x hx).symm.trans (e i x hx)⟩
  · exact ⟨F,hF,fun i x hx ↦ (h x hx).trans (e i x hx)⟩

lemma ample_down {P : Form} {H o M m f} (hm : m≤M) (h : Ample P H o M f) :
    Ample P H o m f := by
  obtain ⟨F,⟨hf,hd⟩,he⟩ := h
  exact ⟨F ∘ Fin.castLE hm, ⟨fun i ↦ hf _, fun i j hn ↦ hd _ _ (fun e ↦ hn (Fin.ext (congrArg (Fin.val : Fin M → ℕ) e)))⟩,
    fun i ↦ he _⟩

/-- All members of a family agree at this one role. -/
def Fixed (F : Finset Lab) (x : ℕ) : Prop := ∀ f∈F, ∀ g∈F, f x=g x

theorem Fixed.mono {F E : Finset Lab} {x} (h : Fixed F x) (sub : E⊆F) : Fixed E x :=
  fun f hf g hg ↦ h f (sub hf) g (sub hg)

def labels (F : Finset Lab) (x : ℕ) : Finset ℕ := F.image fun f ↦ f x

lemma fixed_card {F x} (h : Fixed F x) : (labels F x).card ≤ 1 := by
  rw [card_le_one]; intro a ha b hb
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha; obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  exact h f hf g hg

abbrev slice (F : Finset Lab) (x y : ℕ) := F.filter fun f ↦ f x=y

lemma slice_fixed (F : Finset Lab) (x y : ℕ) : Fixed (slice F x y) x :=
  fun _ hf _ hg ↦ (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm

/-- An image bound suffices even if the pieces overlap. -/
lemma labels_cover {α : Type*} (I : Finset α) (family : α → Finset Lab) {F : Finset Lab} {z B : ℕ}
    (cover : ∀ f∈F, ∃ i∈I, f∈family i) (cap : ∀ i∈I, (labels (family i) z).card ≤ B) :
    (labels F z).card ≤ I.card*B := by
  apply (card_le_card (t:=I.biUnion (fun i ↦ labels (family i) z)) ?_).trans (Long.union_bound I _ cap)
  intro y hy; obtain ⟨f,hf,rfl⟩ := mem_image.mp hy; obtain ⟨i,hi,h⟩ := cover f hf
  exact mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ h⟩

lemma labels_slice {F : Finset Lab} {x z A B : ℕ} (keys : (labels F x).card ≤ A)
    (cap : ∀ y, (labels (slice F x y) z).card ≤ B) : (labels F z).card ≤ A*B :=
  (labels_cover (labels F x) (slice F x) (fun f hf ↦ ⟨f x,mem_image_of_mem _ hf,mem_filter.mpr ⟨hf,rfl⟩⟩)
    (fun y _ ↦ cap y)).trans (Nat.mul_le_mul_right B keys)

/-- A fixed-root, nonample family has a hitting set of at most `M*|inner|`
labels, independent of its size. The family need not be canonical on `P`. -/
theorem blocker {P : Form} {H : Host} {o M} {F : Finset Lab}
    (fit : ∀ f∈F, P.Fits H o f) (roots : ∀ x∈P.roots, Fixed F x)
    (nonample : ∀ f∈F, ¬ Ample P H o M f) :
    ∃ U : Finset ℕ, U.card ≤ M*P.inner.card ∧ ∀ f∈F, ∃ x∈P.inner, f x∈U := by
  by_cases ne : F.Nonempty
  case neg => exact ⟨∅,by simp,fun f hf ↦ (ne ⟨f,hf⟩).elim⟩
  by_contra! avoid
  obtain ⟨g,hg⟩ := ne
  obtain ⟨A,hA,disj⟩ := Long.choose_apart (ι:=Fin M) (fun f : Lab ↦ P.inner.image f)
    (fun _ f ↦ f∈F) (c:=P.inner.card) (by
      intro _ Q hQ; obtain ⟨f,hf,hm⟩ := avoid Q (by simpa using hQ)
      refine ⟨f,hf,card_image_le,disjoint_left.mpr ?_⟩
      rintro y hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy; exact hm x hx)
  exact nonample g hg ⟨A,⟨fun i ↦ fit _ (hA i),fun i j hij ↦
    ⟨fun x hx ↦ roots x hx _ (hA i) _ (hA j), fun x hx y hy eq ↦ disjoint_left.mp (disj i j hij)
      (mem_image_of_mem _ hx) (eq ▸ mem_image_of_mem _ hy)⟩⟩,fun i x hx ↦ roots x hx g hg _ (hA i)⟩

/-- Turn separate coordinate menus into a bound on canonical rows. -/
theorem rows_le_menus {P H o} {F : Finset Lab} (sub : F ⊆ rows P H o) {B : ℕ}
    (caps : ∀ z∈P.verts, (labels F z).card ≤ B) : F.card ≤ B^P.verts.card := by
  let ev (f : F) (z : P.verts) : labels F z := ⟨f.val z,mem_image_of_mem _ f.property⟩
  have inj : Function.Injective ev := by
    intro f g eq; apply Subtype.ext; funext z; by_cases hz : z∈P.verts
    · exact congrArg Subtype.val (congrFun eq ⟨z,hz⟩)
    · exact (row_off (sub f.property) hz).trans (row_off (sub g.property) hz).symm
  have cnt := Fintype.card_le_of_injective ev inj
  simp only [Fintype.card_coe,Fintype.card_pi] at cnt
  exact cnt.trans (calc _ ≤ ∏ _z : P.verts, B := prod_le_prod' fun z _ ↦ caps z z.property
                        _ = _ := by simp)

end
end SC.Decode
