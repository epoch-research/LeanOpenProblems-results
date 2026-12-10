import Submission.LinkCount
import Submission.LinkSlots
/-! Fix pins, separate roles, and thin out both collisions of branch pairs and
collisions of private interiors. -/
namespace TurEx.Link
open SimpleGraph Finset
open scoped Classical
variable {W : Type} {h B : ℕ}

def Conflict (p q : Chain W h) : Prop :=
  key q = key p ∨ ∃ i j, middle q j = middle p i

def Separated (T : Finset (Chain W h)) : Prop :=
  ∀ p ∈ T, ∀ q ∈ T, Conflict p q → p = q

abbrev thinCost (h B : ℕ) := B + h*h*(B*B)
abbrev loss (h B : ℕ) := B * 5^(h+4) * thinCost h B

private theorem thin [Fintype W] {A S : Finset (Chain W h)} {z w : W}
    (hs : S ⊆ A) (he : ∀ p ∈ S, ends p = (z,w))
    (hb : ∀ j, 0 < j → j ≤ h+1 → BoundedSeg A j B) :
    ∃ T ⊆ S, S.card ≤ T.card * thinCost h B ∧ Separated T := by
  classical
  apply packing S Conflict (fun _ ↦ Or.inl rfl)
  · intro a b hr
    rcases hr with hk | ⟨i,j,he⟩
    · exact Or.inl hk.symm
    · exact Or.inr ⟨j,i,he.symm⟩
  intro p _
  let U := Hvy.fib S key (key p)
  let V := S.filter (fun q ↦ ∃ i j, middle q j = middle p i)
  have hU : U.card ≤ B := key_bound hs he (hb (h+1) (by omega) le_rfl) _
  have hV : V.card ≤ h*h*(B*B) := by
    let f (ij : Fin h × Fin h) := Hvy.fib S (fun q ↦ middle q ij.2) (middle p ij.1)
    simpa using Hvy.unionCount (S := V) (T := univ) f (fun q hq ↦ by
      obtain ⟨hq,i,j,hh⟩ := mem_filter.mp hq
      exact ⟨(i,j),mem_univ _, Hvy.mem_fib.mpr ⟨hq,hh⟩⟩)
      (fun ij _ ↦ middle_bound hs he hb ij.2 (middle p ij.1))
  calc _ ≤ (U ∪ V).card := card_le_card fun q hq ↦ by
              obtain ⟨hq,hc⟩ := mem_filter.mp hq
              rcases hc with hk | hm
              · exact mem_union_left _ (Hvy.mem_fib.mpr ⟨hq,hk⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨hq,hm⟩)
       _ ≤ U.card + V.card := card_union_le ..
       _ ≤ _ := Nat.add_le_add hU hV

/-- The denominator-cleared form of the clean link edge lower bound. -/
theorem extract [Fintype W] [Nonempty W] (G : SimpleGraph W) (d : ℕ)
    (A : Finset (Chain W h)) (hok : ∀ p ∈ A, p.ok G)
    (hsize : Fintype.card W * d^(h+3) ≤ B*A.card)
    (hb : ∀ j, 0 < j → j ≤ h+1 → BoundedSeg A j B) :
    ∃ (z w : W) (c : W → Fin 5) (T : Finset (Chain W h)),
      (∀ p ∈ T, p.ok G) ∧ (∀ p ∈ T, ends p = (z,w)) ∧
      (∀ p ∈ T, Painted c p) ∧ Separated T ∧ d^(h+3) ≤ Fintype.card W * loss h B * T.card := by
  classical
  obtain ⟨⟨z,w⟩,_,hpin⟩ := Hvy.maxFib (S := A) (T := univ) ends univ_nonempty (fun _ _ ↦ mem_univ _)
  let S := Hvy.fib A ends (z,w)
  let n := Fintype.card W
  have hcnt : A.card ≤ (n*n)*S.card := by simpa [n,S] using hpin
  have hcnt' : d^(h+3) ≤ n*(B*S.card) := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ Fintype.card_pos
    calc n * d^(h+3) ≤ B*A.card := hsize
         _ ≤ B*((n*n)*S.card) := Nat.mul_le_mul_left _ hcnt
         _ = _ := by ring
  obtain ⟨c,hc⟩ := painting S (fun p i ↦ p i) (fun p hp ↦ (hok p (Hvy.mem_fib.mp hp).1).1) (role h)
  let U := S.filter (Painted c)
  have hcolor : S.card ≤ 5^(h+4)*U.card := by
    convert! hc using 1
    congr 1
    · simp
    · congr 1; ext p; simp [U,Painted]
  have hUS : U ⊆ S := filter_subset ..
  have hUA : U ⊆ A := fun _ hp ↦ (Hvy.mem_fib.mp (hUS hp)).1
  have hpinU (p) (hp : p ∈ U) : ends p = (z,w) := (Hvy.mem_fib.mp (hUS hp)).2
  obtain ⟨T,hT,hsizeT,hsep⟩ := thin hUA hpinU hb
  refine ⟨z,w,c,T,fun p hp ↦ hok p (hUA (hT hp)),fun p hp ↦ hpinU p (hT hp),
    fun _ hp ↦ (mem_filter.mp (hT hp)).2,hsep,?_⟩
  calc d^(h+3) ≤ n*(B*S.card) := hcnt'
       _ ≤ n*(B*(5^(h+4)*U.card)) := by gcongr
       _ ≤ n*(B*(5^(h+4)*(T.card * thinCost h B))) := by gcongr
       _ = n * loss h B * T.card := by unfold loss; ring

end TurEx.Link
