import Submission.HEPaths

/-! The fixed-cap conflict bounds. We count whole ordered paths, not merely
port pairs, through a specified vertex at a specified interior position. -/
namespace E571.LC
open SimpleGraph Finset Function
variable {V : Type} {m : ℕ}

abbrev Pos (m : ℕ) := Fin (m+3+1)
def lpos (m : ℕ) : Pos m := ⟨1, by omega⟩
def rpos (m : ℕ) : Pos m := ⟨m+2, by omega⟩
def ipos (i : Fin m) : Pos m := ⟨i.val+2, by omega⟩
def ports (p : Seq V (m+3)) : V × V := (p (lpos m), p (rpos m))

theorem mem_tame [Fintype V] {G : SimpleGraph V} {good : ∀ j, Finset (Seq V j)}
    {p : Seq V (m+3)} : p ∈ tame G good m ↔ Path G p ∧
    ∀ i l (h : i+l ≤ m+3), 0 < l → l ≤ m+1 → win p i l h ∈ good l := by
  classical
  simp [tame]

private theorem middle_ext {p q : Seq V (m+3)} (h0 : p 0 = q 0)
    (hl : p (.last (m+3)) = q (.last (m+3)))
    (h : win p 1 (m+1) (by omega) = win q 1 (m+1) (by omega)) : p = q := by
  funext t
  by_cases ha : t = 0
  · simpa [ha] using h0
  by_cases hb : t = Fin.last (m+3)
  · simpa [hb] using hl
  have ht0 : t.val ≠ 0 := fun he ↦ ha (Fin.ext he)
  have htl : t.val ≠ m+3 := fun he ↦ hb (Fin.ext he)
  let i : Fin (m+1+1) := ⟨t.val-1, by omega⟩
  have he : (⟨1+i.val, by dsimp [i]; omega⟩ : Pos m) = t := Fin.ext (by dsimp [i]; omega)
  exact he ▸ congrFun h i

variable [Fintype V] {G : SimpleGraph V} {good : ∀ j, Finset (Seq V j)}
    {S : Finset (Seq V (m+3))} {w w' : V} {F : ℕ}

/-- At fixed caps and fixed ports, the middle good window determines the path. -/
theorem pair_bound (hS : S ⊆ fiber (tame G good m) w w')
    (hf : ∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) (a : V × V) :
    (open Classical in (S.filter fun p ↦ ports p = a).card) ≤ F := by
  classical
  apply le_trans ?_ (hf (m+1) (by omega) le_rfl a.1 a.2)
  apply card_le_card_of_injOn (fun p ↦ win p 1 (m+1) (by omega))
  · intro p hp
    obtain ⟨hp, ha⟩ := mem_filter.mp hp
    obtain ⟨ht, _, _⟩ := HE.mem_fib.mp (hS hp)
    refine HE.mem_fib.mpr ⟨(mem_tame.mp ht).2 1 (m+1) (by omega) (by omega) le_rfl, ?_, ?_⟩
    · exact congrArg Prod.fst ha
    · simpa only [HE.win_end, Nat.one_add, ports, rpos] using congrArg Prod.snd ha
  · intro p hp q hq he
    obtain ⟨_, h0, hl⟩ := HE.mem_fib.mp (hS (mem_filter.mp hp).1)
    obtain ⟨_, h0', hl'⟩ := HE.mem_fib.mp (hS (mem_filter.mp hq).1)
    exact middle_ext (h0.trans h0'.symm) (hl.trans hl'.symm) he

/-- The two windows from the caps to position `i+2` both have length at most
`m+1`. They meet there and together determine the entire ordered path. -/
theorem mid_bound (hS : S ⊆ fiber (tame G good m) w w')
    (hf : ∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F)
    (i : Fin m) (v : V) : (open Classical in (S.filter fun p ↦ p (ipos i) = v).card) ≤ F*F := by
  classical
  let j := i.val+2
  have h₁ : 0 < j ∧ j ≤ m+1 := by dsimp [j]; omega
  have h₂ : 0 < m+3-j ∧ m+3-j ≤ m+1 := by dsimp [j]; omega
  let A := fiber (good j) w v
  let B := fiber (good (m+3-j)) v w'
  calc _ ≤ (A ×ˢ B).card := by
         apply card_le_card_of_injOn (fun p : Seq V (m+3) ↦
           (win p 0 j (by omega), win p j (m+3-j) (by omega)))
         · intro p hp
           obtain ⟨hp, hv⟩ := mem_filter.mp hp
           obtain ⟨ht, hx, hy⟩ := HE.mem_fib.mp (hS hp)
           have hw := (mem_tame.mp ht).2
           refine mem_product.mpr ⟨HE.mem_fib.mpr ⟨hw 0 j (by omega) h₁.1 h₁.2, ?_, ?_⟩,
             HE.mem_fib.mpr ⟨hw j (m+3-j) (by omega) h₂.1 h₂.2, ?_, ?_⟩⟩
           · exact hx
           · simpa only [HE.win_end, Nat.zero_add, j, ipos] using hv
           · exact hv
           · have eq : (⟨j+(m+3-j), by omega⟩ : Pos m) = Fin.last (m+3) :=
               Fin.ext (Nat.add_sub_of_le (by omega))
             exact (congrArg p eq).trans hy
         · intro p _ q _ he
           exact HE.split_ext (by omega) (congrArg Prod.fst he) (congrArg Prod.snd he)
       _ = A.card*B.card := card_product ..
       _ ≤ F*F := Nat.mul_le_mul (hf _ h₁.1 h₁.2 ..) (hf _ h₂.1 h₂.2 ..)

/-- Position colors later ensure that coincident interior vertices must occur at
the same position. The first disjunct keeps the shadow simple also at `m=0`. -/
def Clash (p q : Seq V (m+3)) : Prop := ports q = ports p ∨ ∃ i : Fin m, q (ipos i) = p (ipos i)

omit [Fintype V] in
theorem clash_refl (p : Seq V (m+3)) : Clash p p := Or.inl rfl

omit [Fintype V] in
theorem clash_symm (p q : Seq V (m+3)) : Clash p q → Clash q p := by
  rintro (h | ⟨i, h⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, h.symm⟩

theorem clash_degree (hS : S ⊆ fiber (tame G good m) w w')
    (hf : ∀ i, 0 < i → i ≤ m+1 → ∀ x y, (fiber (good i) x y).card ≤ F) (p : Seq V (m+3)) :
    (open Classical in (S.filter (Clash p)).card) ≤ F + m*(F*F) := by
  classical
  let A := S.filter fun q ↦ ports q = ports p
  let B (i : Fin m) := S.filter fun q ↦ q (ipos i) = p (ipos i)
  have sub : S.filter (Clash p) ⊆ A ∪ univ.biUnion B := by
    intro q hq
    obtain ⟨hq, h⟩ := mem_filter.mp hq
    rcases h with h | ⟨i, h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hq, h⟩⟩)
  have hB := card_biUnion_le_card_mul univ B (F*F) (fun i _ ↦ mid_bound hS hf i _)
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add (pair_bound hS hf _) (by simpa using hB)))

end E571.LC
