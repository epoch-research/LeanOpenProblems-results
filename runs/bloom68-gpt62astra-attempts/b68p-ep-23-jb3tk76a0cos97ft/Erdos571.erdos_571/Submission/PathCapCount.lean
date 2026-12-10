import Submission.PathCapPath
import Submission.PathCapPeel

/-! # Counting extensions of a fixed connected path frame

Number each vertex's actual neighbours with at most `D` slots. Left of the
fixed interval record slots towards the start, right of it slots towards the
end. Decoding needs only the common frame, not a bound on endpoint codegrees.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j D : ℕ} {H : Host n}

open scoped Classical in
theorem card_fixed_interval (degree : ∀ x, H.G.degree x ≤ D) (F : Finset (Path H j)) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ j)
    (agree : ∀ p ∈ F, ∀ q ∈ F, ∀ i, a ≤ i → i ≤ b → p.pt i = q.pt i) :
    #F ≤ D^(a+(j-b)) := by
  classical
  have slots (x : Fin n) : Nonempty (↥(H.G.neighborFinset x) ↪ Fin D) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by rw [Fintype.card_coe,Fintype.card_fin,card_neighborFinset_eq_degree]; exact degree x)
  let code (x y : Fin n) (e : H.G.Adj x y) := (slots x).some ⟨y,(H.G.mem_neighborFinset x y).mpr e⟩
  have decode {x x' y y' : Fin n} (e : H.G.Adj x y) (e' : H.G.Adj x' y') (hx : x = x')
      (eqn : code x y e = code x' y' e') : y = y' := by
    subst x'; exact congrArg Subtype.val ((slots x).some.injective eqn)
  let l (p : Path H j) (i : Fin a) := code (p.pt (i.val+1)) (p.pt i.val) (p.next _ (by omega)).symm
  let r (p : Path H j) (i : Fin (j-b)) := code (p.pt (b+i.val)) (p.pt (b+i.val+1)) (p.next _ (by omega))
  let pack (p : Path H j) := (l p,r p)
  have inj : (F : Set _).InjOn pack := by
    intro p hp q hq he
    have mid := agree p hp q hq
    have left (k : ℕ) (hk : k ≤ a) : p.pt (a-k) = q.pt (a-k) := by
      induction k with
      | zero => simpa using mid a le_rfl hab
      | succ k ih =>
        let i : Fin a := ⟨a-(k+1),by omega⟩
        have hh : i.val+1 = a-k := by dsimp [i]; omega
        exact decode (p.next i.val (by omega)).symm (q.next i.val (by omega)).symm (by rw [hh]; exact ih (by omega)) (congrFun (congrArg Prod.fst he) i : l p i = l q i)
    have right (k : ℕ) (hk : k ≤ j-b) : p.pt (b+k) = q.pt (b+k) := by
      induction k with
      | zero => simpa using mid b hab le_rfl
      | succ k ih =>
        let i : Fin (j-b) := ⟨k,by omega⟩
        exact decode (p.next (b+k) (by omega)) (q.next (b+k) (by omega)) (ih (by omega)) (congrFun (congrArg Prod.snd he) i : r p i = r q i)
    apply Path.ext_pt; intro i hi
    by_cases ha : i < a
    · simpa only [show a-(a-i)=i by omega] using left (a-i) (Nat.sub_le ..)
    by_cases he : b < i
    · simpa only [show b+(i-b)=i by omega] using right (i-b) (by omega)
    exact mid i (by omega) (by omega)
  have h := card_le_card_of_injOn pack (t := univ) (fun _ _ => mem_univ _) inj
  simpa [Fintype.card_prod,pow_add] using h

open scoped Classical in
/-- Anchoring at an arbitrary position costs the same as anchoring at a leaf. -/
theorem card_with_pin_in (degree : ∀ x, H.G.degree x ≤ D) (F : Finset (Path H j)) {i : ℕ} (hi : i ≤ j)
    (X : Finset (Fin n)) (pin : ∀ p ∈ F, p.pt i ∈ X) : #F ≤ #X * D^j := by
  classical
  apply card_le_fibers F (·.pt i) X pin; intro x _
  have h := card_fixed_interval degree (fiber F (·.pt i) x) (a := i) (b := i) le_rfl hi (by
    intro p hp q hq k hk hk'; obtain rfl : i = k := le_antisymm hk hk'
    exact (mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm)
  simpa only [Nat.add_sub_of_le hi] using h

open scoped Classical in
theorem card_paths (degree : ∀ x, H.G.degree x ≤ D) (F : Finset (Path H j)) : #F ≤ n * D^j := by
  simpa using card_with_pin_in degree F (i := 0) (Nat.zero_le _) univ (fun _ _ => mem_univ _)

open scoped Classical in
/-- Union bound at a set of positions, with no independence assumption. -/
lemma exists_fresh_at (F : Finset (Path H j)) (I : Finset ℕ) (X : Finset (Fin n)) {c : ℕ}
    (pin : ∀ i ∈ I, ∀ x ∈ X, #(fiber F (·.pt i) x) ≤ c) (room : #I * #X * c < #F) :
    ∃ p ∈ F, ∀ i ∈ I, p.pt i ∉ X := by
  classical
  by_contra! h
  let bad (k : ℕ × Fin n) := fiber F (·.pt k.1) k.2
  have sub : F ⊆ (I ×ˢ X).biUnion bad := by
    intro p hp; obtain ⟨i,hi,hx⟩ := h p hp
    exact mem_biUnion.mpr ⟨(i,p.pt i),mem_product.mpr ⟨hi,hx⟩,mem_fiber.mpr ⟨hp,rfl⟩⟩
  have hh := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun k hk =>
    pin k.1 (mem_product.mp hk).1 k.2 (mem_product.mp hk).2))
  simp only [sum_const,smul_eq_mul,card_product] at hh; omega

end
end E571.PathCap
