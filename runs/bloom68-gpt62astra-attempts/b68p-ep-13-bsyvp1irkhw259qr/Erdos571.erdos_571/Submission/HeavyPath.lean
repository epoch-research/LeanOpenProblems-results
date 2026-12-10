import Submission.HeavyDense

/-! A link can be realized while avoiding a prescribed set at internal positions. -/
namespace T571.HeavyAux
open Finset SimpleGraph
open scoped Classical
variable {X : Type} {G : SimpleGraph X}

structure Realizes (G : SimpleGraph X) {k : ℕ} (Z : Finset X) (x y : X) (p : Seq X k) : Prop where
  path : IsPath G p
  start : p 0 = x
  stop : p (Fin.last k) = y
  fresh : ∀ i, 0 < i.val → i.val < k → p i ∉ Z

def Link (G : SimpleGraph X) (k M : ℕ) (x y : X) : Prop := x ≠ y →
  ∀ Z : Finset X, Z.card ≤ M → ∃ p : Seq X k, Realizes G Z x y p

/-- Summing the single-position caps over positions and forbidden vertices
is enough; we do not need to take a maximal packing. -/
theorem rich_link {j M F B : ℕ} {P : Finset (Seq X j)} (hp : ∀ p ∈ P, IsPath G p)
    (hc : Caps P F) (hB : (j+1)*(M*F) ≤ B) {x y : X} (h : Rich P B x y) : Link G j M x y := by
  classical
  intro _ Z hZ
  let U := Fiber P x y
  let bad (i : Fin (j+1)) := if 0 < i.val ∧ i.val < j then
    Z.biUnion (fun z ↦ U.filter (fun p ↦ p i = z)) else ∅
  have hbad (i : Fin (j+1)) : (bad i).card ≤ M*F := by
    dsimp only [bad]
    split_ifs with hi
    · exact (card_biUnion_le_card_mul _ _ _ (fun z _ ↦ hc x y z i (by omega) hi.2)).trans
        (Nat.mul_le_mul_right _ hZ)
    · simp
  have hh : (univ.biUnion bad).card < U.card := calc
    _ ≤ (univ : Finset (Fin (j+1))).card*(M*F) := card_biUnion_le_card_mul _ _ _ (fun i _ ↦ hbad i)
    _ ≤ B := by simpa using hB
    _ < _ := h
  obtain ⟨p,hu,hp'⟩ := exists_mem_notMem_of_card_lt_card hh
  obtain ⟨hP,hx,hy⟩ := mem_filter.mp hu
  refine ⟨p,⟨hp p hP,hx,hy,?_⟩⟩
  intro i hi hj hz
  apply hp' (mem_biUnion.mpr ⟨i,mem_univ _,?_⟩)
  simp only [bad,if_pos (And.intro hi hj)]
  exact mem_biUnion.mpr ⟨p i,hz,mem_filter.mpr ⟨hu,rfl⟩⟩

theorem Realizes.reverse {k : ℕ} {Z : Finset X} {x y : X} {p : Seq X k}
    (h : Realizes G Z x y p) : Realizes G Z y x (p ∘ Fin.rev) := by
  refine ⟨⟨h.path.1.comp Fin.rev_injective,?_⟩,by simpa using h.stop,by simpa using h.start,?_⟩
  · intro i
    simpa only [Function.comp_apply,Fin.rev_castSucc,Fin.rev_succ] using (h.path.2 i.rev).symm
  · intro i hi hj
    apply h.fresh
    · rw [Fin.val_rev]; omega
    · rw [Fin.val_rev]; omega

theorem Link.symm {k M : ℕ} {x y : X} (h : Link G k M x y) : Link G k M y x := by
  intro hyx Z hZ
  obtain ⟨p,hp⟩ := h (Ne.symm hyx) Z hZ
  exact ⟨_,hp.reverse⟩

theorem Realizes.snoc {k : ℕ} {Z : Finset X} {x z y : X} {p : Seq X k}
    (h : Realizes G (insert y Z) x z p) (hxy : x ≠ y) (hz : z ∉ Z) (he : G.Adj z y) :
    Realizes G Z x y (Fin.snoc p y : Seq X (k+1)) := by
  have hy : y ∉ Set.range p := by
    rintro ⟨i,hi⟩
    by_cases ha : i.val = 0
    · have eq : i = 0 := Fin.ext ha
      exact hxy (h.start.symm.trans (eq ▸ hi))
    by_cases hb : i.val = k
    · have eq : i = Fin.last k := Fin.ext hb
      exact he.ne (h.stop.symm.trans (eq ▸ hi))
    exact h.fresh i (by omega) (by omega) (hi ▸ mem_insert_self ..)
  refine ⟨⟨Fin.snoc_injective_iff.mpr ⟨h.path.1,hy⟩,?_⟩,by simpa using h.start,by simp,?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simpa only [Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,h.stop] using he
    · simpa only [← Fin.castSucc_succ,Fin.snoc_castSucc] using h.path.2 a
  · intro i
    refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp
    · intro ha _
      rw [Fin.snoc_castSucc]
      by_cases hb : a.val = k
      · have eq : a = Fin.last k := Fin.ext hb
        simpa only [eq,h.stop] using hz
      · exact fun hm ↦ h.fresh a ha (by omega) (mem_insert_of_mem hm)

/-- Color at every position along an injective path in a properly colored host. -/
theorem path_color {c : X → Bool} (hc : Proper G c) {k : ℕ} {p : Seq X k} (hp : IsPath G p)
    (i : Fin (k+1)) : c (p i) = (c (p 0) ^^ decide (i.val % 2 = 1)) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h := Bool.eq_not_of_ne (hc (hp.2 i)).symm
    rw [ih] at h
    simp only [Fin.val_castSucc] at h
    simp only [Fin.val_succ]
    by_cases he : i.val % 2 = 1
    · have he' : (i.val+1)%2 ≠ 1 := by omega
      simpa [he,he'] using h
    · have he' : (i.val+1)%2 = 1 := by omega
      simpa [he,he'] using h

end T571.HeavyAux
