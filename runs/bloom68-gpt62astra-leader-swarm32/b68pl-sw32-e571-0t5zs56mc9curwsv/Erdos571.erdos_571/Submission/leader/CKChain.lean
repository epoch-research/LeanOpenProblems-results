import FormalConjecturesUtil

/-! Ordered simple subdivisions with private internal vertices, including length one. -/

namespace Erdos571.CK.Chain

variable {m : ℕ} {V E W : Type*}

def node (old : V → W) (mid : E × Fin m → W) (left right : E → V) (e : E) : Fin (m+2) → W :=
  Fin.cases (old (left e)) (Fin.lastCases (old (right e)) (fun i => mid (e,i)))

variable (old : V → W) (mid : E × Fin m → W) (left right : E → V)

@[simp] lemma node_zero (e : E) : node old mid left right e 0 = old (left e) := by simp [node]
@[simp] lemma node_last (e : E) : node old mid left right e (Fin.last (m+1)) = old (right e) := by
  rw [← Fin.succ_last]; simp only [node, Fin.cases_succ, Fin.lastCases_last]
@[simp] lemma node_inner (e : E) (i : Fin m) : node old mid left right e i.castSucc.succ = mid (e,i) := by
  simp [node]

lemma slot_cases (i : Fin (m+2)) : i = 0 ∨ i = Fin.last (m+1) ∨ ∃ j : Fin m, i = j.castSucc.succ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j,rfl⟩
  · exact Or.inl rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨k,rfl⟩ | rfl
    · exact Or.inr <| Or.inr ⟨k,rfl⟩
    · exact Or.inr <| Or.inl (Fin.succ_last _)

lemma node_cases (e : E) (i : Fin (m+2)) :
    node old mid left right e i = old (left e) ∨ node old mid left right e i = old (right e) ∨
      ∃ j, node old mid left right e i = mid (e,j) := by
  rcases slot_cases i with rfl | rfl | ⟨j, rfl⟩
  · exact Or.inl (node_zero ..)
  · exact Or.inr <| Or.inl (node_last ..)
  · exact Or.inr <| Or.inr ⟨j,node_inner ..⟩

theorem node_injective (ho : Function.Injective old) (hm : Function.Injective mid)
    (hd : ∀ x a, old x ≠ mid a) (he : ∀ e, left e ≠ right e) (e : E) :
    Function.Injective (node old mid left right e) := by
  intro i j h
  have rev (x) (a) := (hd x a).symm
  rcases slot_cases i with rfl | rfl | ⟨i,rfl⟩ <;>
    rcases slot_cases j with rfl | rfl | ⟨j,rfl⟩ <;>
    simp [node_zero, node_last, node_inner, ho.eq_iff, hm.eq_iff, he, fun e => (he e).symm, hd, rev] at h ⊢
  exact h

/-- A segment in the subdivided path, indexed by its initial position. -/
def seg (p : E × Fin (m+1)) : Sym2 W :=
  s(node old mid left right p.1 p.2.castSucc, node old mid left right p.1 p.2.succ)

theorem seg_injective (ho : Function.Injective old) (hm : Function.Injective mid)
    (hd : ∀ x a, old x ≠ mid a) (he : ∀ e, left e ≠ right e)
    (hes : Function.Injective fun e => s(left e, right e)) :
    Function.Injective (seg old mid left right) := by
  rintro ⟨e,i⟩ ⟨f,j⟩ h
  have hey : e = f := by
    by_cases hm0 : m = 0
    · subst m
      have hi : (i : Fin 1) = 0 := Fin.ext (by omega)
      have hj : (j : Fin 1) = 0 := Fin.ext (by omega)
      subst i; subst j
      change s(node old mid left right e 0, node old mid left right e (Fin.last (0+1))) =
        s(node old mid left right f 0, node old mid left right f (Fin.last (0+1))) at h
      simp only [node_zero,node_last] at h
      apply hes
      rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Sym2.eq_iff.mpr <| Or.inl ⟨ho h1,ho h2⟩
      · exact Sym2.eq_iff.mpr <| Or.inr ⟨ho h1,ho h2⟩
    · have hinner : ∃ (k : Fin m), mid (e,k) ∈ seg old mid left right (e,i) := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k,rfl⟩
        · have hpos : 0 < m := Nat.pos_of_ne_zero hm0
          let k : Fin m := ⟨0,hpos⟩
          have h0 : (0 : Fin (m+1)) = k.castSucc := rfl
          refine ⟨k, Sym2.mem_iff.mpr <| Or.inr ?_⟩
          change mid (e,k) = node old mid left right e (0 : Fin (m+1)).succ
          rw [h0,node_inner]
        · exact ⟨k, Sym2.mem_iff.mpr <| Or.inl (by simpa only [Fin.castSucc_succ] using (node_inner old mid left right e k).symm)⟩
      obtain ⟨k, hk⟩ := hinner
      rw [h] at hk
      have mid_eq (u : Fin (m+2)) (hmu : mid (e,k) = node old mid left right f u) : e = f := by
        rcases node_cases old mid left right f u with h'|h'|⟨l,h'⟩
        · exact (hd _ _ (hmu.trans h').symm).elim
        · exact (hd _ _ (hmu.trans h').symm).elim
        · exact congrArg Prod.fst (hm (hmu.trans h'))
      rcases Sym2.mem_iff.mp hk with h' | h' <;> exact mid_eq _ h'
  subst f
  have hn := node_injective old mid left right ho hm hd he e
  rcases Sym2.eq_iff.mp h with ⟨h1,-⟩|⟨h1,h2⟩
  · have hv : i.val = j.val := congrArg (fun (z : Fin (m+2)) => z.val) (hn h1)
    exact Prod.ext rfl (Fin.ext hv)
  · have h_ij : i.val = j.val+1 := congrArg Fin.val (hn h1)
    have h_ji : i.val+1 = j.val := congrArg Fin.val (hn h2)
    omega

end Erdos571.CK.Chain
