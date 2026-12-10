import Submission.Basic

/-! # Indexing the incident edges in consecutive pairs -/

namespace EG.Tours

variable {V : Type*} [LinearOrder V] {U : Finset V} {E : ES V}

/-- Ordered versions of the edges. -/
abbrev Arc (E : ES V) := {d : V × V // s(d.1, d.2) ∈ E}

/-- Indices for the pairs: a vertex and the number of the pair at that vertex. -/
abbrev Port {U : Finset V} (k : U → ℕ) := (v : U) × Fin (k v)

private theorem card_nb_eq (hG : Good U E) (v : V) : (nb U E v).card = deg E v := by
  refine Finset.card_bij (fun w _ => s(v,w)) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).2, Sym2.mem_mk_left _ _⟩
  · intro w _ x _ h
    rcases Sym2.eq_iff.mp h with h | h <;> grind
  · intro e he
    obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨w, Finset.mem_filter.mpr ⟨(hG _ _ he).2.2, he⟩, rfl⟩

/-- Slots `false,true` in pair `i` have ranks `2*i,2*i+1`. -/
private def slotRank (k : ℕ) : Fin k × Bool ≃ Fin (2*k) where
  toFun := fun (i,b) => ⟨2*i.val + b.toNat, by
    cases b <;> simp
    all_goals omega⟩
  invFun := fun j => (⟨j.val / 2, by omega⟩, decide (j.val % 2 = 1))
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    cases b <;> simp
    all_goals omega
  right_inv := by
    rintro ⟨j, hj⟩
    apply Fin.ext
    by_cases h : j % 2 = 1 <;> simp [h] <;> omega

private theorem slotRank_lt {k : ℕ} {i j : Fin k} (h : i < j) (b c : Bool) :
    slotRank k (i,b) < slotRank k (j,c) := by
  change 2*i.val + b.toNat < 2*j.val + c.toNat
  have : i.val < j.val := h
  cases b <;> cases c <;> simp <;> omega

/-- All darts are obtained exactly once. At a given vertex, both slots of an
earlier pair have smaller neighbours than both slots of any later pair. -/
theorem sorted_ports (hG : Good U E) (heven : ∀ v, Even (deg E v)) :
    ∃ (k : U → ℕ) (f : (Port k × Bool) ≃ Arc E),
      (∀ (i : Port k) b, (f (i,b)).val.1 = i.1.val) ∧
      ∀ v (i j : Fin (k v)), i < j → ∀ b c,
        (f (⟨v,i⟩,b)).val.2 < (f (⟨v,j⟩,c)).val.2 := by
  classical
  have he (v : U) : ∃ n, (nb U E v).card = 2*n := by
    obtain ⟨n, hn⟩ := heven v
    exact ⟨n, by rw [card_nb_eq hG, hn, two_mul]⟩
  choose k hk using he
  let N (v : U) : Fin (k v) × Bool ≃ ↥(nb U E v) :=
    (slotRank (k v)).trans ((nb U E v).orderIsoOfFin (hk v)).toEquiv
  let addr : Port k × Bool → Arc E := fun (⟨v,i⟩,b) =>
    ⟨(v.val, (N v (i,b)).val), (Finset.mem_filter.mp (N v (i,b)).property).2⟩
  have hbij : Function.Bijective addr := by
    constructor
    · rintro ⟨⟨v,i⟩, b⟩ ⟨⟨w,j⟩, c⟩ h
      obtain rfl : v = w := Subtype.ext (congrArg (fun d : Arc E => d.val.1) h)
      have h' := (N v).injective (Subtype.ext (congrArg (fun d : Arc E => d.val.2) h))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      rfl
    · rintro ⟨⟨v,w⟩, h⟩
      let v' : U := ⟨v, (hG _ _ h).2.1⟩
      let w' : nb U E v := ⟨w, Finset.mem_filter.mpr ⟨(hG _ _ h).2.2, h⟩⟩
      obtain ⟨⟨i,b⟩, heq⟩ := (N v').surjective w'
      exact ⟨(⟨v',i⟩, b), Subtype.ext (Prod.ext rfl (congrArg Subtype.val heq))⟩
  refine ⟨k, Equiv.ofBijective addr hbij, fun _ _ => rfl, ?_⟩
  intro v i j hij b c
  exact ((nb U E v).orderEmbOfFin (hk v)).strictMono (slotRank_lt hij b c)

end EG.Tours
