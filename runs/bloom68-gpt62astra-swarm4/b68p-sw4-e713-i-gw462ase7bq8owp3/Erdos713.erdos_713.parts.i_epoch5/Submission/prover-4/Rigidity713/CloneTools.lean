import Submission.Rigidity713.BinaryRoles

/-! # Uniform clone hosts for a guarded singleton

The fibre capacity calculation and the pins-to-equality implication are valid
in any ordinary, loopless, linear base. The final integral extremal comparisons
are reusable once a chosen pattern's clone-freeness has been proved.
-/
open SimpleGraph Fintype Finset
open scoped Classical
namespace Rigidity713.Clone
variable {V : Type*} {T u : ℕ}

/-- Complete joins between adjacent bags, no edges within a bag. -/
def host (T : ℕ) (G : SimpleGraph V) : SimpleGraph (V × Fin T) := G.comap Prod.fst

@[simp] lemma adj {G : SimpleGraph V} {x y : V × Fin T} :
    (host T G).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- All labels in a fibre pay against the same capacity, irrespective of role. -/
theorem fibre_cap {A : Type*} [Fintype A] (f : A ↪ V × Fin T) {v : V}
    (h : ∀ a, (f a).1=v) : card A ≤ T := by
  have hi : Function.Injective (fun a => (f a).2) := by
    intro a a' ha
    exact f.injective (Prod.ext ((h _).trans (h _).symm) ha)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

/-- Two bundles cannot both project to one base label at capacity <2t. -/
theorem two_bundles {A : Type*} [Fintype A] (f g : A ↪ V × Fin T) (hd : ∀ i j, f i ≠ g j)
    {v : V} (hf : ∀ i, (f i).1=v) (hg : ∀ i, (g i).1=v) : 2*card A ≤ T := by
  let i : A ⊕ A ↪ V × Fin T := ⟨Sum.elim f g, by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (f.injective h)
    · exact False.elim (hd x y h)
    · exact False.elim (hd y x h.symm)
    · exact congrArg Sum.inr (g.injective h)⟩
  rw [two_mul, ← Fintype.card_sum]
  exact fibre_cap i (fun x => by cases x <;> first | apply hf | apply hg)

/-- An incident point-pole pair in the projection of a linear host cannot
support >2T pins with distinct first interiors and distinct second interiors. -/
theorem incident_pin_cap {G : SimpleGraph V} (hl : Linear G) {a l : V × Fin T}
    (ha : G.Adj a.1 l.1) (M z : Fin u ↪ V × Fin T)
    (hM : ∀ i, (host T G).Adj a (M i)) (hz : ∀ i, (host T G).Adj (M i) (z i))
    (hlz : ∀ i, (host T G).Adj (z i) l) : u ≤ 2*T := by
  have ret (i : Fin u) (h : (M i).1 ≠ l.1) : (z i).1 = a.1 := by
    by_contra hh
    exact h (hl hh (hz i).symm (hM i) (hlz i) ha)
  let j (i : Fin u) : Fin T ⊕ Fin T := if (M i).1 = l.1 then .inl (M i).2 else .inr (z i).2
  have hi : Function.Injective j := by
    intro i i' hj
    by_cases he : (M i).1=l.1 <;> by_cases he' : (M i').1=l.1
    · exact M.injective (Prod.ext (he.trans he'.symm) (by simpa [j,he,he'] using hj))
    · simp [j,he,he'] at hj
    · simp [j,he,he'] at hj
    · exact z.injective (Prod.ext ((ret i he).trans (ret i' he').symm)
        (by simpa [j,he,he'] using hj))
  simpa only [Fintype.card_fin, Fintype.card_sum, two_mul] using Fintype.card_le_of_injective j hi

/-- The pinned square forces its terminal vertices into a common clone fibre. -/
theorem pinned_eq {G : SimpleGraph V} (hl : Linear G) (hu : 2*T<u)
    {x y r s w : V × Fin T} (hxr : (host T G).Adj x r) (hyr : (host T G).Adj y r)
    (hxs : (host T G).Adj x s) (hys : (host T G).Adj y s) (hwr : (host T G).Adj w r)
    (M z : Fin u ↪ V × Fin T) (hM : ∀ i, (host T G).Adj w (M i))
    (hz : ∀ i, (host T G).Adj (M i) (z i)) (hs : ∀ i, (host T G).Adj (z i) s) : x.1=y.1 := by
  by_contra hh
  have hrs := hl hh hxr hyr hxs hys
  have hws : G.Adj w.1 s.1 := hrs ▸ (show G.Adj w.1 r.1 from hwr)
  exact (not_le.mpr hu) (incident_pin_cap hl hws M z hM hz hs)

section Counting
variable [Fintype V] (T : ℕ) (G : SimpleGraph V)

theorem neighborFinset (x : V × Fin T) :
    (host T G).neighborFinset x = G.neighborFinset x.1 ×ˢ univ := by
  ext y
  simp [adj]

@[simp] theorem degree (x : V × Fin T) : (host T G).degree x = G.degree x.1 * T := by
  rw [← card_neighborFinset_eq_degree, neighborFinset]
  simp

@[simp] theorem card_edges : (host T G).edgeFinset.card = T^2 * G.edgeFinset.card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc
    2*(host T G).edgeFinset.card = ∑ x, (host T G).degree x := (host T G).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ x : V, ∑ _ : Fin T, G.degree x*T := by simp only [Fintype.sum_prod_type, degree]
    _ = (∑ x, G.degree x) * T^2 := by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, Nat.cast_id, ← mul_sum, ← sum_mul]; ring
    _ = 2*(T^2*G.edgeFinset.card) := by rw [G.sum_degrees_eq_twice_card_edges]; ring
end Counting

/-- A dyadic lower bound *once clone-freeness is supplied*. -/
theorem binary_lower_field {W K : Type*} [Field K] [Fintype K] (F : SimpleGraph W)
    (T : ℕ) (h : F.Free (host T (Binary.host K))) :
    T^2 * (card K)^2 * (card K-1) ≤ 2*extremalNumber (T*(card K)^2) F := by
  have he := card_edgeFinset_le_extremalNumber h
  rw [card_edges, Fintype.card_prod, Fintype.card_fin] at he
  change T^2*(Binary.host K).edgeFinset.card ≤ extremalNumber (card (K×K) * T) F at he
  rw [Fintype.card_prod, ← pow_two, Nat.mul_comm _ T] at he
  have hb := Nat.mul_le_mul_left (T^2) (Binary.host_edges (K:=K))
  calc
    _ = T^2*((card K)^2*(card K-1)) := by ring
    _ ≤ T^2*(2*(Binary.host K).edgeFinset.card) := hb
    _ = 2*(T^2*(Binary.host K).edgeFinset.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

/-- A large-field role-injective obstruction specializes to the orders T·4^k. -/
theorem binary_lower {W : Type*} (F : SimpleGraph W) (T k : ℕ) (hk : 6 ≤ k)
    (h : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2], 56 < card K →
      F.Free (host T (Binary.host K))) :
    T^2*(2^k)^2*(2^k-1) ≤ 2*extremalNumber (T*(2^k)^2) F := by
  let K := GaloisField 2 k
  let _ : Fintype K := Fintype.ofFinite _
  have hc : card K=2^k := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 k (by omega)
  have hbig : 56 < card K := by
    rw [hc]; exact lt_of_lt_of_le (by decide : 56 < 2^6) (Nat.pow_le_pow_right (by decide) hk)
  simpa only [hc] using binary_lower_field F T (h K hbig)

end Rigidity713.Clone
