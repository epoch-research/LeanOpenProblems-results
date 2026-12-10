import Submission.CapGraph

/-! A missing level transfers every small cap witness to original vertices. -/

namespace E74

open SimpleGraph
universe u
variable {V : Type u}

/-- Among at most `M` selected vertices, one of the `M+1` collar levels is missing.
The part above that level is proper under the reference coloring and can be discarded. -/
theorem cap_small_witness [Finite V] (G : SimpleGraph V) (rho : V → Bool)
    (lev : V → ℕ) (a M D : ℕ) (hD : a + M + 2 ≤ D)
    (hlip : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ lev y + 1)
    (hcollar : ∀ ⦃x y⦄, G.Adj x y → lev x ≤ D → lev y ≤ D →
      rho x = rho y → lev x < a ∨ a + M + 2 < lev x) :
    ∀ X : Finset (CapVertex lev (a + M)), X.card ≤ M →
      ∃ Y : Finset V, Y.card ≤ X.card ∧
        beta ((capGraph G rho lev (a + M)).induce (X : Set (CapVertex lev (a + M)))) ≤
          beta (G.induce (Y : Set V)) := by
  classical
  let _ := Fintype.ofFinite V
  intro X hX
  let W := CapVertex lev (a + M)
  let K := capGraph G rho lev (a + M)
  let L : W → ℕ := capLevel lev (a + M)
  have hL : ∀ ⦃x y : W⦄, K.Adj x y → L x ≤ L y + 1 :=
    fun {_ _} h => capLevel_lip G rho lev (a + M) (fun {_ _} h => hlip h) h
  have hlow : ∀ ⦃x y : W⦄, K.Adj x y →
      capRho rho lev (a + M) x = capRho rho lev (a + M) y → L x < a :=
    fun {_ _} h he => cap_defect_low G rho lev a (a + M) D (by omega)
      (fun {_ _} h hx hy he => hcollar h hx hy he) h he
  have hcard : (X.image L).card < (Finset.Icc a (a + M)).card := by
    have hi := Finset.card_image_le (s := X) (f := L)
    rw [Nat.card_Icc]
    omega
  obtain ⟨j, hj, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨haj, hjr⟩ := Finset.mem_Icc.mp hj
  have hmissing {x : W} (hx : x ∈ X) : L x ≠ j := by
    intro he
    exact hjnot (Finset.mem_image.mpr ⟨x, hx, he⟩)
  let A : Set (X : Set W) := {x | L x.val < j}
  have hsep : ∀ ⦃x y : (X : Set W)⦄, (K.induce (X : Set W)).Adj x y →
      (x ∈ A ↔ y ∈ A) := by
    intro x y h
    change L x.val < j ↔ L y.val < j
    have hxy : L x.val ≤ L y.val + 1 := hL h
    have hyx : L y.val ≤ L x.val + 1 := hL h.symm
    have hxj := hmissing x.property
    have hyj := hmissing y.property
    omega
  have hout : ∀ ⦃x y : (X : Set W)⦄, (K.induce (X : Set W)).Adj x y → x ∉ A →
      capRho rho lev (a + M) x.val ≠ capRho rho lev (a + M) y.val := by
    intro x y h hx he
    exact hx (lt_of_lt_of_le (hlow h he) haj)
  have hb := beta_le_induce_of_separated (K.induce (X : Set W)) A
    (capRho rho lev (a + M) ∘ Subtype.val)
    (fun {_ _} h => hsep h) (fun {_ _} h hx => hout h hx)
  have hleft (x : A) : ∃ v : {v : V // lev v ≤ a + M}, x.val.val = Sum.inl v := by
    cases h : x.val.val with
    | inl v => exact ⟨v, rfl⟩
    | inr b =>
      have hx : L x.val.val < j := x.property
      rw [h] at hx
      change a + M + 1 < j at hx
      omega
  choose left hleft using hleft
  let Y : Finset V := Finset.univ.image (fun x : A => (left x).val)
  have hYcard : Y.card ≤ X.card := by
    calc
      Y.card ≤ (Finset.univ : Finset A).card := Finset.card_image_le
      _ = Fintype.card A := Finset.card_univ
      _ ≤ Fintype.card (X : Set W) :=
        Fintype.card_le_of_injective (fun x : A => x.val) Subtype.val_injective
      _ = X.card := by simp
  let f : A → (Y : Set V) := fun x => ⟨(left x).val, by
    change (left x).val ∈ Y
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    rw [hleft x, hleft y]
    apply congrArg Sum.inl
    exact Subtype.ext (congrArg (fun z : (Y : Set V) => z.val) h)
  have hmap : ∀ ⦃x y : A⦄, ((K.induce (X : Set W)).induce A).Adj x y →
      (G.induce (Y : Set V)).Adj (f x) (f y) := by
    intro x y h
    change G.Adj (left x).val (left y).val
    change K.Adj x.val.val y.val.val at h
    rw [hleft x, hleft y] at h
    exact h
  exact ⟨Y, hYcard, hb.trans (beta_map_le _ _ f hf (fun {_ _} h => hmap h))⟩

end E74
