import Submission.WireTransfer.Trial

/-!
# A finite second moment for the terminal key

A pair of trials with the same terminal key has common `X,Y,h,r,U,V`, but the two
`Z` labels can differ. With `Z` fixed, the second frame has at most `|P|*q`
possibilities. With the two `Z` labels distinct, only `X,Y` need be pinned in the
second frame: the two `Z` labels force the shared line `h`, on which `U` must lie.
Only the incidences in `UZDefined` are needed; no terminal meet is assumed to exist.
-/

namespace Erdos713.WT.Plane

private theorem card_sigma_le_mul {α : Type*} [Fintype α] {β : α → Type*}
    [∀ i, Finite (β i)] {K : ℕ} (h : ∀ i, Nat.card (β i) ≤ K) :
    Nat.card (Σ i, β i) ≤ Nat.card α * K := by
  rw [Nat.card_sigma]
  simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul] using
    Finset.sum_le_card_nsmul Finset.univ (fun i => Nat.card (β i)) K (fun i _ => h i)

/-- Finite Cauchy--Schwarz for a map: its ordered equal-image pairs are exactly
pairs of elements from a common fiber. This also covers an empty target. -/
private theorem sq_card_le_card_mul_pairs {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α ^ 2 ≤ Nat.card β * Nat.card {ab : α × α // f ab.1 = f ab.2} := by
  let fib := fun k : β => {a // f a = k}
  let e : (Σ k, fib k × fib k) ≃ {ab : α × α // f ab.1 = f ab.2} := {
    toFun := fun ⟨_,a,b⟩ => ⟨(a.1,b.1), a.2.trans b.2.symm⟩
    invFun := fun ⟨⟨a,b⟩,h⟩ => ⟨f a, ⟨a,rfl⟩, ⟨b,h.symm⟩⟩
    left_inv := by rintro ⟨_,⟨a,rfl⟩,⟨b,h⟩⟩; rfl
    right_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl }
  calc
    Nat.card α ^ 2 = (∑ k : β, Nat.card (fib k)) ^ 2 := by
      rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]
    _ ≤ Nat.card β * ∑ k : β, Nat.card (fib k) ^ 2 := by
      simpa only [Finset.card_univ, Nat.cast_id, ← Nat.card_eq_fintype_card] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => Nat.card (fib k)))
    _ = _ := by rw [← Nat.card_congr e, Nat.card_sigma]; simp only [Nat.card_prod, sq]

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

private abbrev XYFiber (F : Frame G.I) :=
  {H : Frame G.I // H.pt 4 = F.pt 4 ∧ H.pt 5 = F.pt 5}

private abbrev XYZFiber (F : Frame G.I) :=
  {H : Frame G.I // H.pt 4 = F.pt 4 ∧ H.pt 5 = F.pt 5 ∧ H.pt 6 = F.pt 6}

/-- The last three labels are `r,U,V`, shared between the two samples. -/
private abbrev EqualZCode := Σ F : Frame G.I, G.XYZFiber F × (P × P × P)

/-- In the distinct-`Z` case the join of the two `Z` labels is the shared `h`.
Record `U` in its row, then `r,V` freely. -/
private abbrev RowLabels (F H : Frame G.I) :=
  {u // G.I u (G.projJoin (F.pt 6) (H.pt 6))} × P × P

private abbrev DistinctZCode := Σ F : Frame G.I, Σ H : G.XYFiber F, G.RowLabels F H.1

private abbrev KeyPairs := {ab : G.Trial × G.Trial //
  G.UZDefined ab.1 ∧ G.UZDefined ab.2 ∧ G.trialKey ab.1 = G.trialKey ab.2}

private def readKeyPair : G.EqualZCode ⊕ G.DistinctZCode → G.Trial × G.Trial
  | .inl ⟨F,H,r,u,v⟩ => ((F,r,u,v), (H.1,r,u,v))
  | .inr ⟨F,H,u,r,v⟩ => ((F,r,u.1,v), (H.1,r,u.1,v))

private theorem keyPair_has_code (c : G.KeyPairs) :
    ∃ w, G.readKeyPair w = c.1 := by
  rcases c with ⟨⟨⟨F,r,u,v⟩,⟨H,r',u',v'⟩⟩, hF, hH, hk⟩
  simp only [trialKey, Prod.mk.injEq] at hk
  obtain ⟨hx, hy, hh, rfl, rfl, rfl⟩ := hk
  by_cases hz : F.pt 6 = H.pt 6
  · exact ⟨.inl ⟨F, ⟨H,hx.symm,hy.symm,hz.symm⟩, r,u,v⟩, rfl⟩
  · have hzH : G.I (H.pt 6) (Trial.h G (F,r,u,v)) := hh ▸ hH.2
    have hj := G.projJoin_eq hz hF.2 hzH
    exact ⟨.inr ⟨F, ⟨H,hx.symm,hy.symm⟩, ⟨u,hj ▸ hF.1⟩, r,v⟩, rfl⟩

private theorem frame_card_le : Nat.card (Frame G.I) ≤ (Fintype.card P)^4 := by
  let corners := fun (F : Frame G.I) (c : Fin 4) => F.pt (corner c)
  have inj : Function.Injective corners := fun _ _ he => G.eq_of_corners (congrFun he)
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := P)] using
    Nat.card_le_card_of_injective corners inj

private theorem card_equalZCode_le : Nat.card G.EqualZCode ≤ (Fintype.card P)^8 * q := by
  let n := Fintype.card P
  have h (F : Frame G.I) : Nat.card (G.XYZFiber F × (P × P × P)) ≤ (n*q) * (n*(n*n)) := by
    simp only [Nat.card_prod, Nat.card_eq_fintype_card (α := P)]
    exact Nat.mul_le_mul_right _ (G.card_xyz_le (F.pt 4) (F.pt 5) (F.pt 6))
  calc
    Nat.card G.EqualZCode ≤ Nat.card (Frame G.I) * ((n*q) * (n*(n*n))) := card_sigma_le_mul h
    _ ≤ n^4 * ((n*q) * (n*(n*n))) := Nat.mul_le_mul_right _ G.frame_card_le
    _ = n^8 * q := by ring

private theorem card_distinctZCode_le : Nat.card G.DistinctZCode ≤ (Fintype.card P)^6 * q^5 := by
  classical
  let n := Fintype.card P
  have row (F : Frame G.I) (H : G.XYFiber F) : Nat.card (G.RowLabels F H.1) ≤ q * (n*n) := by
    simp only [RowLabels, Nat.card_prod, Nat.card_eq_fintype_card (α := P)]
    exact Nat.mul_le_mul_right _ (G.line_cap _)
  have h (F : Frame G.I) : Nat.card (Σ H : G.XYFiber F, G.RowLabels F H.1) ≤ q^4 * (q*(n*n)) :=
    (card_sigma_le_mul (row F)).trans (Nat.mul_le_mul_right _ (G.card_xy_le (F.pt 4) (F.pt 5)))
  calc
    Nat.card G.DistinctZCode ≤ Nat.card (Frame G.I) * (q^4 * (q*(n*n))) := card_sigma_le_mul h
    _ ≤ n^4 * (q^4 * (q*(n*n))) := Nat.mul_le_mul_right _ G.frame_card_le
    _ = n^6 * q^5 := by ring

/-- Ordered equal-key pairs, without a size assumption on the ambient label type.
The two terms count the equal-`Z` and distinct-`Z` cases, respectively. -/
theorem card_key_pairs_le_size :
    Nat.card {ab : G.Trial × G.Trial //
      G.UZDefined ab.1 ∧ G.UZDefined ab.2 ∧ G.trialKey ab.1 = G.trialKey ab.2} ≤
        (Fintype.card P)^8 * q + (Fintype.card P)^6 * q^5 := by
  choose code read using G.keyPair_has_code
  have inj : Function.Injective code := fun a b he =>
    Subtype.ext ((read a).symm.trans ((congrArg G.readKeyPair he).trans (read b)))
  calc
    Nat.card G.KeyPairs ≤ Nat.card (G.EqualZCode ⊕ G.DistinctZCode) :=
      Nat.card_le_card_of_injective code inj
    _ ≤ _ := by rw [Nat.card_sum]; exact Nat.add_le_add G.card_equalZCode_le G.card_distinctZCode_le

/-- The second moment of the terminal key counts ordered collisions of defined trials. -/
theorem card_key_pairs_le (hn : Fintype.card P ≤ q^2) :
    Nat.card {ab : G.Trial × G.Trial //
      G.UZDefined ab.1 ∧ G.UZDefined ab.2 ∧ G.trialKey ab.1 = G.trialKey ab.2} ≤ 2*q^17 :=
  G.card_key_pairs_le_size.trans <| calc
    _ ≤ (q^2)^8*q + (q^2)^6*q^5 := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 8))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 6))
    _ = 2*q^17 := by ring

/-- Terminal key test for any set of keys. Restrict the key map to trials passing
the test, then forget the restriction on both trials when bounding its collisions. -/
theorem card_key_test_sq_le (hn : Fintype.card P ≤ q^2) (B : Set (TKey P)) :
    Nat.card {a : G.Trial // G.UZDefined a ∧ G.trialKey a ∈ B} ^ 2 ≤ Nat.card B * (2*q^17) := by
  classical
  let A := {a : G.Trial // G.UZDefined a ∧ G.trialKey a ∈ B}
  let f : A → B := fun a => ⟨G.trialKey a.1, a.2.2⟩
  let forget : {ab : A × A // f ab.1 = f ab.2} → G.KeyPairs := fun ab =>
    ⟨(ab.1.1.1, ab.1.2.1), ab.1.1.2.1, ab.1.2.2.1, congrArg Subtype.val ab.2⟩
  have inj : Function.Injective forget := by
    intro a b he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))
  exact (sq_card_le_card_mul_pairs f).trans <| Nat.mul_le_mul_left _ <|
    (Nat.card_le_card_of_injective forget inj).trans (G.card_key_pairs_le hn)

end Erdos713.WT.Plane
