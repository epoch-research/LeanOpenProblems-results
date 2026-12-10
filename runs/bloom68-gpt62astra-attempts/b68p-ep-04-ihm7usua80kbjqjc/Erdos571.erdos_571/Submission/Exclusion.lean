import Submission.PolySpec
import Submission.ExclSample
import Submission.ExclGrid

/-! # Exclusion of a large clean power

Fix one nonroot slot. Distinct values of one coordinate at that slot lift to
distinct petals, in any specified order. Thus the projection relation for a
sample gives a grid bound for each coordinate of the entire power. Together
with the host side bit, these coordinates distinguish all the petals.
-/

namespace E571.Poly

open Fintype Finset MvPolynomial Function ExclusionProof

private def relabel (F : Rooted) {t : ℕ} (ρ : Sample F ↪ Fin t) :
    (sampleShape F).V ↪ (F.power t).V :=
  (Embedding.refl F.Root).sumMap (ρ.prodMap (Embedding.refl F.Inn))

private theorem relabel_lift (F : Rooted) {t : ℕ} (ρ : Sample F ↪ Fin t) (s : Sample F)
    (x : F.Root ⊕ F.Inn) : relabel F ρ (liftV s x) = liftV (ρ s) x := by
  cases x <;> rfl

/-- Pull an ordered tuple back to a common-root sample with its original edge labels. -/
private theorem sample_of_tuple (F : Rooted) {t : ℕ} {L : Type} [Field L] {c : Coeff F → L}
    (g : (F.power t).graph.Copy (host c)) (u : F.Inn) (i : F.E) (v : Sample F → L)
    (hv : ∀ s, ∃ k : Fin t, coords (g (.inr (k,u))) i = v s) (hinj : Injective v) :
    ∃ f : (sampleShape F).V ↪ (F.E → L) ⊕ (F.E → L),
      (∀ z, (host c).Adj (f ((sampleShape F).left z)) (f ((sampleShape F).right z))) ∧
      (fun s : Sample F => coords (f (.inr (s,u))) i) = v := by
  choose k hk using hv
  let ρ : Sample F ↪ Fin t := ⟨k, fun {a b} hab => hinj (by rw [← hk a, ← hk b, hab])⟩
  refine ⟨(relabel F ρ).trans g.toEmbedding, ?_, funext hk⟩
  intro z
  change (host c).Adj (g (relabel F ρ (liftV z.1 (F.left z.2))))
    (g (relabel F ρ (liftV z.1 (F.right z.2))))
  rw [relabel_lift, relabel_lift]
  apply g.toHom.map_adj
  exact Or.inl ⟨(ρ z.1, z.2), rfl, rfl⟩

private theorem eq_of_side_coords {U : Type} {v w : U ⊕ U}
    (hs : v.isRight = w.isRight) (hc : coords v = coords w) : v = w := by
  cases v <;> cases w <;> simp_all [coords]

/-- Count vertices by their side bit and their vector of realized coordinates. -/
private theorem card_le_twice_pow {B L : Type} [Fintype B] {t D : ℕ}
    (w : Fin t → (B → L) ⊕ (B → L)) (hw : Injective w) (U : B → Finset L)
    (hm : ∀ k i, coords (w k) i ∈ U i) (hb : ∀ i, (U i).card ≤ D) :
    t ≤ 2 * D ^ card B := by
  classical
  let code (k : Fin t) : Bool × ((i : B) → ↥(U i)) :=
    ((w k).isRight, fun i => ⟨coords (w k) i, hm k i⟩)
  have he : Injective code := by
    intro j k h
    apply hw
    apply eq_of_side_coords (congrArg Prod.fst h)
    exact funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.snd h) i)
  calc
    t = card (Fin t) := (Fintype.card_fin _).symm
    _ ≤ card (Bool × ((i : B) → ↥(U i))) := card_le_of_injective code he
    _ = 2 * ∏ i, (U i).card := by simp [Fintype.card_pi]
    _ ≤ 2 * ∏ _i : B, D := Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun i _ => hb i)
    _ = _ := by simp

/-- Assuming the projection bound, one nonzero polynomial in the table coefficients
excludes a fixed clean power over every field with a `ZMod 2`-algebra structure. -/
theorem exclusion (h : Projection) (F : Rooted) (hi : 0 < Fintype.card F.Inn)
    (he : 0 < Fintype.card F.E) : Exclusion F := by
  classical
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp hi
  choose P hP hrel using sample_relation h F u
  choose Q d hQ hgrid using fun i => coordinate_bound (P i) (hP i)
  have hE : (univ : Finset F.E).Nonempty := Finset.card_pos.mp (by simpa using he)
  let D := univ.sup' hE d
  let t := 2 * D ^ card F.E + 1
  refine ⟨t, Nat.succ_pos _, ∏ i, Q i, Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i), ?_⟩
  intro L _ _ c hn
  change aeval c (∏ i, Q i) ≠ 0 at hn
  rw [map_prod, Finset.prod_ne_zero_iff] at hn
  rintro ⟨g⟩
  let w (k : Fin t) := g (.inr (k,u))
  let U (i : F.E) : Finset L := univ.image (fun k => coords (w k) i)
  have hU (i : F.E) : (U i).card ≤ D := by
    apply Finset.le_sup'_of_le d (mem_univ i)
    apply hgrid i c (hn i (mem_univ i)) (U i)
    intro v hv hinj
    have hs (s : Sample F) : ∃ k : Fin t, coords (w k) i = v s := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hv s)
      exact ⟨k, hk⟩
    obtain ⟨f, hf, hkey⟩ := sample_of_tuple F g u i v hs hinj
    rw [← hkey]
    exact hrel i c f hf
  have hw : Injective w := by
    intro j k h
    exact congrArg Prod.fst (Sum.inr.inj (g.injective h))
  have hbound := card_le_twice_pow w hw U (fun k i => mem_image_of_mem _ (mem_univ k)) hU
  exact Nat.not_succ_le_self _ hbound

end E571.Poly
