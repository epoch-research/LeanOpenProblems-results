import Submission.CTPower

/-! The one-root one-edge base. At least `t` neighbors give the whole star
in either the ordinary host or the properly colored host, in the latter with
the center determining the global swap. -/
namespace E571.CT
open SimpleGraph Function Finset
noncomputable section

def seed : Template where
  R := Unit
  I := Unit
  E := Unit
  D := { fst := fun _ ↦ .inl (), snd := fun _ ↦ .inr (), col := Sum.elim (fun _ ↦ false) (fun _ ↦ true)
         diff := fun _ ↦ by decide, uniq := fun _ _ _ ↦ Subsingleton.elim .. }
  touch := fun _ ↦ .inr ⟨(),rfl⟩

private theorem star {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {t : ℕ} (v : W) (h : t ≤ G.degree v) : ∃ z : seed.PV t ↪ W, (∀ r, z (.inl r) = v) ∧
      (∀ i u, G.Adj v (z (.inr (i,u)))) := by
  classical
  obtain ⟨f,hf⟩ := Embedding.exists_of_card_le_finset (α := Fin t) (s := G.neighborFinset v) (by simpa using h)
  have adj (i : Fin t) : G.Adj v (f i) := (G.mem_neighborFinset v _).mp (hf ⟨i,rfl⟩)
  let leaves (p : Fin t × Unit) := f p.1
  have hi : Injective leaves := fun _ _ eq ↦ Prod.ext (f.injective eq) (Subsingleton.elim ..)
  let center (_ : Unit) := v
  exact ⟨⟨Sum.elim center leaves, (show Injective center from fun _ _ _ ↦ Subsingleton.elim ..).sumElim hi
    (fun _ p ↦ (adj p.1).ne)⟩,fun _ ↦ rfl,fun i _ ↦ adj i⟩

private theorem count {W : Type} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    {t : ℕ} (h : ∀ v, G.degree v ≤ t) :
    (G.edgeFinset.card:ℝ) ≤ (t:ℝ)*(Fintype.card W:ℝ)^(1+(0:ℝ)) := by
  have hs : ∑ v, G.degree v ≤ ∑ _ : W, t := sum_le_sum fun v _ ↦ h v
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_const, card_univ, nsmul_eq_mul] at hs
  change 2 * G.edgeFinset.card ≤ Fintype.card W * t at hs
  simp only [add_zero,Real.rpow_one]
  exact_mod_cast (show G.edgeFinset.card ≤ t * Fintype.card W by rw [Nat.mul_comm]; omega)

theorem seed_bounds : seed.Bounds 0 := by
  intro t _
  constructor
  · refine ⟨t, ?_⟩
    intro W _ G _ hf
    apply count G
    intro v; by_contra! hv
    obtain ⟨z,hz,he⟩ := star G v hv.le
    exact hf ((seed.power t).copy z (fun p ↦ (hz ()).symm ▸ he p.1 ()))
  · refine ⟨t, ?_⟩
    intro W _ G _ c hc hf
    apply count G
    intro v; by_contra! hv
    obtain ⟨z,hz,he⟩ := star G v hv.le
    apply hf
    apply (seed.power t).fits z (fun p ↦ (hz ()).symm ▸ he p.1 ()) (c v)
    rintro (r|⟨i,u⟩)
    · change c (z (.inl r)) = (c v ^^ false); rw [hz,Bool.xor_false]
    · change c (z (.inr (i,u))) = (c v ^^ true)
      rw [Bool.xor_true]; exact Bool.eq_not_of_ne (hc (he i u)).symm

end
end E571.CT
