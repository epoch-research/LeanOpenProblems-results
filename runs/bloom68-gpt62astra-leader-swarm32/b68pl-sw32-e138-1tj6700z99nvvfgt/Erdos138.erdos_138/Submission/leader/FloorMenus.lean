import Submission.OrbitTemplates

/-! # Floor trajectory menus with integer residues and paired coordinate tuples -/
namespace E138

/-- Common scalar menu for all `⌊A + t B⌋` words modulo `S`, with integer outputs. -/
theorem scalar_floor_templates (k S : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ T : Finset (Fin k → ℤ), T.card ≤ k*S*(2*k*k*S+1) ∧
      ∀ A B : ℝ, (fun t : Fin k => ⌊A + t.val*B⌋ % (S:ℤ)) ∈ T := by
  classical
  obtain ⟨W, hW, hT⟩ := Erdos138.OrbitTemplates.saw_templates k S hk hs
  let lift (w : Fin k → ℕ) (t : Fin k) : ℤ := w t
  refine ⟨W.image lift, Finset.card_image_le.trans hW, ?_⟩
  intro A B
  refine Finset.mem_image.mpr ⟨_, hT A B, ?_⟩
  funext t
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hs.ne' : (S:ℤ) ≠ 0))

/-- Common menu for `m` independent coordinate slopes/intercepts with integer outputs. -/
theorem vector_floor_templates (k S m : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ T : Finset (Fin k → Fin m → ℤ), T.card ≤ (k*S*(2*k*k*S+1))^m ∧
      ∀ A B : Fin m → ℝ, (fun (t : Fin k) (i : Fin m) => ⌊A i + t.val*B i⌋ % (S:ℤ)) ∈ T := by
  classical
  obtain ⟨W,hW,hAll⟩ := scalar_floor_templates k S hk hs
  refine ⟨(Fintype.piFinset (fun _ : Fin m => W)).image (fun fs (t:Fin k) (i:Fin m) => fs i t),
    Finset.card_image_le.trans ?_, ?_⟩
  · simpa using (Nat.pow_le_pow_left hW m)
  · intro A B
    exact Finset.mem_image.mpr ⟨_, Fintype.mem_piFinset.mpr (fun i => hAll (A i) (B i)), rfl⟩

/-- A pair of coordinate-vector words observed simultaneously, e.g. at two scales. -/
theorem joint_floor_templates (k S m : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ T : Finset (Fin k → (Fin m → ℤ) × (Fin m → ℤ)), T.card ≤ (k*S*(2*k*k*S+1))^(2*m) ∧
      ∀ A B C D : Fin m → ℝ, (fun t : Fin k =>
        (fun i : Fin m => ⌊A i + t.val*B i⌋ % (S:ℤ), fun i : Fin m => ⌊C i + t.val*D i⌋ % (S:ℤ))) ∈ T := by
  classical
  obtain ⟨W,hW,hAll⟩ := vector_floor_templates k S m hk hs
  refine ⟨(W ×ˢ W).image (fun ww t => (ww.1 t,ww.2 t)), Finset.card_image_le.trans ?_, ?_⟩
  · simpa only [Finset.card_product, two_mul, pow_add] using Nat.mul_le_mul hW hW
  · intro A B C D
    exact Finset.mem_image.mpr ⟨(_, _), Finset.mem_product.mpr ⟨hAll A B, hAll C D⟩, rfl⟩

/-- Same paired menu, using natural residue representatives. -/
theorem joint_floor_nat_templates (k S m : ℕ) (hk : 0<k) (hs : 0<S) :
    ∃ T : Finset (Fin k → (Fin m → ℕ) × (Fin m → ℕ)), T.card ≤ (k*S*(2*k*k*S+1))^(2*m) ∧
      ∀ A B C D : Fin m → ℝ, (fun t : Fin k =>
        (fun i : Fin m => (⌊A i + t.val*B i⌋ % (S:ℤ)).toNat,
          fun i : Fin m => (⌊C i + t.val*D i⌋ % (S:ℤ)).toNat)) ∈ T := by
  classical
  obtain ⟨T,hT,hAll⟩ := joint_floor_templates k S m hk hs
  let reduce (w : Fin k → (Fin m → ℤ) × (Fin m → ℤ)) (t : Fin k) :=
    (fun i : Fin m => ((w t).1 i).toNat, fun i : Fin m => ((w t).2 i).toNat)
  exact ⟨T.image reduce, Finset.card_image_le.trans hT,
    fun A B C D => Finset.mem_image.mpr ⟨_, hAll A B C D, rfl⟩⟩

end E138
