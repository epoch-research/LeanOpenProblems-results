import Submission.GridDefs
import Submission.PolyRamsey

/-!
# Triangular vector grids

Build the grid from the last level back to the first. The finite set of positions
of a tail grid includes its centers as well as its translates. Thus one polynomial
van der Waerden choice at the head can handle every continuation.
-/

namespace Erdos172.Grid
namespace VectorAux

/-- The head map has zero anchor on inactive coordinates. Mask these coordinates
in the coloring, so that on supported inputs we can use the exponent `w x`
even though the exponents in `polyVDW` are strictly positive. -/
private lemma headChoices (X K : Type) [Fintype X] [Fintype K]
    (w : X → ℕ) (D : Finset (X → ℤ)) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (u : H → ℕ) (a : H → X → ℤ),
      (∀ h, 0 < u h) ∧ (∀ h x, w x = 0 → a h x = 0) ∧
      ∀ c : (X → ℤ) → K, ∃ h, ∀ z ∈ D, (∀ x, w x = 0 → z x = 0) →
        c (a h) = c (fun x ↦ a h x + z x * (u h : ℤ) ^ w x) := by
  let mask : (X → ℤ) → X → ℤ := fun z x ↦ if w x = 0 then 0 else z x
  obtain ⟨H, hH, hne, u, a, hu, hm⟩ := polyVDW X K (fun x ↦ w x - 1) D
  refine ⟨H, hH, hne, u, fun h ↦ mask (a h), hu, ?_, ?_⟩
  · intro h x hx
    simp [mask, hx]
  · intro c
    obtain ⟨h, hh⟩ := hm (fun z ↦ c (mask z))
    refine ⟨h, ?_⟩
    intro z hz hz0
    refine (hh z hz).trans (congrArg c ?_)
    funext x
    by_cases hx : w x = 0
    · simp [mask, hx, hz0 x hx]
    · simp [mask, hx, Nat.sub_add_cancel (Nat.pos_of_ne_zero hx)]

/-- Strengthen the claim by requiring all centers to vanish on coordinates
that are inactive from the start. -/
private lemma stronger (n : ℕ) (X K : Type) [Fintype X] [Fintype K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : ℕ → E → ℕ)
      (b : (ℕ → E) → X → ℤ) (D : Finset (X → ℤ)),
      (∀ i e, 0 < t i e) ∧
      (∀ r x, w 0 x = 0 → b r x = 0) ∧
      (∀ (i : ℕ), i ≤ n → ∀ r s, Same i r s → ∀ x, i = n ∨ w i x = 0 → b r x = b s x) ∧
      (∀ r, b r ∈ D ∧ ∀ v ∈ S, (fun x ↦ b r x + v x * scale n w (fun i ↦ t i (r i)) x) ∈ D) ∧
      (∀ i < n, ∀ (r : ℕ → E) (c : (X → ℤ) → K), ∃ e : E,
        ∀ s, Same i r s → s i = e → ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
        c (b s) = c (fun x ↦ b s x + v x * scale n w (fun l ↦ t l (s l)) x)) := by
  classical
  induction n generalizing w with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ ↦ 1, fun _ ↦ 0, insert 0 S,
      fun _ _ ↦ zero_lt_one, fun _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl, ?_, ?_⟩
    · intro r
      refine ⟨Finset.mem_insert_self .., ?_⟩
      intro v hv
      simpa [scale] using (show v ∈ insert 0 S from Finset.mem_insert_of_mem hv)
    · intro i hi
      exact (Nat.not_lt_zero i hi).elim
  | succ n ih =>
    let w' : ℕ → X → ℕ := fun i ↦ w (i + 1)
    have hw' : ∀ i j, i ≤ j → ∀ x, w' i x = 0 → w' j x = 0 :=
      fun i j hij ↦ hw _ _ (Nat.succ_le_succ hij)
    obtain ⟨T, hT, hneT, t, b, D, ht, hz, hp, hD, hm⟩ := ih w' hw'
    obtain ⟨H, hH, hneH, u, a, hu, ha, hh⟩ := headChoices X K (w 0) D
    -- Use the same product alphabet at every level; only the first component
    -- at level zero and the second components thereafter are read.
    let tail : (ℕ → H × T) → ℕ → T := fun r i ↦ (r (i + 1)).2
    let t' : ℕ → H × T → ℕ
      | 0, e => u e.1
      | i + 1, e => t i e.2
    let F : H → (X → ℤ) → X → ℤ := fun h z x ↦ a h x + z x * (u h : ℤ) ^ w 0 x
    let b' : (ℕ → H × T) → X → ℤ := fun r ↦ F (r 0).1 (b (tail r))
    let D' := ((Finset.univ : Finset H) ×ˢ D).image (fun p ↦ F p.1 p.2)
    have hmem (h : H) {z : X → ℤ} (hzd : z ∈ D) : F h z ∈ D' :=
      Finset.mem_image.mpr ⟨(h, z), Finset.mem_product.mpr ⟨Finset.mem_univ _, hzd⟩, rfl⟩
    have htail0 (r : ℕ → H × T) (x : X) (hx : w 0 x = 0) : b (tail r) x = 0 :=
      hz _ x (hw 0 1 (Nat.zero_le _) x hx)
    have hzero (r : ℕ → H × T) (x : X) (hx : w 0 x = 0) : b' r x = 0 := by
      simp [b', F, ha (r 0).1 x hx, htail0 r x hx]
    have hprefix {i : ℕ} {r s : ℕ → H × T} (hrs : Same (i + 1) r s) :
        (r 0).1 = (s 0).1 ∧ Same i (tail r) (tail s) :=
      ⟨congrArg Prod.fst (hrs 0 (Nat.zero_lt_succ i)),
        fun k hk ↦ congrArg Prod.snd (hrs _ (Nat.succ_lt_succ hk))⟩
    -- Both the center and its translate are images under the same head map.
    have hshift (r : ℕ → H × T) (v : X → ℤ) :
        (fun x ↦ b' r x + v x * scale (n + 1) w (fun l ↦ t' l (r l)) x) =
          F (r 0).1 (fun x ↦ b (tail r) x + v x * scale n w' (fun l ↦ t l (tail r l)) x) := by
      funext x
      have hs : scale (n + 1) w (fun l ↦ t' l (r l)) x =
          scale n w' (fun l ↦ t l (tail r l)) x * (u (r 0).1 : ℤ) ^ w 0 x :=
        Finset.prod_range_succ' (fun l ↦ (t' l (r l) : ℤ) ^ w l x) n
      rw [hs]
      simp only [b', F, add_mul, mul_assoc, add_assoc]
    refine ⟨H × T, inferInstance, inferInstance, t', b', D', ?_, hzero, ?_, ?_, ?_⟩
    · rintro (_ | i) e
      · exact hu e.1
      · exact ht i e.2
    · intro i hi r s hrs x hx
      cases i with
      | zero =>
        have hx0 := hx.resolve_left (ne_of_lt (Nat.zero_lt_succ n))
        exact (hzero r x hx0).trans (hzero s x hx0).symm
      | succ i =>
        obtain ⟨h0, htail⟩ := hprefix hrs
        have he := hp i (Nat.le_of_succ_le_succ hi) _ _ htail x (hx.imp_left Nat.succ.inj)
        simp only [b', F, h0, he]
    · intro r
      refine ⟨hmem _ (hD (tail r)).1, ?_⟩
      intro v hv
      rw [hshift]
      exact hmem _ ((hD (tail r)).2 v hv)
    · intro i hi r c
      cases i with
      | zero =>
        -- Compare the two tail positions through the common anchor color.
        obtain ⟨h, hgood⟩ := hh c
        refine ⟨(h, (r 0).2), ?_⟩
        intro s _ hs v hv hv0
        have hs0 : (s 0).1 = h := congrArg Prod.fst hs
        rw [hshift]
        change c (F (s 0).1 (b (tail s))) = _
        rw [hs0]
        refine (hgood _ (hD (tail s)).1 (htail0 s)).symm.trans
          (hgood _ ((hD (tail s)).2 v hv) ?_)
        intro x hx
        simp [htail0 s x hx, hv0 x hx]
      | succ i =>
        -- At later levels the prefix fixes the head map. Pull back the coloring.
        obtain ⟨e, he⟩ := hm i (Nat.lt_of_succ_lt_succ hi) (tail r) (fun z ↦ c (F (r 0).1 z))
        refine ⟨((r 0).1, e), ?_⟩
        intro s hrs hs v hv hv0
        obtain ⟨h0, htail⟩ := hprefix hrs
        rw [hshift]
        change c (F (s 0).1 (b (tail s))) = _
        rw [← h0]
        exact he (tail s) htail (congrArg Prod.snd hs) v hv hv0

end VectorAux

/-- A finite menu of positive steps and centers supporting a color-preserving
choice at each level, uniformly over the subsequent choices. -/
theorem vector (n : ℕ) (X K : Type) [Fintype X] [Fintype K]
    (w : ℕ → X → ℕ) (hw : ∀ i j, i ≤ j → ∀ x, w i x = 0 → w j x = 0)
    (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : ℕ → E → ℕ)
      (b : (ℕ → E) → X → ℤ) (D : Finset (X → ℤ)),
      (∀ i e, 0 < t i e) ∧
      (∀ (i : ℕ), i ≤ n → ∀ r s, Same i r s → ∀ x, i = n ∨ w i x = 0 → b r x = b s x) ∧
      (∀ r, b r ∈ D ∧ ∀ v ∈ S, (fun x ↦ b r x + v x * scale n w (fun i ↦ t i (r i)) x) ∈ D) ∧
      (∀ i < n, ∀ (r : ℕ → E) (c : (X → ℤ) → K), ∃ e : E,
        ∀ s, Same i r s → s i = e → ∀ v ∈ S, (∀ x, w i x = 0 → v x = 0) →
        c (b s) = c (fun x ↦ b s x + v x * scale n w (fun l ↦ t l (s l)) x)) := by
  obtain ⟨E, hE, hne, t, b, D, ht, -, hrest⟩ := VectorAux.stronger n X K w hw S
  exact ⟨E, hE, hne, t, b, D, ht, hrest⟩

end Erdos172.Grid
