import Submission.Pattern

/-!
# Counting stationary jet witnesses

Stratify the directions by their vertex support in each copy of the pattern. Within a
stratum, Hermite interpolation gives an exact polynomial fiber size. Balance ensures that
the cost of its scalar constraints pays for all choices of placements and directions.
-/

namespace Erdos571.Pattern

open MvPolynomial

variable {R U E K L : Type*} (T : Pattern R U E)

/-- The point coordinates are precisely the corresponding coordinates of the packed endpoints. -/
private theorem pt_eq_pack (r : R → E → K) (x : L → U × E → K) (l : L) (e : E)
    (j : Bool) (c : E) :
    T.pt r (x l) e (j, c) = pack r x (atCopy l (T.endpt e j)) c := by
  cases he : T.endpt e j <;> simp [pt, jetPoint, subs, pack, atCopy, he]

/-- With disjoint packed positions, different copy-edge pairs give different input points. -/
private theorem injective_edge_points (hdis : T.Distinct) (hfree : T.HasInternalEnd)
    (r : R → E → K) (x : L → U × E → K) (hx : Function.Injective (pack r x)) :
    Function.Injective (fun le : L × E => T.pt r (x le.1) le.2) := by
  rintro ⟨l, e⟩ ⟨l', e'⟩ heq
  have ends (j : Bool) : atCopy l (T.endpt e j) = atCopy l' (T.endpt e' j) := by
    apply hx
    funext c
    simpa only [← pt_eq_pack] using congrFun heq (j, c)
  have erase (m : L) (z : R ⊕ U) : Sum.map id Prod.snd (atCopy m z) = z := by
    cases z <;> rfl
  have ee : e = e' := by
    apply hdis
    funext j
    simpa only [erase] using congrArg (Sum.map id Prod.snd) (ends j)
  subst e'
  obtain ⟨j, u, hu⟩ := hfree e
  have ll : l = l' := by simpa [hu, atCopy] using ends j
  subst l'
  rfl

/-- Internal vertices with a nonzero direction in at least one coordinate. -/
private noncomputable def vertexSupport [Fintype U] [Zero K] (h : U × E → K) : Finset U := by
  classical
  exact Finset.univ.filter fun u => ∃ c, h (u, c) ≠ 0

private theorem mem_vertexSupport [Fintype U] [Zero K] (h : U × E → K) (u : U) :
    u ∈ vertexSupport h ↔ ∃ c, h (u, c) ≠ 0 := by
  classical
  simp [vertexSupport]

private theorem motion_ne_zero_iff [Fintype U] [Zero K] (r : R → E → K)
    (h : U × E → K) (e : E) : T.motion r h e ≠ 0 ↔ T.Incident (vertexSupport h) e := by
  classical
  constructor
  · intro hn
    obtain ⟨⟨j, c⟩, hj⟩ : ∃ i, T.motion r h e i ≠ 0 := by
      by_contra! hall
      exact hn (funext hall)
    cases he : T.endpt e j with
    | inl w => simp [motion, jetMotion, subs, he] at hj
    | inr u =>
      refine ⟨j, u, (mem_vertexSupport h u).2 ⟨c, ?_⟩, he⟩
      simpa [motion, jetMotion, subs, he] using hj
  · rintro ⟨j, u, hu, he⟩ hz
    obtain ⟨c, hc⟩ := (mem_vertexSupport h u).1 hu
    exact hc (by simpa [motion, jetMotion, subs, he] using congrFun hz (j, c))

/-- Directions of exactly the given support in each copy. -/
private abbrev SupportedDirs (E K : Type*) [Zero K] [Fintype U] (S : L → Finset U) :=
  {h : L → U × E → K // ∀ l, vertexSupport (h l) = S l}

private theorem card_active_motion [Fintype L] [Fintype U] [Finite E] [Zero K]
    (r : R → E → K) (S : L → Finset U) (h : SupportedDirs E K S) :
    Nat.card {le : L × E // T.motion r (h.val le.1) le.2 ≠ 0} =
      ∑ l, Nat.card {e : E // T.Incident (S l) e} := by
  have he (le : L × E) : T.motion r (h.val le.1) le.2 ≠ 0 ↔ T.Incident (S le.1) le.2 := by
    rw [T.motion_ne_zero_iff, h.property]
  rw [Nat.card_congr (Equiv.subtypeEquivRight he),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun l e => T.Incident (S l) e),
    Nat.card_sigma]

/-- Restricting to the supported vertices loses no information about the direction. -/
private theorem card_supportedDirs_le [Fintype L] [Fintype U] [Fintype E] [Fintype K] [Zero K]
    (S : L → Finset U) :
    Nat.card (SupportedDirs E K S) ≤ Fintype.card K ^ (Fintype.card E * ∑ l, (S l).card) := by
  classical
  let enc (h : SupportedDirs E K S) (l : L) (u : S l) (c : E) := h.val l (u.val, c)
  have hinj : Function.Injective enc := by
    intro h h' he
    apply Subtype.ext
    funext l ⟨u, c⟩
    by_cases hu : u ∈ S l
    · exact congrFun (congrFun (congrFun he l) ⟨u, hu⟩) c
    · have hz (d : SupportedDirs E K S) : d.val l (u, c) = 0 := by
        by_contra hn
        apply hu
        rw [← d.property l]
        exact (mem_vertexSupport _ _).2 ⟨c, hn⟩
      exact (hz h).trans (hz h').symm
  calc
    Nat.card (SupportedDirs E K S) ≤ Nat.card (∀ l, S l → E → K) :=
      Nat.card_le_card_of_injective enc hinj
    _ = ∏ l : L, (Fintype.card K ^ Fintype.card E) ^ (S l).card := by
      rw [Nat.card_pi]
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, ← pow_mul]

/-- A choice of disjoint positions and a direction in the indicated support stratum. -/
private abbrev Frame [Fintype U] [Zero K] (r : R → E → K) (S : L → Finset U) :=
  {x : L → U × E → K // Function.Injective (pack r x)} × SupportedDirs E K S

/-- The number of scalar constraints imposed on a polynomial family in a stratum. -/
private noncomputable def constraintCount [Fintype U] [Fintype E] [Fintype L] (S : L → Finset U) :=
  Fintype.card U * (Fintype.card L * Fintype.card E + ∑ l, Nat.card {e : E // T.Incident (S l) e})

private theorem card_frame_le [Fintype L] [Fintype U] [Fintype E] [Field K] [Fintype K]
    (hbal : T.Balanced) (r : R → E → K) (S : L → Finset U) :
    Nat.card (Frame r S) ≤ Fintype.card K ^ T.constraintCount S := by
  classical
  let a := Fintype.card U
  let b := Fintype.card E
  let q := Fintype.card K
  have hx : Nat.card {x : L → U × E → K // Function.Injective (pack r x)} ≤
      q ^ (a * (Fintype.card L * b)) := calc
    _ ≤ Nat.card (L → U × E → K) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by
      simp only [a, b, q, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, ← pow_mul]
      ac_rfl
  have hb : b * ∑ l, (S l).card ≤ a * ∑ l, Nat.card {e : E // T.Incident (S l) e} := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => hbal (S l)
  rw [Nat.card_prod]
  refine (Nat.mul_le_mul hx (card_supportedDirs_le S)).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right Fintype.card_pos
  rw [constraintCount, Nat.mul_add]
  exact Nat.add_le_add_left hb _

private abbrev FramePolys [Fintype U] [Fintype E] [Field K] (D : ℕ) (r : R → E → K)
    {S : L → Finset U} (f : Frame r S) (v : U → K) :=
  {P : U → restrictTotalDegree (Bool × E) K D // T.JetHits D r f.1.val f.2.val P v}

/-- For every frame in a stratum the Hermite fiber has the same multiplicative cost. -/
private theorem card_framePolys_mul [Fintype L] [Fintype U] [Fintype E] [Field K] [Fintype K]
    (hdis : T.Distinct) (hfree : T.HasInternalEnd) (D : ℕ)
    (hD : 2 * Fintype.card L * Fintype.card E + 1 ≤ D) (r : R → E → K) (S : L → Finset U)
    (f : Frame r S) (v : U → K) :
    Nat.card (T.FramePolys D r f v) * Fintype.card K ^ T.constraintCount S =
      Nat.card (U → restrictTotalDegree (Bool × E) K D) := by
  let p (le : L × E) := T.pt r (f.1.val le.1) le.2
  let m (le : L × E) := T.motion r (f.2.val le.1) le.2
  have cond (P : U → restrictTotalDegree (Bool × E) K D) : T.JetHits D r f.1.val f.2.val P v ↔
      ∀ i, (∀ le, eval (p le) (P i).val = v i) ∧ ∀ le, directionalEval (p le) (m le) (P i).val = 0 := by
    constructor
    · rintro ⟨hv, hd⟩ i
      exact ⟨fun le => hv i le.1 le.2, fun le => hd i le.1 le.2⟩
    · intro hp
      exact ⟨fun i l e => (hp i).1 (l, e), fun i l e => (hp i).2 (l, e)⟩
  have hD' : 2 * Fintype.card (L × E) + 1 ≤ D := by
    simpa only [Fintype.card_prod, ← Nat.mul_assoc] using hD
  have hf := card_hermite_zero_family D p m (T.injective_edge_points hdis hfree r f.1.val f.1.property)
    hD' (fun i _ => v i)
  rw [Nat.card_congr (Equiv.subtypeEquivRight cond)]
  simpa only [constraintCount, Fintype.card_prod, m, T.card_active_motion r S f.2] using hf

/-- Sum a uniform multiplicative fiber identity without dividing by a cardinality. -/
private theorem card_sigma_le_of_cost {B : Type*} [Finite B] {W : B → Type*} [∀ b, Finite (W b)]
    {cost space : ℕ} (hc : 0 < cost) (hB : Nat.card B ≤ cost)
    (hW : ∀ b, Nat.card (W b) * cost = space) : Nat.card (Σ b, W b) ≤ space := by
  let := Fintype.ofFinite B
  apply Nat.le_of_mul_le_mul_right ?_ hc
  calc
    Nat.card (Σ b, W b) * cost = ∑ b, Nat.card (W b) * cost := by rw [Nat.card_sigma, Finset.sum_mul]
    _ = Nat.card B * space := by simp [hW]
    _ ≤ cost * space := Nat.mul_le_mul_right space hB
    _ = space * cost := Nat.mul_comm _ _

/-- Total number of stationary jet witnesses over all polynomial families, at fixed roots and
level. Each support stratum contributes at most the size of the polynomial sample space. -/
theorem card_sigma_jetWitness_le [Fintype U] [Fintype E] [Field K] [Finite K]
    (hbal : T.Balanced) (hdis : T.Distinct) (hfree : T.HasInternalEnd) (k D : ℕ)
    (hD : 2 * k * Fintype.card E + 1 ≤ D) (r : R → E → K) (v : U → K) :
    Nat.card (Σ P : U → restrictTotalDegree (Bool × E) K D, T.JetWitness k D r P v) ≤
      Nat.card (U → restrictTotalDegree (Bool × E) K D) * 2 ^ (k * Fintype.card U) := by
  classical
  let := Fintype.ofFinite K
  let Bucket (S : Fin k → Finset U) := Σ f : Frame r S, T.FramePolys D r f v
  -- Forget only the nonzero-per-copy proof, and record the supports explicitly.
  let encode (w : Σ P, T.JetWitness k D r P v) : Σ S, Bucket S :=
    ⟨fun l => vertexSupport (w.2.val.2 l),
      (⟨w.2.val.1, w.2.property.1⟩, ⟨w.2.val.2, fun _ => rfl⟩), ⟨w.1, w.2.property.2.1⟩⟩
  have hinj : Function.Injective encode := by
    rintro ⟨P, ⟨⟨x, h⟩, hw⟩⟩ ⟨P', ⟨⟨x', h'⟩, hw'⟩⟩ he
    have eP : P = P' := congrArg (fun z : Σ S, Bucket S => z.2.2.val) he
    have ex : (x, h) = (x', h') :=
      congrArg (fun z : Σ S, Bucket S => (z.2.1.1.val, z.2.1.2.val)) he
    cases eP
    cases ex
    rfl
  have per_support (S : Fin k → Finset U) :
      Nat.card (Bucket S) ≤ Nat.card (U → restrictTotalDegree (Bool × E) K D) := by
    apply card_sigma_le_of_cost (Nat.pow_pos Fintype.card_pos) (T.card_frame_le hbal r S)
    intro f
    exact T.card_framePolys_mul hdis hfree D (by simpa using hD) r S f v
  calc
    _ ≤ Nat.card (Σ S, Bucket S) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ S, Nat.card (Bucket S) := Nat.card_sigma
    _ ≤ ∑ _S : Fin k → Finset U, Nat.card (U → restrictTotalDegree (Bool × E) K D) :=
      Finset.sum_le_sum fun S _ => per_support S
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_finset,
        Fintype.card_fin, ← pow_mul]
      ac_rfl

end Erdos571.Pattern
