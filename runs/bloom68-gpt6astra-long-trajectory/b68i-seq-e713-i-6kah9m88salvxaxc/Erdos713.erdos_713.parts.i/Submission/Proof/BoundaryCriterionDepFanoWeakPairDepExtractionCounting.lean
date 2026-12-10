import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionCertificates

/-! Finite counting from the checked recovery certificates. -/
noncomputable section
namespace FanoExtraction
open BinaryPolarity
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- A finite set can be labelled inside `Fin m` whenever its actual card fits. -/
def embedFin (A : Type*) [Fintype A] {m : ℕ} (h : Fintype.card A ≤ m) : A ↪ Fin m :=
  (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb h)

abbrev Collision (p l : Fin 15) := {f : RegularLift G // f.val p = f.val l}

lemma collision_card_three (p l a b c : Fin 15)
    (hrec : ∀ {f g : Fin 15 → V}, IsRegular G f → IsRegular G g →
      f p = f l → g p = g l → f a = g a → f b = g b → f c = g c → f = g) :
    Fintype.card (Collision G p l) ≤ Fintype.card V ^ 3 := by
  let enc : Collision G p l → V × (V × V) :=
    fun f => (f.val.val a, f.val.val b, f.val.val c)
  have hi : Function.Injective enc := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    exact hrec f.val.property g.val.property f.property g.property
      (congrArg (fun x => x.1) he) (congrArg (fun x => x.2.1) he)
      (congrArg (fun x => x.2.2) he)
  simpa only [Fintype.card_prod, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using
    Fintype.card_le_of_injective enc hi

/-- The point `a` is recovered from the two freely exposed lines abd and ace. -/
lemma regular_base_eq {f g : Fin 15 → V} (hf : IsRegular G f) (hg : IsRegular G g)
    (h7 : f 7 = g 7) (h8 : f 8 = g 8) : f 0 = g 0 := by
  apply hf.unique 7 8 (by decide) (hf.map_adj 7 0 (by decide)) (hf.map_adj 8 0 (by decide))
  · rw [h7]; exact hg.map_adj 7 0 (by decide)
  · rw [h8]; exact hg.map_adj 8 0 (by decide)

lemma neighbor_encoding_inj {D : ℕ} (e : ∀ v : V, {w // G.Adj v w} ↪ Fin D)
    {x y p q : V} (hxy : x = y) (hp : G.Adj x p) (hq : G.Adj y q)
    (he : e x ⟨p,hp⟩ = e y ⟨q,hq⟩) : p = q := by
  subst y
  exact congrArg Subtype.val ((e x).injective he)

/-- The N-step is counted in a real neighbor set, not as an arbitrary vertex.
An embedding of each such set into `Fin D` is proved from the degree bound. -/
lemma collision_card_three_neighbor (p l c : Fin 15) {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D)
    (hrec : ∀ {f g : Fin 15 → V}, IsRegular G f → IsRegular G g →
      f p = f l → g p = g l → f 7 = g 7 → f 8 = g 8 → f c = g c →
        f 10 = g 10 → f = g) :
    Fintype.card (Collision G p l) ≤ Fintype.card V ^ 3 * D := by
  let e (v : V) : {w // G.Adj v w} ↪ Fin D := embedFin _ (by
    calc
      Fintype.card {w // G.Adj v w} = Fintype.card (G.neighborSet v) :=
        Fintype.card_congr ⟨fun x => ⟨x.val,x.property⟩, fun x => ⟨x.val,x.property⟩,
          fun _ => rfl, fun _ => rfl⟩
      _ = G.degree v := G.card_neighborSet_eq_degree v
      _ ≤ D := hdeg v)
  let enc : Collision G p l → V × (V × (V × Fin D)) := fun f =>
    (f.val.val 7, f.val.val 8, f.val.val c,
      e (f.val.val 0) ⟨f.val.val 10, f.val.property.map_adj 0 10 (by decide)⟩)
  have hi : Function.Injective enc := by
    intro f g he
    have h7 : f.val.val 7 = g.val.val 7 := congrArg (fun x => x.1) he
    have h8 : f.val.val 8 = g.val.val 8 := congrArg (fun x => x.2.1) he
    have hc : f.val.val c = g.val.val c := congrArg (fun x => x.2.2.1) he
    have h0 := regular_base_eq G f.val.property g.val.property h7 h8
    have hn := congrArg (fun x => x.2.2.2) he
    change e (f.val.val 0) _ = e (g.val.val 0) _ at hn
    have h10 : f.val.val 10 = g.val.val 10 := neighbor_encoding_inj G e h0 _ _ hn
    apply Subtype.ext
    apply Subtype.ext
    exact hrec f.val.property g.val.property f.property g.property h7 h8 hc h10
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using
    Fintype.card_le_of_injective enc hi

/-- Same-shore injectivity and looplessness leave exactly the listed 34 cases. -/
lemma noninjective_covered {f : Fin 15 → V} (hf : IsRegular G f)
    (hn : ¬ Function.Injective f) :
    ∃ k : Fin 34, f (collisionPair k).1 = f (collisionPair k).2 := by
  obtain ⟨i,j,hij,hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, exists_prop] using hn
  have hni : ¬ H2.Adj i j := by
    intro h
    have he := hf.map_adj i j h
    rw [hij] at he
    exact G.loopless.irrefl _ he
  by_cases hi : i.val < 7
  · have hj : 7 ≤ j.val := by
      by_contra h
      exact hne (hf.point_inj i j hi (by omega) hij)
    obtain ⟨k,hk⟩ := collisionPair_complete i j hi hj hni
    exact ⟨k, by simpa only [hk] using hij⟩
  · have hj : j.val < 7 := by
      by_contra h
      exact hne (hf.line_inj i j (by omega) (by omega) hij)
    obtain ⟨k,hk⟩ := collisionPair_complete j i hj (by omega)
      (fun h => hni h.symm)
    exact ⟨k, by simpa only [hk] using hij.symm⟩

/-- A union bound proved by an injection into a sigma type, allowing overlap. -/
lemma card_cover {A I : Type*} [Fintype A] [Fintype I] (P : A → Prop)
    (Q : I → A → Prop) (hc : ∀ a, P a → ∃ i, Q i a) :
    Fintype.card {a // P a} ≤ ∑ i, Fintype.card {a // Q i a} := by
  let enc : {a // P a} → Σ i, {a // Q i a} :=
    fun a => ⟨Classical.choose (hc a a.property), a.val, Classical.choose_spec (hc a a.property)⟩
  have hi : Function.Injective enc := by
    intro a b hab
    apply Subtype.ext
    exact congrArg (fun z : Σ i, {a // Q i a} => z.2.val) hab
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective enc hi

end FanoExtraction
