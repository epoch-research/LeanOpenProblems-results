import Submission.ReplayDefs

namespace Mask595

open Cardinal Set

/-- A failed test has a bounded obstruction; a live test need not store any vertices. -/
private theorem liveCertificate {V : Type} (G : SimpleGraph V) (M : Set V) (R : V → Prop) :
    ∃ S : Set V, #S ≤ budget ∧ (Live G M R → S = ∅) ∧
      ((∃ t, t ∉ S ∧ R t ∧ ∀ v ∈ S, G.Adj t v → v ∈ M) → Live G M R) := by
  classical
  by_cases h : Live G M R
  · exact ⟨∅, by simp, fun _ ↦ rfl, fun _ ↦ h⟩
  · obtain ⟨S, hS⟩ := not_forall.mp h
    obtain ⟨hs, hbad⟩ := Classical.not_imp.mp hS
    exact ⟨S, hs, fun hl ↦ (h hl).elim, fun ht ↦ (hbad ht).elim⟩

/-- Store all failed-test obstructions in `keep` and sample the union of the
live families, remembering one source mask for each sampled test. -/
theorem decideLayer {V : Type} (G : SimpleGraph V) (c : V → V → ℕ) {i : Stage}
    (p : Packets V i) (M : Row → Set V) (base : Set V) (hbase : Cardinal.mk base ≤ budget)
    (hp : layerSet p ⊆ base) (hM : ∀ a, M a ⊆ base) :
    ∃ d : Layer G c i, d.p = p ∧ d.mask = M := by
  classical
  choose S hS _hempty hcert using fun (a : Row) (q : Test i) ↦
    liveCertificate G (M a) (Realizes G c p q)
  let keep : Set V := base ∪ ⋃ a, ⋃ q, S a q
  have hsmall : #keep ≤ budget := (mk_union_le _ _).trans (add_le_of_le budget_inf hbase
    (small_union _ row_le_budget fun a ↦ small_union _ (tests_le_budget i) (hS a)))
  have hsub (a : Row) (q : Test i) : S a q ⊆ keep :=
    fun _ hv ↦ Or.inr (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨q, hv⟩⟩)
  let F : Set (Test i) := {q | ∃ a, Live G (M a) (Realizes G c p q)}
  obtain ⟨Q, C, hQF, hsize, hdisj, hgood⟩ :=
    sample tau row_mk (profile_infinite i) (profile_succ_le i) (pow_profile i) F
  obtain ⟨code⟩ := (le_def _ _).mp hsize
  have hsrc (q : Q) : ∃ a, Live G (M a) (Realizes G c p q.val) := hQF q.property
  choose source hlive using hsrc
  refine ⟨{
    p := p
    C := C
    disj := hdisj
    mask := M
    keep := keep
    small := hsmall
    keep_layer := hp.trans subset_union_left
    keep_mask := fun a ↦ (hM a).trans subset_union_left
    Q := Q
    code := code
    source := source
    live := hlive
    sampled := ?_ }, rfl, rfl⟩
  intro a t ht hmask hadj
  let f : Test i := fun x ↦ if x ∈ C a then some (fun k ↦ c (p x k) t) else none
  have hon {x : Row} (hx : x ∈ C a) : f x = some (fun k ↦ c (p x k) t) := if_pos hx
  have hreal : Realizes G c p f t := by
    intro x w hw k
    by_cases hx : x ∈ C a
    · exact ⟨hadj x hx k, congrFun (Option.some.inj ((hon hx).symm.trans hw)) k⟩
    · simp [f, hx] at hw
  -- A failure at `(a, f)` would already be witnessed on `S a f ⊆ keep`.
  have hf : f ∈ F := ⟨a, hcert a f ⟨t, fun hs ↦ ht (hsub a f hs), hreal,
    fun v hv ↦ hmask v (hsub a f hv)⟩⟩
  obtain ⟨q, hq, x, hx, he⟩ := hgood a f hf (fun x hx ↦ by simp [f, hx])
  exact ⟨⟨q, hq⟩, x, hx, he.symm.trans (hon hx)⟩

end Mask595
