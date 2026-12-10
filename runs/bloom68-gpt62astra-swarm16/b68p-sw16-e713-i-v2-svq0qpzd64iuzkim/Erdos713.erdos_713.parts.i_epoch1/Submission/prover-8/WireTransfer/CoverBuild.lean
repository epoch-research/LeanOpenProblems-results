import Submission.WireTransfer.CoverModel

/-! # Realization away from the missing-pair and ordinary-collision events

The two pencil states share the axis; they are not required to be apart. All
three pairs in the raw double, and the output pencil versus *both* rows, are
shown apart in the original label type.
-/

namespace Erdos713.WGeo.Cover

variable {P J : Type*} {R : P → P → Prop}

private theorem opt_inj {f : J → P} {c : P} (hf : Function.Injective f) (hc : ∀ j, c ≠ f j) :
    Function.Injective (fun j : Option J => j.elim c f) := by
  rintro (_|i) (_|j) e
  · rfl
  · exact False.elim (hc _ e)
  · exact False.elim (hc _ e.symm)
  · exact congrArg some (hf e)

theorem mem_range (sf : SquareFree R) (loopless : ∀ a, ¬ R a a) (x : Input R)
    (clean : ¬ Dirty x) (defined : ¬ Undefined x) : x ∈ Set.range Macro.input := by
  obtain ⟨ndup,uv,npole,naxis,nlast⟩ := (show ¬ Dup x ∧ x.U ≠ x.V ∧ (∀ b j, ¬ PoleHit x b j) ∧
      (∀ b t i, ¬ AxisHit x b t i) ∧ (∀ s j, ¬ LastHit x s j) by
    simpa only [Dirty, not_or, not_exists] using clean)
  obtain ⟨nuv,nray,nzero,ntip0,ntip⟩ := (show ¬ MissUV x ∧ (∀ b i, ¬ MissRay x b i) ∧
      ¬ MissZero x ∧ ¬ MissTip0 x ∧ (∀ i, ¬ MissTip x i) by
    simpa only [Undefined, not_or, not_exists] using defined)
  have pinj : Function.Injective x.pt := by
    intro i j e
    by_contra ne
    exact ndup ⟨i,j,ne,e⟩
  have nog (b) : ¬ R (pole x b) x.g := fun e => npole b none (.inr e)
  have nop (b i) : pole x b ≠ x.pt i := fun e => npole b (some i) (.inl e)
  have hasAxis : Has R x.U x.V := by by_contra ne; exact nuv ⟨uv,ne⟩
  have onAxis (b) : R (pole x b) (axis x) := by
    cases b
    · exact (common_spec hasAxis).1
    · exact (common_spec hasAxis).2
  have hasRay (b i) : Has R (pole x b) (x.pt i) := by
    by_contra ne
    exact nray b i ⟨nop b i,ne⟩
  have onRay (b i) : R (pole x b) (ray x b i) ∧ R (x.pt i) (ray x b i) := common_spec (hasRay b i)
  have gne : x.g ≠ axis x := by
    intro e
    apply nog false
    rw [e]; exact onAxis false
  have hasZero : Has (dual R) x.g (axis x) := by by_contra ne; exact nzero ⟨hasAxis,gne,ne⟩
  have onZero : R (zeroMark x) x.g ∧ R (zeroMark x) (axis x) := common_spec hasZero
  have pflag (b j) : R (pole x b) (pencil x b j) := by
    cases j with
    | none => exact onAxis b
    | some i => exact (onRay b i).1
  have gflag (j) : R (mark x j) x.g := by
    cases j with
    | none => exact onZero.1
    | some i => exact x.inc i
  have gmatch (b j) : R (mark x j) (pencil x b j) := by
    cases j with
    | none => exact onZero.2
    | some i => exact (onRay b i).2
  have nor : ¬ R x.U x.r := fun hr => nlast (some false) none (.inr hr)
  have rne (j) : x.r ≠ pencil x false j := by
    intro e
    apply nor
    rw [e]; exact pflag false j
  have hasTip (j) : Has (dual R) x.r (pencil x false j) := by
    by_contra ne
    cases j with
    | none => exact ntip0 ⟨hasAxis,rne none,ne⟩
    | some i => exact ntip i ⟨hasRay false i,rne (some i),ne⟩
  have onTip (j) : R (tip x j) x.r ∧ R (tip x j) (pencil x false j) := common_spec (hasTip j)
  have offAxis (b t i) (ht : pole x b ≠ target x b t i) : ¬ R (target x b t i) (axis x) :=
    fun e => naxis b t i ⟨ht,onAxis b,e,onAxis (!b)⟩
  have ptOff (i) : ¬ R (x.pt i) (axis x) := offAxis false false i (nop false i)
  have markInj : Function.Injective (mark x) := by
    apply opt_inj pinj
    intro i e
    exact ptOff i (e ▸ onZero.2)
  have rayInj (b) : Function.Injective (ray x b) := by
    intro i j e
    have hj : R (x.pt j) (ray x b i) := e ▸ (onRay b j).2
    rcases sf (x.inc i) (onRay b i).2 (x.inc j) hj with he|hl
    · exact pinj he
    · exact False.elim (nog b (hl ▸ (onRay b i).1))
  have pencilInj (b) : Function.Injective (pencil x b) := by
    apply opt_inj (rayInj b)
    intro i e
    exact ptOff i (e ▸ (onRay b i).2)
  have tipInj : Function.Injective (tip x) := by
    intro i j e
    have hj : R (tip x i) (pencil x false j) := e ▸ (onTip j).2
    rcases sf (pflag false i) (pflag false j) (onTip i).2 hj with he|hl
    · change x.U = tip x i at he
      exact False.elim (nor (he ▸ (onTip i).1))
    · exact pencilInj false hl
  -- Construct all four ordinary embeddings, including separation of each center from its leaves.
  let A : Star R := ⟨⟨first x, opt_inj tipInj (fun j e => loopless _ (e ▸ (onTip j).1))⟩,
    fun i => (onTip i).1⟩
  let C : Star R := ⟨⟨row x, opt_inj markInj (fun j e => loopless _ (e ▸ gflag j))⟩, gflag⟩
  let MB (b) : Star (dual R) := ⟨⟨mid x b, opt_inj (pencilInj b) (fun j e =>
    loopless _ (e ▸ pflag b j))⟩, pflag b⟩
  have aOld (s i j) : first x i ≠ old x s j := by
    intro e
    cases i with
    | none => exact nlast s j (.inl e)
    | some k =>
      change tip x k = old x s j at e
      exact nlast s j (.inr (e ▸ (onTip k).1))
  have baseMid (b k j) : base x k ≠ mid x b j := by
    intro e
    cases j with
    | none => exact npole b k (.inl e.symm)
    | some t =>
      change base x k = pencil x b t at e
      exact npole b k (.inr (e ▸ pflag b t))
  have zeroMid (b j) : zeroMark x ≠ mid x b j := by
    intro e
    rcases j with _|(_|i)
    · change zeroMark x = pole x b at e
      exact nog b (e ▸ onZero.1)
    · change zeroMark x = axis x at e
      exact loopless _ (e ▸ onZero.2)
    · change zeroMark x = ray x b i at e
      have ne : pole x b ≠ ray x b i := fun hr => loopless _ (hr ▸ (onRay b i).1)
      exact offAxis b true i ne (show R (ray x b i) (axis x) from e ▸ onZero.2)
  have cMid (b) : C.Apart (MB b) := by
    rintro (_|(_|i)) j
    · exact baseMid b none j
    · exact zeroMid b j
    · exact baseMid b (some i) j
  let D : Double R := ⟨A, MB false, C, ⟨fun j => (onTip j).2, aOld (some false)⟩,
    ⟨gmatch false, cMid false⟩, aOld none⟩
  let m : Macro R := ⟨D, MB true, ⟨gmatch true, cMid true⟩, aOld (some true), rfl, uv⟩
  exact ⟨m, Input.ext rfl rfl rfl rfl rfl⟩

end Erdos713.WGeo.Cover
