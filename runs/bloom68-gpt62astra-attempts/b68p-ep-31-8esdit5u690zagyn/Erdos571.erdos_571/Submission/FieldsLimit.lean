import Submission.FieldsUltraproduct

/-! Binary prefixes give uncountably many disjoint blocks in the limit. -/
namespace Erdos571.Work.Fields
open Filter Set
noncomputable section

/-- A fixed nonprincipal ultrafilter used throughout the compactness argument. -/
def natU : Ultrafilter ℕ := Ultrafilter.of atTop

theorem natU_le : (natU : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

/-- The number of possible length-`n` binary prefixes. -/
def copies (n : ℕ) : ℕ := Fintype.card (Set (Fin n))

theorem copies_pos (n : ℕ) : 0 < copies n := Fintype.card_pos

def prefixCode (n : ℕ) (s : Set ℕ) : Fin (copies n) :=
  Fintype.equivFin _ ((fun j : Fin n => j.val) ⁻¹' s)

theorem prefix_separates {s t : Set ℕ} (h : ∀ᶠ i in natU, prefixCode i s = prefixCode i t) : s = t := by
  ext k
  obtain ⟨i,hi,hk⟩ := (h.and ((eventually_gt_atTop k).filter_mono natU_le)).exists
  exact Set.ext_iff.mp ((Fintype.equivFin _).injective hi) ⟨k,hk⟩

theorem cantor_uncountable : Uncountable (Set ℕ) :=
  ⟨fun ⟨⟨f,hf⟩⟩ => Function.cantor_injective f hf⟩

variable (p : ℕ → ℕ) [∀ i, Fact (p i).Prime]

abbrev PrimeLim := Ultra.K natU (fun i => ZMod (p i))

/-- Characteristic zero follows because every two different fixed naturals stay different. -/
theorem charZero_primeLim (hp : ∀ i, i < p i) : CharZero (PrimeLim p) := by
  constructor
  intro m n h
  have he : ∀ᶠ i in natU, (m : ZMod (p i)) = n := by
    apply (Ultra.lim_eq ..).mp
    change Ultra.lim natU _ (m : ∀ i, ZMod (p i)) = Ultra.lim natU _ (n : ∀ i, ZMod (p i))
    simpa only [map_natCast] using h
  obtain ⟨i,hi,hm,hn⟩ := (he.and (((eventually_ge_atTop m).and (eventually_ge_atTop n)).filter_mono natU_le)).exists
  simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hm.trans_lt (hp i)),
    Nat.mod_eq_of_lt (hn.trans_lt (hp i))] using hi

/-- There are enough elements to choose the coefficient tuple *after* forming the limit. -/
theorem uncountable_primeLim (hp : ∀ i, copies i ≤ p i) : Uncountable (PrimeLim p) := by
  have := cantor_uncountable
  let f (s : Set ℕ) : PrimeLim p := Ultra.lim natU _ (fun i => ((prefixCode i s).val : ZMod (p i)))
  apply Function.Injective.uncountable (f := f)
  intro s t h
  apply prefix_separates
  filter_upwards [(Ultra.lim_eq ..).mp h] with i hi
  apply Fin.ext
  simpa only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ((prefixCode i s).isLt.trans_le (hp i)),
    Nat.mod_eq_of_lt ((prefixCode i t).isLt.trans_le (hp i))] using hi

private def atPrefix (P : Pattern) (i : ℕ) : P.R ⊕ (Set ℕ × P.A) → P.R ⊕ (Fin (copies i) × P.A) :=
  Sum.map id (Prod.map (prefixCode i) id)

private theorem atPrefix_separates {P : Pattern} {v w : P.R ⊕ (Set ℕ × P.A)}
    (h : ∀ᶠ i in natU, atPrefix P i v = atPrefix P i w) : v = w := by
  cases v with
  | inl v =>
    cases w with
    | inl w => simpa [atPrefix] using h.exists.choose_spec
    | inr w => simpa [atPrefix] using h.exists.choose_spec
  | inr v =>
    cases w with
    | inl w => simpa [atPrefix] using h.exists.choose_spec
    | inr w =>
      have h' : ∀ᶠ i in natU, prefixCode i v.1 = prefixCode i w.1 ∧ v.2 = w.2 := by simpa [atPrefix,Prod.ext_iff] using h
      exact congrArg Sum.inr (Prod.ext (prefix_separates (h'.mono fun _ hi => hi.1)) h'.exists.choose_spec.2)

variable {e d a m : ℕ} (P : Pattern) (σ : Fin d ⊕ Fin a ≃ Fin e)

/-- Lift the given coefficients, choose a copy at each prime, and pass to a single family indexed
by all subsets of `ℕ`. Prefix separation is what gives disjoint private vertices in this family. -/
theorem limit_blocks (h : ∀ i, ∀ c : Label e d a m → ZMod (p i),
    Nonempty (Blocks P (Fin (copies i)) σ c)) (c : Label e d a m → PrimeLim p) :
    Nonempty (Blocks P (Set ℕ) σ c) := by
  classical
  choose c' hc using fun l => Ultra.lim_surjective natU (fun i => ZMod (p i)) (c l)
  let b (i : ℕ) := (h i (fun l => c' l i)).some
  let v (w : P.R ⊕ (Set ℕ × P.A)) (i : ℕ) := (b i).vert (atPrefix P i w)
  refine ⟨⟨⟨fun w => Ultra.vlim natU _ (v w), ?_⟩, ?_⟩⟩
  · intro w z heq
    exact atPrefix_separates (((Ultra.vlim_eq ..).mp heq).mono fun i hi => (b i).vert.injective hi)
  · intro s k
    have hloc (i : ℕ) (w : P.R ⊕ P.A) : atPrefix P i (locate P s w) = locate P (prefixCode i s) w := by cases w <;> rfl
    have hadj := Ultra.adj_vlim natU _ σ c' (v (locate P s (P.x k))) (v (locate P s (P.y k)))
      (fun i => by simpa only [v, hloc] using (b i).adj (prefixCode i s) k)
    change (host σ c).Adj (Ultra.vlim natU _ (v (locate P s (P.x k)))) (Ultra.vlim natU _ (v (locate P s (P.y k))))
    rw [← funext hc]
    exact hadj

end
end Erdos571.Work.Fields
