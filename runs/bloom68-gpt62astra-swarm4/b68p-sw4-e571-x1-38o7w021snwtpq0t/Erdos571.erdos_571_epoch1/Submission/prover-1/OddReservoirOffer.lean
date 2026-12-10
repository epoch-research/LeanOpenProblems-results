import Submission.OddAcquire
import Submission.OddChildren

/-! # From high-path reservoirs to nested dense oracle acquisitions -/
namespace Erdos571.OddAcquire
open OddKernel OddSpine Filter Function Finset SimpleGraph
noncomputable section

/-- Output of one particular local move after the parent layers have been retained. -/
def Result {V : Type*} (kind : Kind) (G : SimpleGraph V) (S W : Finset V) {t : ℕ} (parent : Fin t → V)
    (R : V → V → Prop) (r q : ℕ) : Prop :=
  match kind with
  | .naked => Nonempty (OddStep.Naked G W parent R r)
  | .pair => Nonempty (OddStep.Pair G S W parent R r q)
  | .buffer => Nonempty (OddStep.Buffer G S W parent R r q)
  | .exactStar => Nonempty (OddStep.FreshStar G S W parent R)

theorem Result.mapRel {V : Type*} {kind : Kind} {G : SimpleGraph V} {S W : Finset V} {t r q : ℕ}
    {parent : Fin t → V} {R R' : V → V → Prop} (sub : ∀ x y, R x y → R' x y)
    (h : Result kind G S W parent R r q) : Result kind G S W parent R' r q := by
  cases kind <;> obtain ⟨N⟩ := h
  · exact ⟨{N with red := fun i ↦ sub _ _ (N.red i)}⟩
  · exact ⟨{N with red := fun z ↦ sub _ _ (N.red z)}⟩
  · exact ⟨{N with red_parent := fun i ↦ sub _ _ (N.red_parent i), red_leaf := fun i b ↦ sub _ _ (N.red_leaf i b)}⟩
  · exact ⟨{N with red := fun i ↦ sub _ _ (N.red i)}⟩

/-- Uniform finite task for an individual mode. Thresholds depend on the requested
width, reciprocal densities and taboo bound; never on the host or its path amplitude. -/
def Routes (kind : Kind) (s : Split) (h j r q : ℕ) : Prop :=
  ∀ (t θ η cap : ℕ), 0 < t → ∃ d₀ amp₀ : ℕ, ∀ {d amp : ℕ}, d₀ ≤ d → amp₀ ≤ amp →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (I : Rows G s h (SP.Rich G j amp))
      {w v : V} {L W S Y : Finset V}, Reservoir I w L W S v Y d t θ η →
      (∀ x, Nat.card (G.neighborSet x) ≤ d) → #W ≤ cap → Y ⊆ I.shore →
      ∀ a : Fin t ↪ V, Set.range a = (S : Set V) → Result kind G I.shore W a (SP.Rich G j amp) r q

private theorem of_local {V : Type*} {kind : Kind} {H G : SimpleGraph V} {S : Finset V} {R : V → V → Prop}
    {r q M t cap : ℕ} (op : ∀ (w : V) (p : Fin M ↪ V), (∀ i, H.Adj w (p i)) → (∀ i, p i ∈ S) →
      ∀ W : Finset V, W.card ≤ cap → w ∈ W → (∀ i, p i ∈ W) →
        ∃ ι : Fin t ↪ Fin M, Result kind G S W (fun i => p (ι i)) R r q) :
    Oracle kind H G S R r q M t cap := by cases kind <;> exact op

private theorem range_enumerate {V : Type*} {t : ℕ} {S : Finset V} (card : #S = t) :
    Set.range (OddChildren.enumerate card) = (S : Set V) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩; exact OddChildren.enumerate_mem card i
  · intro hx
    exact ⟨S.equivFinOfCardEq card ⟨x,hx⟩,congrArg Subtype.val ((S.equivFinOfCardEq card).symm_apply_apply ⟨x,hx⟩)⟩

/-- If all parents are in a range `p`, express their enumeration as literal
composition with a thinning injection. -/
private theorem thinning {V : Type*} {M t : ℕ} (p : Fin M ↪ V) (a : Fin t ↪ V)
    (range_sub : Set.range a ⊆ Set.range p) : ∃ ι : Fin t ↪ Fin M, ∀ i, p (ι i) = a i := by
  have hd (i : Fin t) : ∃ z, p z = a i := range_sub ⟨i,rfl⟩
  choose f h using hd
  refine ⟨⟨f, fun x y eq ↦ a.injective ((h x).symm.trans ((congrArg p eq).trans (h y)))⟩, h⟩

/-- Uniform acquisition at *all* later fixed cutoffs and taboo sizes, on precisely
the same positive-density refinement given by `tables`. -/
theorem acquires_of_tables {S : HostSeq} {b : Bool} {kind : Kind} {s : Split} {h j r q : ℕ}
    (tables : Tables S b s h j) (hD : Tendsto S.D atTop atTop) (routes : Routes kind s h j r q) :
    Acquires kind S b j r q := by
  classical
  intro t ht
  let F := tables.ref
  let γ := stemDen tables.P 1
  let M := inputCount s h t 1 γ
  let θ := degreeDen tables.P tables.Mi 1 h
  let η := endpointDen s h t 1 γ tables.Mh
  have γpos : 0 < γ := by have := tables.P_pos; dsimp [γ,stemDen]; omega
  have Mpos : 0 < M := by dsimp [M,inputCount,samples]; positivity
  refine ⟨F, M, Mpos, ?_⟩
  intro A cap
  obtain ⟨d₀,amp₀,go⟩ := routes t θ η cap ht
  have grow : Tendsto (fun i => S.D (F.val.index i)) atTop atTop := hD.comp F.val.strict.tendsto_atTop
  filter_upwards [tables.available,grow.eventually_ge_atTop (max d₀ (2*γ*cap*tables.B)),
    eventually_ge_atTop (max A amp₀)] with i hav hd ha
  obtain ⟨T⟩ := hav
  obtain ⟨hd, room⟩ := max_le_iff.mp hd
  obtain ⟨hA,ha⟩ := max_le_iff.mp ha
  apply of_local
  intro w p adj side W hw _ _
  let L := univ.image p
  have hL : #L = M := by simp [L,card_image_of_injective _ p.injective]
  have state : ∀ a ∈ L, (F.val.G i).Adj w a ∧ a ∈ shore S (F.val.index i) b := by
    intro a h; obtain ⟨z,_,rfl⟩ := mem_image.mp h; exact ⟨adj z,side z⟩
  obtain ⟨S',v,Y,R,common⟩ := T.high.extract t ht w L W hL.ge state
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans room)
  let a := OddChildren.enumerate R.reps_card
  have haS : Set.range a = (S' : Set _) := range_enumerate R.reps_card
  have sub : Set.range a ⊆ Set.range p := by
    rw [haS]; intro x hx; simpa [L] using R.reps_subset hx
  obtain ⟨ι,hι⟩ := thinning p a sub
  have hy : Y ⊆ shore S (F.val.index i) b := by
    intro y hy
    obtain ⟨_,_,_,_,pw⟩ := common y hy
    obtain ⟨z,hz⟩ := card_pos.mp (ht.trans_eq R.reps_card.symm)
    obtain ⟨f,hf,_,_,eq,_⟩ := pw z hz
    exact eq ▸ T.phase f hf
  have out := go hd ha _ _ R T.degree hw hy a haS
  refine ⟨ι, ?_⟩
  have eq : (fun i ↦ p (ι i)) = a := funext hι
  rw [eq]; exact out.mapRel (fun x y ↦ rich_mono le_rfl hA x y)
end
end Erdos571.OddAcquire
