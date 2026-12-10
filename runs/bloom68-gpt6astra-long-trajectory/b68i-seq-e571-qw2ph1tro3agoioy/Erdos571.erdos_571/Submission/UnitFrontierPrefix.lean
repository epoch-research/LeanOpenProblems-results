import Submission.UnitFrontierFanTail

/-!
# Arbitrary actual sources with a two-edge leaf prefix

The API accepts an arbitrary finite source S, an injective output map, a leaf
port `o`, its protected neighbor `h`, and a second nonoutput `x`. Degree two
at h is sufficient: the complete stem adjacency and connected remainder are
derived. The literal source/pattern distinction and all old folds survive the
relabeling. The final theorem has `K=b(|S|-3)+3` and the requested exact cutoff.
-/

noncomputable section
open scoped Classical
attribute [local instance 2000] Erdos571.BlockEntropy.Source.withoutFintype
attribute [local instance 2000] Erdos571.BlockEntropy.Source.assignmentFintype
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.UnitFrontier
open SimpleGraph Finset StationaryTree TreeCut RootedPacking

variable {W M N V : Type*}

/-- Pure source geometry. No probability, packing, or conditional-law premise. -/
structure PrefixSource (S : SimpleGraph W) (out : Option M → W) extends LeafSource S out where
  far : W
  far_avoids : ∀ r, far ≠ out r
  stem_adj : ∀ w, S.Adj anchor w ↔ w = out none ∨ w = far

namespace PrefixSource
variable {S : SimpleGraph W} {out : Option M → W}

/-- The familiar degree-two formulation implies the complete literal stem. -/
def ofDegreeTwo [Fintype W] (L : LeafSource S out) (x : W)
    (hx : ∀ r, x ≠ out r) (he : S.Adj L.anchor x) (hd : S.degree L.anchor = 2) :
    PrefixSource S out where
  toLeafSource := L
  far := x
  far_avoids := hx
  stem_adj := by
    have hs : ({out none,x} : Finset W) ⊆ S.neighborFinset L.anchor := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact (S.mem_neighborFinset _ _).mpr L.leaf.adj.symm
      · have hw' := mem_singleton.mp hw
        subst w
        exact (S.mem_neighborFinset _ _).mpr he
    have hc : ({out none,x} : Finset W).card = 2 := by simp [Ne.symm (hx none)]
    have heq : ({out none,x} : Finset W) = S.neighborFinset L.anchor :=
      eq_of_subset_of_card_le hs (by rw [S.card_neighborFinset_eq_degree, hd, hc])
    intro w
    rw [← S.mem_neighborFinset, ← heq]
    simp

variable (P : PrefixSource S out)

lemma far_adj : S.Adj P.anchor P.far := (P.stem_adj P.far).mpr (Or.inr rfl)
lemma far_ne_anchor : P.far ≠ P.anchor := P.far_adj.ne.symm

/-- h becomes a true source leaf after deleting o. -/
theorem secondLeaf : Leaf P.toLeafSource.source (P.toLeafSource.output none)
    ⟨P.far, P.far_avoids none⟩ :=
  P.toLeafSource.next_leaf P.far (P.far_avoids none) P.stem_adj

abbrev CoreVertex (_P : PrefixSource S out) := Without (_P.toLeafSource.output none)

/-- The entire actual `Q=S-{o,h}`, with no forgotten branch or output. -/
def core : SimpleGraph P.CoreVertex := prune P.toLeafSource.source (P.toLeafSource.output none)

def coreInclusion : Copy P.core S := P.toLeafSource.inclusion.comp
  (⟨⟨Subtype.val, fun {_ _} h => h⟩, Subtype.val_injective⟩ :
    Copy P.core P.toLeafSource.source)

/-- The shared anchor is still an actual Q coordinate. -/
def coreRoot : P.CoreVertex := ⟨⟨P.far, P.far_avoids none⟩, by
  intro he
  exact P.far_ne_anchor (congrArg Subtype.val he)⟩

/-- Every nonport output is retained, even when internal or previously folded. -/
def coreOutput (r : M) : P.CoreVertex := ⟨P.toLeafSource.output (some r), by
  intro he
  exact Option.some_ne_none r (P.toLeafSource.output_injective he)⟩

theorem coreOutput_injective : Function.Injective P.coreOutput := by
  intro r s he
  exact Option.some.inj (P.toLeafSource.output_injective (congrArg Subtype.val he))

theorem coreRoot_avoids (r : M) : P.coreRoot ≠ P.coreOutput r := by
  intro he
  exact P.far_avoids (some r) (congrArg (fun w : P.CoreVertex => w.val.val) he)

@[simp] theorem core_output_commutes (r : M) : P.coreInclusion (P.coreOutput r) = out (some r) := rfl
@[simp] theorem core_root_commutes : P.coreInclusion P.coreRoot = P.far := rfl

theorem core_tree [Fintype W] (hS : S.IsTree) : P.core.IsTree :=
  P.secondLeaf.isTree_prune (P.toLeafSource.source_tree hS)

theorem core_order [Fintype W] : Fintype.card P.CoreVertex + 2 = Fintype.card W := by
  have h₁ := card_without_add_one (out none)
  have h₂ := card_without_add_one (P.toLeafSource.output none)
  change Fintype.card P.CoreVertex + 1 = Fintype.card (Without (out none)) at h₂
  omega

include P in
theorem source_order_ge_three [Fintype W] : 3 ≤ Fintype.card W := by
  have hc := P.core_order
  have hp : 0 < Fintype.card P.CoreVertex := Fintype.card_pos_iff.mpr ⟨P.coreRoot⟩
  omega

def coreColor (σ : W → Bool) : P.CoreVertex → Bool := σ ∘ P.coreInclusion

theorem coreColor_proper {σ : W → Bool} (hσ : ProperColor S σ) :
    ProperColor P.core (P.coreColor σ) := fun _ _ h => hσ (P.coreInclusion.toHom.map_rel h)

end PrefixSource

/-- Isomorphisms lift through a newly adjoined leaf with a recorded attachment. -/
def addLeafIsoAt {A B : Type*} {Q : SimpleGraph A} {T : SimpleGraph B}
    (e : Q ≃g T) (x : A) (y : B) (hy : e x = y) : addLeaf Q x ≃g addLeaf T y where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := by
    rintro (_ | a) (_ | b)
    · rfl
    · change e b = y ↔ b = x
      rw [← hy]
      exact e.injective.eq_iff
    · change e a = y ↔ a = x
      rw [← hy]
      exact e.injective.eq_iff
    · exact e.map_rel_iff

namespace PrefixSource
variable {S : SimpleGraph W} {out : Option M → W} (P : PrefixSource S out)

/-- Reconstruction of the complete original source, not just its marginal. -/
def inputIso : stem P.core P.coreRoot ≃g S :=
  (leafIso P.leaf).comp (addLeafIsoAt (leafIso P.secondLeaf) none (P.toLeafSource.output none) rfl)

@[simp] theorem inputIso_port : P.inputIso none = out none := rfl
@[simp] theorem inputIso_middle : P.inputIso (some none) = P.anchor := rfl
@[simp] theorem inputIso_core (w : P.CoreVertex) : P.inputIso (some (some w)) = w.val.val := rfl

theorem input_output_commutes : P.inputIso ∘ stemOutput P.coreOutput = out := by
  funext r
  cases r <;> rfl

/-- The old port and the shared x have the same color along their two edges. -/
theorem port_far_color {σ : W → Bool} (hσ : ProperColor S σ) : σ (out none) = σ P.far := by
  have h₁ := hσ P.leaf.adj
  have h₂ := hσ P.far_adj
  cases ho : σ (out none) <;> cases hh : σ P.anchor <;> cases hx : σ P.far <;> simp_all

theorem input_color {σ : W → Bool} (hσ : ProperColor S σ) :
    σ ∘ P.inputIso = stemColor (P.coreColor σ) P.coreRoot := by
  funext z
  rcases z with _ | (_ | w)
  · change σ (out none) = !(!(σ P.far))
    rw [Bool.not_not]
    exact P.port_far_color hσ
  · change σ P.anchor = !(σ P.far)
    have hh := hσ P.far_adj
    cases h₁ : σ P.anchor <;> cases h₂ : σ P.far <;> simp_all
  · rfl

/-- The promoted source has exactly the original old output coordinates,
replicated privately, and a new output at U. -/
abbrev parentSource (b : ℕ) := fanSource P.core P.coreRoot (Fin b)
abbrev fullSource (b : ℕ) := fanFullSource P.core P.coreRoot (Fin b)
abbrev parentOutput (b : ℕ) := fanOutput (I := Fin b) P.coreRoot P.coreOutput
abbrev parentColor (σ : W → Bool) (b : ℕ) := fanSourceColor (P.coreColor σ) P.coreRoot (Fin b)
abbrev fullColor (σ : W → Bool) (b : ℕ) := fanFullColor (P.coreColor σ) P.coreRoot (Fin b)

/-- Automatic strict leaf-source/protected-anchor certificate for the parent. -/
def parentLeafSource (b : ℕ) : LeafSource (P.parentSource b) (P.parentOutput b) :=
  fanLeafSource P.core P.coreRoot P.coreOutput_injective P.coreRoot_avoids

/-- The actual input source copy sends `(o,h,x)` to `(Y,U,X)`. -/
def inputSourceCopy (b : ℕ) (i : Fin b) : Copy S (P.fullSource b) :=
  (stemCopy P.core P.coreRoot i).comp P.inputIso.symm.toCopy

theorem inputSourceCopy_port (b : ℕ) (i : Fin b) : P.inputSourceCopy b i (out none) = none := by
  change stemCopy P.core P.coreRoot i (P.inputIso.symm (P.inputIso none)) = none
  rw [RelIso.symm_apply_apply]
  rfl

theorem inputSourceCopy_middle (b : ℕ) (i : Fin b) :
    P.inputSourceCopy b i P.anchor = some none := by
  change stemCopy P.core P.coreRoot i (P.inputIso.symm (P.inputIso (some none))) = some none
  rw [RelIso.symm_apply_apply]
  rfl

theorem inputSourceCopy_far (b : ℕ) (i : Fin b) :
    P.inputSourceCopy b i P.far = some (some none) := by
  change stemCopy P.core P.coreRoot i (P.inputIso.symm (P.inputIso (some (some P.coreRoot)))) = _
  rw [RelIso.symm_apply_apply, stemCopy_block, bouquetVertex_root]


/-- Every old nonport output is retained at precisely its replicated source
coordinate, including outputs internal to Q and any pre-existing folds. -/
theorem inputSourceCopy_output (b : ℕ) (i : Fin b) (r : M) :
    P.inputSourceCopy b i (out (some r)) = some (P.parentOutput b (some (i,r))) := by
  change stemCopy P.core P.coreRoot i
    (P.inputIso.symm (P.inputIso (some (some (P.coreOutput r))))) = _
  rw [RelIso.symm_apply_apply, stemCopy_block]
  rfl

/-- The promoted actual source port has the opposite old-port color. -/
theorem parent_port_color (σ : W → Bool) (hσ : ProperColor S σ) (b : ℕ) :
    P.parentColor σ b (P.parentOutput b none) = !(σ (out none)) := by
  change Bool.not (σ P.far) = Bool.not (σ (out none))
  rw [P.port_far_color hσ]

theorem full_order [Fintype W] (b : ℕ) :
    Fintype.card (Option (Option (BouquetVertex (Fin b) P.coreRoot))) =
      b * (Fintype.card W - 3) + 3 := by
  rw [fanFullSource_order, Fintype.card_fin]
  have he : Fintype.card P.CoreVertex - 1 = Fintype.card W - 3 := by
    have hc := P.core_order
    omega
  rw [he]

end PrefixSource

variable [Fintype W] [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact source-isomorphism invariance, including FULL source injectivity. -/
theorem tail_source_iso {A : Type*} [Fintype A]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} {T : SimpleGraph A}
    (hG : ∀ z, 0 < G.degree z) (hS : S.IsTree) (e : T ≃g S)
    (out : Option M → A) (side : V → Bool) (σ : W → Bool)
    (hside : ProperColor G side) (hσ : ProperColor S σ) (q : ℕ) :
    tail F S (e ∘ out) G side σ q = tail F T out G side (σ ∘ e) q := by
  unfold tail
  calc
    _ = orientedProb G S side σ (fun φ => Function.Injective (φ ∘ e) ∧
        Ample F G ((φ ∘ e) ∘ out) q) := by
      apply orientedProb_congr
      intro φ
      have hi : Function.Injective φ ↔ Function.Injective (φ ∘ e) := by
        constructor
        · exact fun h => h.comp e.injective
        · intro h a b he
          obtain ⟨a,rfl⟩ := e.surjective a
          obtain ⟨b,rfl⟩ := e.surjective b
          exact congrArg e (h he)
      exact and_congr hi Iff.rfl
    _ = _ := orientedProb_subtree G hG hS (e.isTree_iff.mpr hS).connected e.toCopy
      side σ hside hσ (fun ψ => Function.Injective ψ ∧ Ample F G (ψ ∘ out) q)

/-- **Complete direct HOMOGENEOUS prefix inequality for an arbitrary actual S**.

The parent pattern is `fanPattern F (Fin b)`, with `ba+1` nonroots and `bm+1`
roots. The actual parent source is Q-copies sharing only x, plus X-U; its
strict leaf/protected-anchor certificate is `P.parentLeafSource b`. No source
law or conditional independence is caller-assumed. The result is finite and
local and does not assert a universal low-beta upper bound.
-/
theorem homogeneous_prefix [Fintype M] [Fintype N]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (P : PrefixSource S out)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {b u q : ℕ} (hb : 1 ≤ b) (hu : 1 ≤ u)
    (hq : fanThreshold b (Fintype.card N) (Fintype.card M) u ≤ q) :
    (tail F S out G side σ q)^b ≤
      tail (fanPattern F (Fin b)) (P.parentSource b) (P.parentOutput b) G side (P.parentColor σ b) u +
        ((Nat.choose (b * (Fintype.card W - 3) + 3) 2 + (u-1) : ℕ) : ℝ) / d := by
  have hG (z : V) : 0 < G.degree z := by exact_mod_cast hd.trans_le (hmin z)
  have hi := tail_source_iso G F hG hS P.inputIso (stemOutput P.coreOutput) side σ hside hσ q
  rw [P.input_output_commutes, P.input_color hσ] at hi
  have hh := homogeneous_fan (I := Fin b) G F (P.core_tree hS) P.coreRoot P.coreOutput
    P.coreOutput_injective P.coreRoot_avoids side (P.coreColor σ) hside (P.coreColor_proper hσ)
    hd hmin (by simpa using hb) hu (by simpa using hq)
  have hc : Fintype.card P.CoreVertex - 1 = Fintype.card W - 3 := by
    have h := P.core_order
    omega
  simpa only [Fintype.card_fin, hc, ← hi] using hh

/-- The displayed cutoff `q=(ba+1)u+(b-1)m-a+1`, with equality and no slack. -/
theorem homogeneous_prefix_exact [Fintype M] [Fintype N]
    (F : SimpleGraph (Option M ⊕ N)) {S : SimpleGraph W} (hS : S.IsTree)
    {out : Option M → W} (P : PrefixSource S out)
    (side : V → Bool) (σ : W → Bool) (hside : ProperColor G side) (hσ : ProperColor S σ)
    {d : ℝ} (hd : 0 < d) (hmin : ∀ z, d ≤ (G.degree z : ℝ))
    {b u : ℕ} (hb : 1 ≤ b) (hu : 1 ≤ u) :
    (tail F S out G side σ ((b * Fintype.card N + 1) * u + (b-1) * Fintype.card M - Fintype.card N + 1))^b ≤
      tail (fanPattern F (Fin b)) (P.parentSource b) (P.parentOutput b) G side (P.parentColor σ b) u +
        ((Nat.choose (b * (Fintype.card W - 3) + 3) 2 + (u-1) : ℕ) : ℝ) / d :=
  homogeneous_prefix G F hS P side σ hside hσ hd hmin hb hu le_rfl

end Erdos571.UnitFrontier
