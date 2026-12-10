import Submission.E571.PathTools

/-! Changing avoidance/packing thresholds, and extending a link by one fresh endpoint. -/
noncomputable section
open SimpleGraph Function
open scoped Classical BigOperators
namespace Erdos571.Upper
open PathTools
variable {V : Type*} {G : SimpleGraph V} {q A P : ℕ} {u v : V}

/-- Private images of an injective path. -/
def pathInterior (f : (Path q).Copy G) : Finset V := Finset.univ.image (fun c : Cut q => f c.val)
@[simp] theorem mem_pathInterior {f : (Path q).Copy G} {y : V} :
    y ∈ pathInterior f ↔ ∃ c : Cut q, f c.val = y := by simp [pathInterior]

theorem card_pathInterior_le (f : (Path q).Copy G) : (pathInterior f).card ≤ q+1 := by
  calc
    _ ≤ Finset.univ.card (α := Cut q) := Finset.card_image_le
    _ ≤ q+1 := by simpa using Fintype.card_le_of_injective (Subtype.val : Cut q → Fin (q+1)) Subtype.val_injective

/-- A family of distinct labelled path copies disjoint off their common ends. -/
def HasPathPacking (G : SimpleGraph V) (q p : ℕ) (u v : V) : Prop :=
  ∃ F : Finset ((Path q).Copy G), F.card = p ∧ (∀ f ∈ F, f 0 = u ∧ f (Fin.last q) = v) ∧
    (F : Set ((Path q).Copy G)).PairwiseDisjoint pathInterior

namespace Link

theorem mono_threshold (h : Link G q A u v) {B : ℕ} (hB : B ≤ A) : Link G q B u v :=
  fun S hS => h S (hS.trans hB)

theorem ends_ne (h : Link G q A u v) (hq : 0 < q) : u ≠ v := by
  obtain ⟨f,hu,hv,_⟩ := h ∅ (by simp)
  intro he
  have e := f.injective (hu.trans (he.trans hv.symm))
  have : 0 = q := congrArg Fin.val e
  omega

/-- Greedily avoid the union of the preceding private images. The condition `2 ≤ q`
ensures that the fresh labelled copies really are different. -/
theorem to_packing (h : Link G q A u v) (hq : 2 ≤ q) (p : ℕ) (hA : (p-1)*(q+1) ≤ A) :
    HasPathPacking G q p u v := by
  classical
  induction p with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ p ih =>
    obtain ⟨F,hF,he,hd⟩ := ih ((Nat.mul_le_mul_right _ (show p-1 ≤ p by omega)).trans (by simpa using hA))
    let S := F.biUnion pathInterior
    have hS : S.card ≤ A := calc
      _ ≤ ∑ f ∈ F, (pathInterior f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ F, (q+1) := Finset.sum_le_sum fun f _ => card_pathInterior_le f
      _ ≤ A := by simpa [hF] using hA
    obtain ⟨f,h₀,h₁,hf⟩ := h S hS
    have dis (g) (hg : g ∈ F) : Disjoint (pathInterior f) (pathInterior g) := by
      refine Finset.disjoint_left.mpr ?_
      intro y hy hgy
      obtain ⟨c,rfl⟩ := mem_pathInterior.mp hy
      exact hf c.val c.prop.1 c.prop.2 (Finset.mem_biUnion.mpr ⟨g,hg,hgy⟩)
    let x : Fin (q+1) := ⟨1,by omega⟩
    have hx : f x ∈ pathInterior f := mem_pathInterior.mpr ⟨⟨x,fun he => by have : 1 = 0 := congrArg Fin.val he; omega,
      fun he => by have : 1 = q := congrArg Fin.val he; omega⟩,rfl⟩
    have hn : f ∉ F := fun hf => Finset.disjoint_left.mp (dis f hf) hx hx
    refine ⟨insert f F, by simp [hn,hF], ?_, ?_⟩
    · intro g hg; rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ⟨h₀,h₁⟩
      · exact he g hg
    · rw [Finset.coe_insert]; exact hd.insert (fun g hg _ => dis g hg)

/-- A packing of more than `P` copies passes every avoidance test of size `≤ P`. -/
theorem of_packing {p : ℕ} (h : HasPathPacking G q p u v) (hp : P < p) : Link G q P u v := by
  classical
  obtain ⟨F,hF,he,hd⟩ := h
  intro S hS
  have hex : ∃ f ∈ F, Disjoint (pathInterior f) S := by
    by_contra! hn
    have hits (f : F) : ∃ z : S, z.val ∈ pathInterior f.val := by
      obtain ⟨z,hz,hz'⟩ := Finset.not_disjoint_iff.mp (hn f.val f.prop)
      exact ⟨⟨z,hz'⟩,hz⟩
    choose z hz using hits
    have inj : Injective z := by
      intro a b e
      by_contra ne
      have hb : a.val ≠ b.val := fun h => ne (Subtype.ext h)
      exact Finset.disjoint_left.mp (hd a.prop b.prop hb) (hz a) (e ▸ hz b)
    have hc := Fintype.card_le_of_injective z inj
    simp only [Fintype.card_coe,hF] at hc
    omega
  obtain ⟨f,hf,hd⟩ := hex
  exact ⟨f,(he f hf).1,(he f hf).2,fun x hx hx' => Finset.disjoint_left.mp hd (mem_pathInterior.mpr ⟨⟨x,hx,hx'⟩,rfl⟩)⟩

end Link
namespace PathTools

/-- Build a path hom by checking only the forward unit steps. -/
def ofSteps (f : Fin (q+1) → V) (h : ∀ i : Fin q, G.Adj (f i.castSucc) (f i.succ)) : Path q →g G where
  toFun := f
  map_rel' {a b} hab := by
    have aux (a b : Fin (q+1)) (he : a.val + 1 = b.val) : G.Adj (f a) (f b) := by
      let i : Fin q := ⟨a.val,by have := b.isLt; omega⟩
      simpa only [show i.castSucc = a from Fin.ext rfl, show i.succ = b from Fin.ext he] using h i
    rcases pathGraph_adj.mp hab with he | he
    · exact aux _ _ he
    · exact (aux _ _ he).symm

/-- Put a new, reserved vertex at the front of a copy. -/
def prepend {w : V} (f : (Path q).Copy G) (he : G.Adj w (f 0)) (hw : w ∉ Set.range f) :
    (Path (q+1)).Copy G :=
  (ofSteps (Fin.cons w f) (by
    intro i
    induction i using Fin.cases with
    | zero => exact he
    | succ j =>
      simp only [Fin.castSucc_succ, Fin.cons_succ]
      exact f.toHom.map_adj (pathGraph_adj.mpr (Or.inl rfl)))).toCopy
    (Fin.cons_injective_of_injective hw f.injective)

@[simp] theorem prepend_zero {w : V} (f : (Path q).Copy G) (he hw) : prepend f (w := w) he hw 0 = w := rfl
@[simp] theorem prepend_succ {w : V} (f : (Path q).Copy G) (he hw) (j : Fin (q+1)) :
    prepend f (w := w) he hw j.succ = f j := rfl
end PathTools

/-- One fresh step. The intermediate tip is chosen outside `S`, and the old link
avoids `insert w S`; `w ≠ b` is essential. Used in both padding and folding. -/
theorem Link.of_neighbors {s P : ℕ} {w b : V} (hwb : w ≠ b) (Y : Finset V) (hY : P < Y.card)
    (hy : ∀ x ∈ Y, G.Adj w x ∧ Link G s (P+1) x b) : Link G (s+1) P w b := by
  classical
  intro S hS
  obtain ⟨x,hx,hxS⟩ := Finset.exists_mem_notMem_of_card_lt_card (hS.trans_lt hY)
  obtain ⟨hwx,hl⟩ := hy x hx
  obtain ⟨f,hf,hb,ha⟩ := hl (insert w S) ((Finset.card_insert_le _ _).trans (by omega))
  have hw : w ∉ Set.range f := by
    rintro ⟨j,hj⟩
    by_cases hj₀ : j = 0
    · subst j; exact hwx.ne (hj.symm.trans hf)
    by_cases hj₁ : j = Fin.last s
    · subst j; exact hwb (hj.symm.trans hb)
    exact ha j hj₀ hj₁ (Finset.mem_insert.mpr (Or.inl hj))
  let g := prepend f (hf ▸ hwx) hw
  refine ⟨g,rfl,show f (Fin.last s) = b from hb,?_⟩
  intro j hj₀ hj₁
  induction j using Fin.cases with
  | zero => contradiction
  | succ j =>
    change f j ∉ S
    by_cases hj : j = 0
    · simpa [hj,hf] using hxS
    · have hn : j ≠ Fin.last s := fun e => hj₁ (congrArg Fin.succ e)
      exact fun hs => ha j hj hn (Finset.mem_insert_of_mem hs)

end Erdos571.Upper
