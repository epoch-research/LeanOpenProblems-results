import Submission.SplitTight
import Submission.ComplexModel
import Submission.PrefixGeometry

/-! # Lift tight exceptional positions back to a native residue chart

The field of scalars need not embed in `ℂ`; only one finite diagram is transported,
with every true mark and every unary record multiplicity unchanged. The final list
is returned in the *original* residue plane and counts the original marked centers.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.ResidueTight
open SplitTable Finset
universe u v w z k b
variable {F I J K E U V : Type*} [Field F] [DecidableEq F] [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- All spatial functions are extended off the rosters, where they are never tested. -/
structure Chart (F I J K E : Type*) [Field F] where
  M : Finset E
  a : E → I
  b : E → J
  c : E → K
  la : I → F×F
  lb : J → F×F
  x : K → F
  p : E → F×F
  onA : ∀ e ∈ M, (p e).1*(la (a e)).1+(la (a e)).2 = (p e).2
  onB : ∀ e ∈ M, (p e).1*(lb (b e)).1+(lb (b e)).2 = (p e).2
  onC : ∀ e ∈ M, (p e).1 = x (c e)
  distinct : ∀ e ∈ M, la (a e) ≠ lb (b e)

namespace Chart
variable (D : Chart F I J K E)
abbrev A := D.M.image D.a
abbrev B := D.M.image D.b
abbrev C := D.M.image D.c
abbrev positions := D.M.image D.p

def RepQuota (q n : ℕ) : Prop := ∀ S⊆D.M, SectionOn S D.a D.la → SectionOn S D.b D.lb → SectionOn S D.c D.x → q*S.card ≤ n^2

def ExactQuota (Q : ℕ→ℕ) : Prop := ∀ i j x, (D.M.filter (fun e ↦ D.la (D.a e)=i ∧ D.lb (D.b e)=j ∧ D.x (D.c e)=x)).card ≤
  Q (wt D.A D.la i + wt D.B D.lb j + wt D.C D.x x)

/-- A quota for any genuine submask with two fixed slopes, not necessarily all
marks using those slopes: line/column classes can sharply reduce the size. -/
def FixedQuota (Q : ℕ→ℕ) : Prop := ∀ S⊆D.M,
    (∀ e∈S, ∀ f∈S, (D.la (D.a e)).1=(D.la (D.a f)).1) →
    (∀ e∈S, ∀ f∈S, (D.lb (D.b e)).1=(D.lb (D.b f)).1) →
    ∀ n, (S.image D.a).card + (S.image D.b).card + (S.image D.c).card ≤ n → S.card ≤ Q n

private lemma image_le_wt [DecidableEq U] (A : Finset I) (l : I → U) (S : Finset E) (a : E → I) (t : U)
    (ha : ∀ e∈S, a e∈A) (heq : ∀ e∈S, l (a e)=t) : (S.image a).card ≤ wt A l t :=
  card_le_card (fun i hi ↦ by obtain ⟨e,he,rfl⟩ := mem_image.mp hi; exact mem_filter.mpr ⟨ha e he,heq e he⟩)

theorem FixedQuota.exact {Q : ℕ→ℕ} (hf : D.FixedQuota Q) : D.ExactQuota Q := by
  intro i j x
  let S := D.M.filter fun e ↦ D.la (D.a e)=i ∧ D.lb (D.b e)=j ∧ D.x (D.c e)=x
  have ha e (he : e∈S) := (mem_filter.mp he).2.1
  have hb e (he : e∈S) := (mem_filter.mp he).2.2.1
  have hc e (he : e∈S) := (mem_filter.mp he).2.2.2
  exact hf S (filter_subset ..) (fun e he f hh ↦ congrArg Prod.fst ((ha e he).trans (ha f hh).symm))
    (fun e he f hh ↦ congrArg Prod.fst ((hb e he).trans (hb f hh).symm)) _
    (Nat.add_le_add (Nat.add_le_add
      (image_le_wt _ _ _ _ i (fun _ he ↦ mem_image_of_mem _ (mem_filter.mp he).1) ha)
      (image_le_wt _ _ _ _ j (fun _ he ↦ mem_image_of_mem _ (mem_filter.mp he).1) hb))
      (image_le_wt _ _ _ _ x (fun _ he ↦ mem_image_of_mem _ (mem_filter.mp he).1) hc))

private def flatten (T : Finset (F×F)) : Finset F := T.image Prod.fst ∪ T.image Prod.snd
private theorem in_flatten {T : Finset (F×F)} {t : F×F} (h : t∈T) : t.1∈flatten T ∧ t.2∈flatten T :=
  ⟨mem_union_left _ (mem_image_of_mem _ h),mem_union_right _ (mem_image_of_mem _ h)⟩
private def pmap (g : F→ℂ) (p : F×F) := (g p.1, g p.2)

/-- `g` need not be a homomorphism on all of the ambient field. -/
private theorem transport [CharZero F] (T : Finset F) : ∃ g : F→ℂ, Set.InjOn g ↑T ∧
    ∀ x∈T, ∀ a∈T, ∀ b∈T, ∀ y∈T, x*a+b=y → g x*g a+g b=g y := by
  classical
  obtain ⟨L,hL,⟨φ⟩⟩ := ComplexModel.finite_embed T
  let g (x : F) : ℂ := if h:x∈L then φ ⟨x,h⟩ else 0
  have hx (x : F) (h : x∈T) : g x = φ ⟨x,hL h⟩ := dif_pos (hL h)
  refine ⟨g, fun x h₁ y h₂ he ↦ ?_, fun x h₁ a h₂ b h₃ y h₄ he ↦ ?_⟩
  · rw [hx _ h₁,hx _ h₂] at he
    exact congrArg Subtype.val (φ.injective he)
  · rw [hx _ h₁,hx _ h₂,hx _ h₃,hx _ h₄,←map_mul,←map_add]
    exact congrArg φ (Subtype.ext he)

private theorem embed_wt [DecidableEq U] [DecidableEq V] (S : Finset I) (l : I→U) (g : U→V)
    {i : I} (hi : i∈S) (hg : Set.InjOn g ↑(S.image l)) :
    wt S (g ∘ l) (g (l i)) = wt S l (l i) := by
  unfold wt; apply congrArg card
  apply filter_congr; intro j hj
  exact ⟨hg (mem_image_of_mem _ hj) (mem_image_of_mem _ hi),congrArg g⟩

/-- A common transfer certificate. It records equalities on the original finite
class lists, not merely on individual marks (needed for multiplicities). -/
private structure Embed (D : Chart F I J K E) where
  g : F → ℂ
  inL : Set.InjOn (pmap g) ↑(D.A.image D.la ∪ D.B.image D.lb)
  inX : Set.InjOn g ↑(D.C.image D.x)
  inP : Set.InjOn (pmap g) ↑D.positions
  onA : ∀ e∈D.M, AffineCutting.OnLine (pmap g (D.p e)) (pmap g (D.la (D.a e)))
  onB : ∀ e∈D.M, AffineCutting.OnLine (pmap g (D.p e)) (pmap g (D.lb (D.b e)))

private theorem embed [CharZero F] : Nonempty (Embed D) := by
  let L := D.A.image D.la ∪ D.B.image D.lb
  let T := flatten L ∪ flatten D.positions ∪ D.C.image D.x
  obtain ⟨g,hg,hmul⟩ := transport T
  have hl {p : F×F} (h : p∈L) : p.1∈T ∧ p.2∈T := by
    obtain ⟨hf,hs⟩ := in_flatten h
    exact ⟨mem_union_left _ (mem_union_left _ hf),mem_union_left _ (mem_union_left _ hs)⟩
  have hp {p : F×F} (h : p∈D.positions) : p.1∈T ∧ p.2∈T := by
    obtain ⟨hf,hs⟩ := in_flatten h
    exact ⟨mem_union_left _ (mem_union_right _ hf),mem_union_left _ (mem_union_right _ hs)⟩
  have hInj {S : Finset (F×F)} (h : ∀ p∈S, p.1∈T ∧ p.2∈T) : Set.InjOn (pmap g) ↑S := by
    intro x hx y hy hxy
    exact Prod.ext (hg (h x hx).1 (h y hy).1 (congrArg Prod.fst hxy)) (hg (h x hx).2 (h y hy).2 (congrArg Prod.snd hxy))
  refine ⟨⟨g,hInj (fun _ ↦ hl),hg.mono (fun p h ↦ mem_union_right _ h),hInj (fun _ ↦ hp),?_,?_⟩⟩
  · intro e he
    obtain ⟨h1,h2⟩ := hl (mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ he) : D.la (D.a e)∈D.A.image D.la))
    obtain ⟨h3,h4⟩ := hp (mem_image_of_mem D.p he)
    exact hmul _ h3 _ h1 _ h2 _ h4 (D.onA e he)
  · intro e he
    obtain ⟨h1,h2⟩ := hl (mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ he) : D.lb (D.b e)∈D.B.image D.lb))
    obtain ⟨h3,h4⟩ := hp (mem_image_of_mem D.p he)
    exact hmul _ h3 _ h1 _ h2 _ h4 (D.onB e he)

private def Embed.table (m : Embed D) : Table I J K E where
  A := D.A; B := D.B; C := D.C; M := D.M; a := D.a; b := D.b; c := D.c
  la := pmap m.g ∘ D.la; lb := pmap m.g ∘ D.lb; x := m.g ∘ D.x; p := pmap m.g ∘ D.p
  memA := fun _ he ↦ mem_image_of_mem _ he
  memB := fun _ he ↦ mem_image_of_mem _ he
  memC := fun _ he ↦ mem_image_of_mem _ he
  onA := m.onA; onB := m.onB; onC := fun e he ↦ congrArg m.g (D.onC e he)
  distinct := fun e he h ↦ D.distinct e he (m.inL (mem_union_left _ (mem_image_of_mem _ (mem_image_of_mem _ he)))
    (mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ he))) h)

private theorem Embed.exact (m : Embed D) {Q} (h : D.ExactQuota Q) : (m.table D).ExactQuota Q := by
  intro u v y
  let pA := pmap m.g
  let S := D.M.filter fun e ↦ pA (D.la (D.a e))=u ∧ pA (D.lb (D.b e))=v ∧ m.g (D.x (D.c e))=y
  change S.card ≤ Q (wt D.A (pA ∘ D.la) u + wt D.B (pA ∘ D.lb) v + wt D.C (m.g ∘ D.x) y)
  by_cases hh : S.Nonempty
  · obtain ⟨e,he⟩ := hh
    obtain ⟨heM,hi,hj,hx⟩ := mem_filter.mp he
    let a := D.la (D.a e)
    let b := D.lb (D.b e)
    let x := D.x (D.c e)
    have has := m.inL.mono (Finset.coe_subset.mpr (subset_union_left : D.A.image D.la ⊆ D.A.image D.la ∪ D.B.image D.lb))
    have hbs := m.inL.mono (Finset.coe_subset.mpr (subset_union_right : D.B.image D.lb ⊆ D.A.image D.la ∪ D.B.image D.lb))
    have hs : S ⊆ D.M.filter (fun f ↦ D.la (D.a f)=a ∧ D.lb (D.b f)=b ∧ D.x (D.c f)=x) := by
      intro f hf
      obtain ⟨hfM,hi',hj',hx'⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨hfM,has (mem_image_of_mem _ (mem_image_of_mem _ hfM)) (mem_image_of_mem _ (mem_image_of_mem _ heM)) (hi'.trans hi.symm),
        hbs (mem_image_of_mem _ (mem_image_of_mem _ hfM)) (mem_image_of_mem _ (mem_image_of_mem _ heM)) (hj'.trans hj.symm),
        m.inX (mem_image_of_mem _ (mem_image_of_mem _ hfM)) (mem_image_of_mem _ (mem_image_of_mem _ heM)) (hx'.trans hx.symm)⟩
    rw [← hi,← hj,← hx,embed_wt _ _ _ (mem_image_of_mem _ heM) has,
      embed_wt _ _ _ (mem_image_of_mem _ heM) hbs,embed_wt _ _ _ (mem_image_of_mem _ heM) m.inX]
    exact (card_le_card hs).trans (h a b x)
  · simp [not_nonempty_iff_eq_empty.mp hh]

private theorem section_precomp {S : Finset E} {a : E→I} {l : I→U} {g : U→V}
    (h : SectionOn S a (g ∘ l)) : SectionOn S a l := fun i hi j hj he ↦ h i hi j hj (congrArg g he)

private theorem Embed.rep (m : Embed D) {q n : ℕ} (h : D.RepQuota q n) : (m.table D).RepQuota q n :=
  fun S hs ha hb hc ↦ h S hs (section_precomp (g := pmap m.g) ha) (section_precomp (g := pmap m.g) hb) (section_precomp (g := m.g) hc)

private theorem Embed.pull (m : Embed D) (T : Finset ℙ) : ∃ P⊆D.positions, P.card ≤ T.card ∧
    (D.M.filter (fun e ↦ D.p e ∉ P)) = D.M.filter (fun e ↦ pmap m.g (D.p e) ∉ T) := by
  let P := D.positions.filter fun p ↦ pmap m.g p ∈ T
  refine ⟨P,filter_subset ..,card_le_card_of_injOn (pmap m.g) (fun p hp ↦ (mem_filter.mp hp).2)
    (m.inP.mono (coe_subset.mpr (filter_subset ..))),?_⟩
  apply filter_congr; intro e he
  simp only [P,mem_filter,mem_image_of_mem _ he,true_and]

/-- Uniform across *all* characteristic-zero residue fields. No global embedding
of the field, compatible absolute values, or real form of the charts is assumed. -/
theorem tight (d h : ℕ) (Q : ℕ→ℕ) (hQ : ∀ j, ∃ H₀, ∀ t, H₀<t → j*Q t≤t^2) :
    ∃ q₀ J₀ : ℕ, ∀ {F : Type k} {I : Type u} {J : Type v} {K : Type w} {E : Type z}
      [Field F] [CharZero F] [DecidableEq F] [DecidableEq I] [DecidableEq J] [DecidableEq K]
      (D : Chart F I J K E) (n : ℕ), 0<n → D.A.card≤n → D.B.card≤n → D.C.card≤n →
      PairCap D.M D.a D.b d → PairCap D.M D.a D.c d → PairCap D.M D.b D.c d →
      D.RepQuota q₀ n → D.ExactQuota Q →
      ∃ P ⊆ D.positions, P.card ≤ J₀ ∧ h*(D.M.filter (fun e ↦ D.p e∉P)).card ≤ n^2 := by
  obtain ⟨q₀,J₀,H₀⟩ := split_tight.{u,v,w,z} d h Q hQ
  refine ⟨q₀,J₀,fun D n hnp hA hB hC hAB hAC hBC hr hf ↦ ?_⟩
  obtain ⟨m⟩ := D.embed
  obtain ⟨T,_,hT,hs⟩ := H₀ _ _ _ _ (m.table D) n hnp ⟨hAB,hAC,hBC⟩ ⟨hA,hB,hC⟩ (m.rep D hr) (m.exact D hf)
  obtain ⟨P,hP,hP',he⟩ := m.pull D T
  exact ⟨P,hP,hP'.trans hT,he ▸ hs⟩

end Chart
end Erdos104.ResidueTight

namespace Erdos104.PrefixGeometry.Data.Atlas
open SplitTable ResidueTight Finset
universe uF uG uI uJ uK uE
variable {F G E I J W : Type*} [Field F] [LinearOrderedCommGroupWithZero G] {v : Valuation F G}
    {D : Data v E I J W} {M : Finset E}

/-- The identifiers are *full geometric lines* in the actual residue plane. -/
abbrev lineA (L : D.Atlas M) (i : I) : K v × K v := (red v (D.sA i),L.iA i)
abbrev lineB (L : D.Atlas M) (j : J) : K v × K v := (red v (D.sB j),L.iB j)

def asChart (L : D.Atlas M) (h : ∀ e∈M, red v (D.sA (D.a e)) ≠ red v (D.sB (D.b e))) : Chart (K v) I J W E where
  M := M; a := D.a; b := D.b; c := D.c; la := L.lineA; lb := L.lineB; p := L.box.pos; x := L.absc
  onA := fun e he ↦ by simpa only [lineA,mul_comm] using (L.chartA e he).symm
  onB := fun e he ↦ by simpa only [lineB,mul_comm] using (L.chartB e he).symm
  onC := L.chartC
  distinct := fun e he hEq ↦ h e he (congrArg Prod.fst hEq)

/-- No curve, height bound, or finite value group needed. The second external
quota is hereditary on submasks with **globally fixed slopes**, independent
of this choice of atlas, and the representative quota tests only actual marks. -/
theorem tight_positions (d h : ℕ) (Q : ℕ→ℕ) (hQ : ∀ j, ∃ H₀, ∀ t, H₀<t → j*Q t≤t^2) :
    ∃ q₀ J₀ : ℕ, ∀ {F : Type uF} {G : Type uG} [Field F] [LinearOrderedCommGroupWithZero G]
      {v : Valuation F G} [CharZero (K v)] [DecidableEq (K v)] {I : Type uI} {J : Type uJ} {W : Type uK} {E : Type uE}
      [DecidableEq I] [DecidableEq J] [DecidableEq W] {D : Data v E I J W} {M : Finset E} (L : D.Atlas M) (n : ℕ),
      (∀ e∈M, red v (D.sA (D.a e)) ≠ red v (D.sB (D.b e))) →
      0<n → (M.image D.a).card≤n → (M.image D.b).card≤n → (M.image D.c).card≤n →
      PairCap M D.a D.b d → PairCap M D.a D.c d → PairCap M D.b D.c d →
      (∀ S⊆M, SectionOn S D.a L.lineA → SectionOn S D.b L.lineB → SectionOn S D.c L.absc → q₀*S.card ≤ n^2) →
      (∀ S⊆M, (∀ e∈S, ∀ f∈S, red v (D.sA (D.a e))=red v (D.sA (D.a f))) →
        (∀ e∈S, ∀ f∈S, red v (D.sB (D.b e))=red v (D.sB (D.b f))) →
        ∀ k, (S.image D.a).card+(S.image D.b).card+(S.image D.c).card≤k → S.card≤Q k) →
      ∃ P ⊆ M.image L.box.pos, P.card ≤ J₀ ∧ h*(M.filter (fun e ↦ L.box.pos e∉P)).card ≤ n^2 := by
  obtain ⟨q₀,J₀,H₀⟩ := Chart.tight.{uI,uJ,uK,uE,uF} d h Q hQ
  refine ⟨q₀,J₀,fun L n htrans hnp hA hB hC hAB hAC hBC hr hf ↦ ?_⟩
  let A := L.asChart htrans
  exact H₀ A n hnp hA hB hC hAB hAC hBC hr (Chart.FixedQuota.exact A hf)
end Erdos104.PrefixGeometry.Data.Atlas
