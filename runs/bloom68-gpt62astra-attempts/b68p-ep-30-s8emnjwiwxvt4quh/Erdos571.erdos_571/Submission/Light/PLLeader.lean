import Submission.Light.PLGrowth
import Submission.Light.PLPortProof
import Submission.Light.PLRelation
import Submission.Light.PLCensus
import Submission.Light.PLInterval
import Submission.Light.PLCatalogue

/-! # Link induction and dispatch on the structural pin witness

This is the combination layer. Its local support predicate is constructed by
`PLCompiler.support_all`. Smaller-page estimates are used for extracting good
ports, never as a hypothesis for a whole-page fibre bound.
-/
namespace PP.PL
open Filter Finset
noncomputable section
open Classical

/-- One of the proper intervals outside a central branch. -/
structure Exterior (T : Page) where
  i : ℕ
  j : ℕ
  lo : T.lo ≤ i
  nonempty : i<j
  hi : j≤T.hi
  proper : T.lo < i ∨ j<T.hi

def Exterior.page {T : Page} (a : Exterior T) := T.sub a.i a.j

/-- The five cases to be filled by the support libraries for each proper pin
set. `Peel` describes the local set-aside/charged/core output for unrestricted
families of subtree restrictions, not the desired smallness of the core. -/
inductive TestPlan {T U : Page} {h : T.lo<T.hi} (D : Tail T U) (K t : ℕ) {i : Pin T} (W : Foot T i) : Prop
  | short (P : TwoSlots W)
  | path (hf : 0<W.f) (pr : Peel W h K (fun w S => Nonempty (PathState D W t w S)))
  | zero (B : Middle T) (hf : 0<W.f) (no : B.O=∅) (pr : Peel W h K (NoCutState B W t))
  | one (B : Middle T) (L : Exterior T) (g a r : ℕ) (hg : g∈L.page.hubs) (hf : W.f=a+r+1)
      (hO : B.O=L.page.vertices) (hE : B.outside⊆L.page.edges) (cut : ∀ x∈B.M, x∈B.O → x=.hub g)
      (pr : Peel W h K (fun w S => Nonempty (OneState B W t a r w S)))
  | two (B : Middle T) (L R : Exterior T) (u v a r : ℕ) (hf : W.f=a+r+2)
      (layout : B.Pair L.page R.page u v) (pr : Peel W h K (fun w S => Nonempty (TwoState B W u t a r w S)))

variable {T U : Page} {h : T.lo<T.hi} {D : Tail T U} {K t : ℕ} {β : ℝ} {i : Pin T} {W : Foot T i}

theorem TestPlan.sift (P : TestPlan (h := h) D K t W) (hb : 0≤β) (ht : 0<t) (hk : 0<T.k)
    (rel : RelationLaw K) (tailgood : PortLaw β K U D.g)
    (outside : ∀ L : Exterior T, ∀ g∈L.page.hubs, PortLaw β K L.page g) : Sift T W h β K t := by
  cases P with
  | short p => exact p.sift W
  | path hf pr => exact path_sift hb ht hk W hf D tailgood pr
  | zero B hf hO pr => exact zero_sift hb hk W hf B hO pr
  | one B L g a r hg hf hO hE cut pr => exact one_sift hb ht hk W B g a r hf hO hE cut (outside L g hg) pr
  | two B L R u v a r hf layout pr =>
    exact two_cut_sift hb ht hk W B u v a r hf layout rel (outside L u layout.2.2.2.2.1) (outside R v layout.2.2.2.2.2) pr

/-- Support data indexed by the actual finite position functions used by the
census. The geometric classification and PR restoration are needed only once
per proper pin set. -/
structure Program {T U : Page} (h : T.lo<T.hi) (D : Tail T U) (K t : ℕ) where
  witness : (i : Pin T) → Foot T i
  cases : ∀ i, TestPlan (h := h) D K t (witness i)
  size : ∀ i, (witness i).f+1 ≤ (witness i).dom.card

/-- The local compile operation on finite position sets. No density,
threshold ordering, induction hypothesis, good-port input, relation estimate,
or full-page fibre bound occurs here. The same link length suffices for all
induction subproblems. -/
def Support (k : ℕ) := ∀ (T U : Page) (h : T.lo<T.hi), T.k=k → 2≤T.k → ∀ D : Tail T U,
  (D.l=T.k ∨ D.l=T.k+1) → ∀ K t : ℕ, 1≤K → 0<t → Nonempty (Program h D K t)

/-- Main induction with an explicit support boundary. In particular *no*
extremal or bounded-fibre step for the original T is an induction hypothesis. -/
theorem light_of_support {β : ℝ} (hb : 0<β) (T : Page) (h : T.lo<T.hi)
    (hk : 2≤T.k) (hβ : β*T.k<1) (hB : T.Budget β) (sup : Support T.k) : LightBound T β := by
  induction hn : T.p using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases Nat.eq_zero_or_pos T.p with p|p
    · exact light_zero T h p β hb.le
    obtain ⟨U,D,hu,hku,hbu,hpu,len⟩ := exists_tail h hk p hβ hB
    have hku' : 2≤U.k := hku ▸ hk
    have hu' := ih U.p (by omega) U hu hku' (hku ▸ hβ) hbu (hku ▸ sup) rfl
    have hsub (L : Exterior T) : LightBound L.page β := ih L.page.p
      (hn ▸ p_sub_lt L.lo L.nonempty L.hi L.proper) L.page L.nonempty hk hβ (budget_sub hB L.lo L.hi) sup rfl
    apply (lightBound_iff T β).mpr; intro t ht K hK c hc
    have hport := ports_of_light hb.le hK U (by omega) D.g D.gU hu'
    have hext (L : Exterior T) (g : ℕ) (hg : g∈L.page.hubs) := ports_of_light hb.le hK L.page (by change 0<T.k; omega) g hg (hsub L)
    obtain ⟨P⟩ := sup T U h rfl hk D len K t hK ht
    apply close_catalogue h hK hB P.witness (census hb.le T h hk K c hc) (fun w i => foot_extensions hk (P.witness i) (P.size i) w)
    intro i q
    obtain ⟨C,hC⟩ := (P.cases i).sift hb.le ht (by omega) (relation_law K) hport hext q
    exact ⟨C,hC.mono (fun _ hw _ no => hw no)⟩

end
end PP.PL
