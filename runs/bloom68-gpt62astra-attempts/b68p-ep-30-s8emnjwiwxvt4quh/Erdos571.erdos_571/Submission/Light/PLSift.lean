import Submission.Light.PLNeg
import Submission.Light.PLRows
import Submission.Light.PLPortLaw
import Submission.Light.PLPathCore
import Submission.Light.PLShort

/-! # Quantified local sieve contracts. Only the resulting cap is B-dependent. -/
namespace PP.PL
open Filter Finset
noncomputable section
open Classical
local instance siftFunDecEq {α β : Type} : DecidableEq (α → β) := fun _ _ => propDecidable _
variable {T U : Page} {i : Pin T} (W : Foot T i) {K : ℕ} (w : Host K)

abbrev Restr (W : Foot T i) (w : Host K) := W.dom → Fin w.n

def Sift (T : Page) {i : Pin T} (W : Foot T i) (h : T.lo<T.hi) (β : ℝ) (K t : ℕ) :=
  ∀ q : ℕ, ∃ cap : ℕ→ℕ, ∀ᶠ w in regime β K, ¬Oriented T t w.G w.col w.b →
    ∃ keep lost : Finset (Restr W w), (pages T h w).image W.proj ⊆ keep∪lost ∧
      W.Hits keep (cap w.B) ∧ q*lost.card ≤ w.n*w.d^W.f

/-- Explicit handoff from generic peeling and restoration. `R` describes
restored, avoiding realizations for each core reference together with the
geometric counting data. It does NOT assert that a large core is impossible. -/
def Peel (h : T.lo<T.hi) (K : ℕ) (R : (w : Host K) → Finset (Restr W w) → Prop) :=
  ∃ N M : ℕ→ℕ, ∀ w : Host K, ∃ small charged core : Finset (Restr W w),
    (pages T h w).image W.proj ⊆ small∪charged∪core ∧ W.Hits small (N w.B) ∧
    charged.card ≤ M w.B*(w.n*(K*w.d)^(W.f-1)) ∧ R w core

theorem sift_peel {h : T.lo<T.hi} {β : ℝ} (hb : 0≤β) {t K : ℕ} (hf : 0<W.f)
    (R : (w : Host K) → Finset (Restr W w) → Prop) (pr : Peel W h K R)
    (force : ∀ q : ℕ, ∀ᶠ w in regime β K, ∀ S : Finset (Restr W w), R w S → w.n*w.d^W.f ≤ q*S.card → Oriented T t w.G w.col w.b) :
    Sift T W h β K t := by
  intro q; obtain ⟨N,M,hpr⟩ := pr; refine ⟨N,?_⟩
  exact negate_core hb hf (A := fun w => (pages T h w).image W.proj) (Bound := fun w S => W.Hits S (N w.B))
    (goal := fun w => Oriented T t w.G w.col w.b) (Core := R) (M := M) (q := q) hpr (force (2*q))

theorem TwoSlots.sift (P : TwoSlots W) {h : T.lo<T.hi} {β : ℝ} {K t : ℕ} : Sift T W h β K t :=
  fun q => ⟨id,(two_sieve W P K q).mono fun _ hw _ => hw⟩

/-- PR/PG/PS path outputs on the same oriented family of restrictions.
No field mentions a good port, density of the core, or the extremal conclusion. -/
structure PathState (D : Tail T U) (W : Foot T i) (t : ℕ) (w : Host K) (S : Finset (Restr W w)) where
  head : Bool
  row : Alignment W.f D.l head (flipN (depth T (.hub D.g)) w.b)
  p : Restr W w → ℕ → Fin w.n
  edge : ∀ x∈S, ∀ j < W.f, w.G.Adj (p x j) (p x (j+1))
  simple : ∀ x∈S, ∀ s≤W.f, ∀ i≤W.f, p x s=p x i → s=i
  faithful : ∀ x∈S, ∀ y∈S, (∀ i≤W.f, p x i=p y i) → x=y
  shade : ∀ x∈S, ∀ i≤W.f, w.col (p x i)=flipN i (if row.reverse then flipN W.f head else head)
  cont : (S.image (suffix W.f row.shift p)).card ≤ w.n*(K*w.d)^(W.f-row.shift-1)
  pinned : ∀ z, (slice S (fun x => p x (row.shift+1)) z).card ≤ (K*w.d)^W.f
  restore : ∀ x∈S, ∀ F : Finset (Fin w.n), F.card ≤ t*(D.A.card+T.vertices.card)+D.A.card →
      Nonempty (Segment w.G D.l (p x row.shift) (p x (W.f-((D.l-W.f-row.shift)%2))) F)

/-- Close a §5 test for every requested error q, using just one good-port
request for both alignment rows and both prescribed orientations. -/
theorem path_sift {h : T.lo<T.hi} {β : ℝ} (hb : 0≤β) {K t : ℕ} (ht : 0<t) (hk : 0<T.k)
    (W : Foot T i) (hf : 0<W.f) (D : Tail T U) (ports : PortLaw β K U D.g)
    (pr : Peel W h K (fun w S => Nonempty (PathState D W t w S))) : Sift T W h β K t := by
  apply sift_peel W hb hf _ pr; intro q
  let H := 2*q*K^(W.f-1)
  filter_upwards [ports t ht H 1 (2*q*K^W.f),eventually_degree hb K (fun _ => 1),eventually_order β K (fun _ => 1)] with w rare hd hn
  intro S ⟨P⟩ hmass
  let side := !(flipN (depth T (.hub D.g)) w.b)
  let bad := badPorts U D.g t H 1 w side
  have hlen := P.row.distinct
  have hH : W.f-P.row.shift-1+P.row.shift = W.f-1 := by omega
  apply D.force_path hk w.proper P.row S P.p w.deg hn hd hmass P.edge P.simple P.faithful P.shade _ bad (rare side)
    (fun z _ => P.pinned z) _ P.restore
  · exact P.cont
  · intro z hz hbad; rw [hH]; exact port_of_not_bad hz hbad

end
end PP.PL
