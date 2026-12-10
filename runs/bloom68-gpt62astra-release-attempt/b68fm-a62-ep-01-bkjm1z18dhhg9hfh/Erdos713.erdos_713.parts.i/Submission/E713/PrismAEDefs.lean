import Submission.E713.PrismCountDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter Topology SimpleGraph
namespace Erdos713Partial.Prism

noncomputable def rate {X : Type*} (p : X → Prop) : ℝ := (num p : ℝ)/(Nat.card X : ℝ)
/-- All but a vanishing proportion on a sequence of finite types. -/
def UA {X : ℕ → Type*} (p : ∀ i, X i → Prop) : Prop :=
  Tendsto (fun i ↦ rate (fun x ↦ ¬p i x)) atTop (𝓝 0)

structure Table (V : Type) where
  tr : V → Equiv.Perm V
  inv : ∀ x y, tr x (tr x y) = y
  dom : V → V → Prop
  commD : ∀ {x y}, dom x y → dom y x
  comm : ∀ {x y}, dom x y → tr x y = tr y x
  invD : ∀ {x y}, dom x y → dom x (tr x y)
  distinct : ∀ {x y}, dom x y → x ≠ y ∧ x ≠ tr x y ∧ y ≠ tr x y

structure Closed {V : Type} (G : SimpleGraph V) (t : Table V) : Prop where
  cc : ∀ {x y}, t.dom x y → Nat.card (G.commonNeighbors x y) = 3
  complete : ∀ {x y h}, t.dom x y → G.Adj x h → G.Adj y h → G.Adj (t.tr x y) h
  back : ∀ {x y u v}, t.dom x y → u ∈ G.commonNeighbors x y → v ∈ G.commonNeighbors x y → u ≠ v →
    G.commonNeighbors u v = {x,y,t.tr x y}
  flags : ∀ h, num (fun p : V × V ↦ t.dom p.1 p.2 ∧ G.Adj h p.1 ∧ G.Adj h p.2) ≤ 3*Nat.card V

structure Hosts where
  n : ℕ → ℕ
  grows : Tendsto n atTop atTop
  G : (i : ℕ) → SimpleGraph (Fin (n i))
  free : ∀ i, J.Free (G i)

noncomputable def Hosts.edges (hs : Hosts) (i : ℕ) : ℕ := by classical exact (hs.G i).edgeFinset.card

def AtPeak (hs : Hosts) : Prop := Tendsto
  (fun i ↦ (hs.edges i : ℝ)/(hs.n i : ℝ)^(3/2 : ℝ)) atTop (𝓝 (Real.sqrt 3 / 2))

noncomputable def Hosts.D (hs : Hosts) (i : ℕ) : ℕ := by classical exact Finset.univ.sup (fun v ↦ (hs.G i).degree v)

structure Covered (hs : Hosts) where
  t : (i : ℕ) → Table (Fin (hs.n i))
  closed : ∀ i, Closed (hs.G i) (t i)
  cover : UA (fun i (p : Fin (hs.n i) × Fin (hs.n i)) ↦ (t i).dom p.1 p.2)

def Reverses {hs : Hosts} (h : Covered hs) : Prop := UA (fun i (p : Fin (hs.n i) × Fin (hs.n i) × Fin (hs.n i) × Fin (hs.n i)) ↦
  let L := (h.t i).tr
  let (x,y,z,a) := p
  L x (L y (L z a)) = L z (L y (L x a)))

/-- Near affine labeling. Ambient groups are not assumed to have the same size as the carriers. -/
structure Labels {hs : Hosts} (h : Covered hs) where
  K : ℕ → Type
  groupK : ∀ i, AddCommGroup (K i)
  finiteK : ∀ i, Fintype (K i)
  cardRatio : Tendsto (fun i ↦ (Nat.card (K i) : ℝ)/(hs.n i : ℝ)) atTop (𝓝 1)
  keep : ∀ i, Set (Fin (hs.n i))
  f : ∀ i, Fin (hs.n i) → K i
  g : ∀ i, K i
  inj : ∀ i, Set.InjOn (f i) (keep i)
  almost : UA (fun i (p : Fin (hs.n i) × Fin (hs.n i)) ↦
    letI := groupK i
    let (x,y) := p
    let z := (h.t i).tr x y
    (h.t i).dom x y ∧ x ∈ keep i ∧ y ∈ keep i ∧ z ∈ keep i ∧ f i z = g i - f i x - f i y)

end Erdos713Partial.Prism
