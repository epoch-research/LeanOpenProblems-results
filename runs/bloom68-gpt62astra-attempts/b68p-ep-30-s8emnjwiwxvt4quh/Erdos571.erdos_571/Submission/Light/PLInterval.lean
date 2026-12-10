import Submission.Light.PLSift
import Submission.Light.PLSolo

/-! # All three §6 core sizes on the natural witness-embedding scale -/
namespace PP.PL
open Filter Finset
noncomputable section
open Classical
local instance intervalFinDecEq (n : ℕ) : DecidableEq (Fin n) := fun _ _ => propDecidable _
local instance intervalProdDecEq {V : Type} : DecidableEq (V×V) := fun _ _ => propDecidable _
variable {T U V : Page} {i : Pin T} {h : T.lo<T.hi} {β : ℝ} {K t : ℕ}

def NoCutState (D : Middle T) (W : Foot T i) (t : ℕ) (w : Host K) (S : Finset (Restr W w)) :=
  S.Nonempty → ∃ xs : Pos→Fin w.n, Set.InjOn xs D.X ∧ w.col (xs D.pin)=flipN (depth T D.pin) w.b ∧ D.Restores w.G t xs xs

theorem zero_sift (hb : 0≤β) (hk : 0<T.k) (W : Foot T i) (hf : 0<W.f) (D : Middle T) (he : D.O=∅)
    (pr : Peel W h K (NoCutState D W t)) : Sift T W h β K t := by
  apply sift_peel W hb hf _ pr; intro q
  filter_upwards [eventually_order β K (fun _ => 1),eventually_degree hb K (fun _ => 1)] with w hn hd
  intro S st hm
  have hs : S.Nonempty := by
    by_contra! h; rw [h,card_empty,mul_zero] at hm; exact Nat.not_le_of_lt (Nat.mul_pos hn (Nat.pow_pos hd)) hm
  obtain ⟨xs,hx,hp,hr⟩ := st hs
  exact D.no_cut hk w.proper he xs hx hp hr

/-- Q-image, single cut. Shifted peripheral choices have exponent r. -/
structure OneState (D : Middle T) (W : Foot T i) (t a r : ℕ) (w : Host K) (S : Finset (Restr W w)) where
  Q : Type
  π : Restr W w→Q
  key : Restr W w→Fin w.n
  port : Q→Fin w.n
  xs : Q→Pos→Fin w.n
  side : Bool
  hQ : (S.image π).card ≤ w.n*(K*w.d)^a
  mult : ∀ j∈S.image π, ∀ v∈(slice S π j).image key, (slice (slice S π j) key v).card ≤ (K*w.d)^r
  hat : ∀ v, (slice S (port ∘ π) v).card ≤ (K*w.d)^(a+r+1)
  adj : ∀ x∈S, w.G.Adj (port (π x)) (key x)
  shade : ∀ j∈S.image π, w.col (port j)=side
  geom : ∀ j∈S.image π, Set.InjOn (xs j) D.X ∧ w.col (xs j D.pin)=flipN (depth T D.pin) w.b ∧ port j∉D.X.image (xs j)
  restore : ∀ x∈S, D.Restores w.G t (fun _ => key x) (xs (π x))

/-- The port goodness request at a shifted or unshifted cut is made before B.
Only the set-aside fibre bound and lower-order charge need be read from PR. -/
theorem one_sift (hb : 0≤β) (ht : 0<t) (hk : 0<T.k) (W : Foot T i) (D : Middle T) (u a r : ℕ)
    (hf : W.f=a+r+1) (hO : D.O=U.vertices) (hE : D.outside⊆U.edges) (hC : ∀ x∈D.M, x∈D.O → x=.hub u)
    (ports : PortLaw β K U u) (pr : Peel W h K (fun w S => Nonempty (OneState D W t a r w S))) :
    Sift T W h β K t := by
  apply sift_peel W hb (by omega) _ pr; intro q
  let H := 2*q*K^(a+r)
  filter_upwards [ports t ht H D.X.card (2*q*K^(a+r+1)),eventually_order β K (fun _ => 1),eventually_degree hb K (fun _ => 1)] with w rare hn hd
  intro S ⟨A⟩ hmass
  rw [hf] at hmass
  exact D.force_one_core hk w.proper hO hE hC S A.π A.key A.port A.xs _ hn hd hmass A.hQ A.mult
    (fun v _ => A.hat v) (rare A.side) A.adj A.geom (fun j hj hh => port_of_not_bad (A.shade j hj) hh) A.restore

structure TwoState (D : Middle T) (W : Foot T i) (u t a r : ℕ) (w : Host K) (S : Finset (Restr W w)) where
  Q : Type
  π : Restr W w→Q
  key : Restr W w→Fin w.n × Fin w.n
  z : Q→Fin w.n
  y : Q→Fin w.n
  xs : Q→Pos→Fin w.n
  leftSide : Bool
  rightSide : Bool
  hQ : (S.image π).card ≤ w.n*(K*w.d)^a
  mult : ∀ j∈S.image π, ∀ v∈(slice S π j).image key, (slice (slice S π j) key v).card ≤ (K*w.d)^r
  hatL : ∀ v, (slice S (z ∘ π) v).card ≤ (K*w.d)^(a+r+2)
  hatR : ∀ v, (slice S (y ∘ π) v).card ≤ (K*w.d)^(a+r+2)
  adj : ∀ x∈S, w.G.Adj (z (π x)) (key x).1 ∧ w.G.Adj (y (π x)) (key x).2
  shade : ∀ j∈S.image π, w.col (z j)=leftSide ∧ w.col (y j)=rightSide
  geom : ∀ j∈S.image π, Set.InjOn (xs j) D.X ∧ w.col (xs j D.pin)=flipN (depth T D.pin) w.b ∧
    z j∉D.X.image (xs j) ∧ y j∉D.X.image (xs j) ∧ z j≠y j
  restore : ∀ x∈S, D.Restores w.G t (fun p => if p=.hub u then (key x).1 else (key x).2) (xs (π x))

/-- The dependence order for two cuts: demand q, projected denominator A,
left power and both neighbourhood denominators from relation selection, then
both induction allowances. None is obtained from a predecessor fibre cap. -/
theorem two_cut_sift (hb : 0≤β) (ht : 0<t) (hk : 0<T.k) (W : Foot T i) (D : Middle T) (u v a r : ℕ)
    (hf : W.f=a+r+2) (layout : D.Pair U V u v) (prepare : RelationLaw K)
    (pL : PortLaw β K U u) (pR : PortLaw β K V v)
    (pr : Peel W h K (fun w S => Nonempty (TwoState D W u t a r w S))) : Sift T W h β K t := by
  apply sift_peel W hb (by omega) _ pr; intro q
  let A := 2*q*K^(a+r)
  obtain ⟨s,hs,HL,HR,hprep⟩ := prepare A t
  let L := 2*q*2*K^(a+r+2)
  filter_upwards [pL s hs HL (D.X.card+1) L,pR t ht HR (D.X.card+s*U.vertices.card) L,eventually_order β K (fun _ => 1),eventually_degree hb K (fun _ => 1)] with w hl hr hn hd
  intro S ⟨Y⟩ hmass
  rw [hf] at hmass
  exact D.force_two_core hk w.proper layout S Y.π Y.key Y.z Y.y Y.xs _ _ hn hd hmass Y.hQ Y.mult
    (fun v _ => Y.hatL v) (fun v _ => Y.hatR v) (hl Y.leftSide) (hr Y.rightSide) Y.adj Y.geom
    (fun j hj hh => port_of_not_bad (Y.shade j hj).1 hh) (fun j hj hh => port_of_not_bad (Y.shade j hj).2 hh)
    (fun j E h₁ h₂ => hprep w hd _ _ E h₁ h₂) Y.restore

end
end PP.PL
