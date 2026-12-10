import Submission.Light.PLBranch
import Submission.Light.PLRemove

namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T U : Page} (D : Middle T) {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {col : V→Bool} {b : Bool}

/-- Negligibility argument for a branch with a single outside interval.
The projection may have zero or one extra forgotten end position. -/
theorem Middle.force_one_core (hk : 0<T.k) (hc : Proper G col) {u : ℕ}
    (hO : D.O=U.vertices) (hE : D.outside⊆U.edges) (hC : ∀ x∈D.M, x∈D.O → x=.hub u)
    {Ref Q : Type} (S : Finset Ref) (π : Ref→Q) (key : Ref→V) (z : Q→V)
    (xs : Q→Pos→V) (bad : Finset V) {n d K q a r : ℕ} (hn : 0<n) (hd : 0<d)
    (mass : n*d^(a+r+1) ≤ q*S.card) (hQ : (S.image π).card ≤ n*(K*d)^a)
    (mult : ∀ j∈S.image π, ∀ v∈(slice S π j).image key, (slice (slice S π j) key v).card ≤ (K*d)^r)
    (hat : ∀ y∈bad, (slice S (z ∘ π) y).card ≤ (K*d)^(a+r+1)) (rare : (2*q*K^(a+r+1))*bad.card ≤ n)
    (adj : ∀ x∈S, G.Adj (z (π x)) (key x))
    (geom : ∀ j∈S.image π, Set.InjOn (xs j) D.X ∧ col (xs j D.pin)=flipN (depth T D.pin) b ∧ z j∉D.X.image (xs j))
    (good : ∀ j∈S.image π, z j∉bad → GoodPort U u t (2*q*K^(a+r)) D.X.card d G (z j))
    (restore : ∀ x∈S, D.Restores G t (fun _ => key x) (xs (π x))) : Oriented T t G col b := by
  apply force_one S π key z bad (fun j => D.X.image (xs j)) hn hd mass hQ mult hat rare adj
    (fun j hj => ⟨(geom j hj).2.2,card_image_le⟩) good
  intro j hj f hf cuts avoid
  apply D.complete hk hc (xs j) (geom j hj).1 (geom j hj).2.1 f (hO ▸ hf.2) (hO ▸ avoid)
    (fun i e he => hf.1 i e (hE he))
  intro i F hF
  obtain ⟨s,hs,hπ,hkey⟩ := (cuts i).2
  obtain ⟨g,hg,agree,root,fresh,edges⟩ := restore s hs F hF
  rw [hπ] at root
  refine ⟨g,hg,?_,root,fresh,edges⟩; intro x hx hxO
  simpa only [hC x hx hxO] using (agree x hx hxO).trans hkey

end
end PP.PL
