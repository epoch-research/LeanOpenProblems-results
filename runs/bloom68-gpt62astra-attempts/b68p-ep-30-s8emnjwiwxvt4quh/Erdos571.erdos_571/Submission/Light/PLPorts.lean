import Submission.Light.PLProjection
import Submission.Light.PLHost

/-! # Uniform large-core selection at the actual (possibly shifted) ends -/
namespace PP.PL
open Finset Filter
noncomputable section
open Classical

/-- `i` ranges over the zero, one or two cut ports. `key` records only the
actual connectors, not the additional deleted position of a shifted cut.
`π` is the fixed restriction to Q (the fixed suffix in a path test).
The cap B never occurs in the lower bound for the resulting relation. -/
theorem project_ports {X Q Z V I : Type*} [Fintype I]
    (S : Finset X) (π : X → Q) (key : X → Z) (port : I → Q → V) (bad : I → Finset V)
    {n d K q a r u : ℕ} (hn : 0<n) (hd : 0<d)
    (hcore : n*d^(a+r+u) ≤ q*S.card)
    (hQ : (S.image π).card ≤ n*(K*d)^a)
    (hkey : ∀ j ∈ S.image π, ∀ z ∈ (slice S π j).image key,
      (slice (slice S π j) key z).card ≤ (K*d)^r)
    (hat : ∀ i, ∀ v ∈ bad i, (slice S ((port i) ∘ π) v).card ≤ (K*d)^(a+r+u))
    (hbad : ∀ i, (2*q*Fintype.card I*K^(a+r+u))*(bad i).card ≤ n) :
    ∃ j ∈ S.image π, (∀ i, port i j ∉ bad i) ∧
      d^u ≤ (2*q*K^(a+r))*((slice S π j).image key).card := by
  classical
  let f := a+r+u
  let fail (i) := S.filter fun x => port i (π x) ∈ bad i
  let lost := univ.biUnion fail
  have hsf (i) : (2*q*Fintype.card I)*(fail i).card ≤ n*d^f := by
    have h₁ := Nat.mul_le_mul_left (2*q*Fintype.card I) (card_le_preimages S (bad i) (port i ∘ π) (hat i))
    have h₂ := Nat.mul_le_mul_right (d^f) (hbad i)
    exact h₁.trans (by simpa only [mul_pow,f,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h₂)
  have hsm : (2*q)*lost.card ≤ n*d^f := by
    cases isEmpty_or_nonempty I with
    | inl h => simp [lost]
    | inr h =>
      have hsum : (2*q*Fintype.card I)*(∑ i, (fail i).card) ≤ Fintype.card I*(n*d^f) :=
        by simpa [mul_sum] using sum_le_sum (s := univ) (fun i _ => hsf i)
      have h₁ := Nat.mul_le_mul_left (2*q*Fintype.card I) (card_biUnion_le (s := univ) (t := fail))
      apply Nat.le_of_mul_le_mul_left (c := Fintype.card I) _ Fintype.card_pos
      simpa only [lost,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h₁.trans hsum
  let good := S\lost
  have hgs : good ⊆ S := sdiff_subset
  have hsl (j) : slice good π j ⊆ slice S π j := filter_subset_filter _ hgs
  have hmg := discard_references lost hcore (Nat.le_trans (Nat.mul_le_mul_left _ (card_le_card inter_subset_right)) hsm)
  obtain ⟨j,hj,hj'⟩ := project_core good π key hn hd hmg
    ((card_le_card (image_subset_image hgs)).trans hQ) (fun j hj z hz =>
      (card_le_card (filter_subset_filter _ (hsl j))).trans
        (hkey j (image_subset_image hgs hj) z (image_subset_image (hsl j) hz)))
  refine ⟨j,image_subset_image hgs hj,?_,hj'.trans (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (hsl j))))⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  intro i h
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hgs hx,h⟩⟩)

/-- Integer neighbourhood fraction version of the good-port conclusion. It
specifies the actual cut, not necessarily the first hub of the smaller page. -/
def GoodPort {V : Type} [Fintype V] (U : Page) (g s H J d : ℕ) (G : SimpleGraph V) (z : V) :=
  ∀ S ⊆ G.neighborFinset z, d ≤ H*S.card → ∀ F : Finset V, z∉F → F.card≤J →
    ∃ f : Fin s → Pos → V, Fits U s G f ∧ (∀ i, f i (.direct g)=z ∧ f i (.hub g)∈S) ∧
      ∀ i x, x∈U.vertices → f i x∉F

/-- One-cut forcing from a large core. Applies both to a path test (using
its suffix) and an interval (using Q). The full core S remains available to
the restoration callback, including witnesses at otherwise bad ports. -/
theorem force_one {X Q V : Type} [Fintype V] {U T : Page} {G : SimpleGraph V} {col : V → Bool}
    {b : Bool} {t g n d K q a r J : ℕ} (S : Finset X) (π : X → Q) (key : X → V)
    (port : Q → V) (bad : Finset V) (avoid : Q → Finset V) (hn : 0<n) (hd : 0<d)
    (hcore : n*d^(a+r+1) ≤ q*S.card) (hQ : (S.image π).card ≤ n*(K*d)^a)
    (hm : ∀ j ∈ S.image π, ∀ z ∈ (slice S π j).image key, (slice (slice S π j) key z).card ≤ (K*d)^r)
    (hat : ∀ v ∈ bad, (slice S (port ∘ π) v).card ≤ (K*d)^(a+r+1))
    (hbad : 2*q*K^(a+r+1)*bad.card ≤ n)
    (adj : ∀ x ∈ S, G.Adj (port (π x)) (key x))
    (hav : ∀ j ∈ S.image π, port j ∉ avoid j ∧ (avoid j).card≤J)
    (good : ∀ j ∈ S.image π, port j ∉ bad → GoodPort U g t (2*q*K^(a+r)) J d G (port j))
    (glue : ∀ j ∈ S.image π, ∀ f : Fin t → Pos → V, Fits U t G f →
      (∀ i, f i (.direct g)=port j ∧ ∃ x ∈ S, π x=j ∧ key x=f i (.hub g)) →
      (∀ i x, x∈U.vertices → f i x∉avoid j) → Oriented T t G col b) : Oriented T t G col b := by
  obtain ⟨j,hj,hjgood,hjmass⟩ := project_ports (I := Unit) S π key (fun _ => port) (fun _ => bad)
    hn hd hcore hQ hm (fun _ => hat) (fun _ => by simpa using hbad)
  have hs : (slice S π j).image key ⊆ G.neighborFinset (port j) := by
    rintro v h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hh := mem_slice.mp hx
    rw [← hh.2]; exact (G.mem_neighborFinset ..).mpr (adj x hh.1)
  obtain ⟨f,hfit,hcut,hav'⟩ := good j hj (hjgood ()) _ hs (by simpa using hjmass) _ (hav j hj).1 (hav j hj).2
  apply glue j hj f hfit _ hav'
  intro i
  obtain ⟨x,hx,he⟩ := mem_image.mp (hcut i).2
  exact ⟨(hcut i).1,x,(mem_slice.mp hx).1,(mem_slice.mp hx).2,he⟩

end
end PP.PL
