import Submission.E713.PLBDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Fix the middle letter of the reversal test by averaging, *before*
specializing any letters. All the subsequent changes of the uniform sample
are actual equivalences, using total row permutations even off the domain. -/
noncomputable section
open Filter Topology
namespace Erdos713Partial.Prism.PLB
variable {X : Type}

private def Rev (t : Table X) (b : Base X) (p : Triple X) : Prop :=
  let ((x,y),z) := p
  t.tr x (b.twist (t.tr z y)) = t.tr z (b.twist (t.tr x y))

private def drawOrder (X : Type) : X × Triple X ≃ X × X × X × X where
  toFun | (r, (x,y), z) => (x,r,z,y)
  invFun | (x,r,z,y) => (r,(x,y),z)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma typical_base {hs : Hosts} (h : Covered hs) (hr : Reverses h) :
    ∃ b : ∀ i, Base (V hs i), UA (fun i x ↦ (b i).avail x) ∧ UA (fun i ↦ Rev (h.t i) (b i)) := by
  let event i (p : V hs i × Triple (V hs i)) := Rev (h.t i) (baseAt (h.t i) p.1) p.2
  have full : UA event := UA.comp_equiv hr (fun i ↦ drawOrder (V hs i))
  obtain ⟨η, _, lim, rows⟩ := h.cover.fubini
  let ξ i := Real.sqrt (rate (fun p ↦ ¬event i p))
  have lim' : Tendsto ξ atTop (𝓝 0) := by simpa [ξ] using Filter.Tendsto.sqrt full
  have ex : ∀ᶠ i in atTop, ∃ b : Base (V hs i),
      (∃ r, b = baseAt (h.t i) r) ∧ rate (fun x ↦ ¬b.avail x) ≤ η i ∧
      rate (fun p ↦ ¬Rev (h.t i) b p) ≤ ξ i := by
    filter_upwards [full.eventually_exists_row rows (eventually_nonempty hs)] with i hi
    obtain ⟨r, hd, he⟩ := hi
    exact ⟨baseAt _ r, ⟨r,rfl⟩, hd, he⟩
  obtain ⟨b,hb⟩ := selectEventually (fun i ↦ (⟨1, fun _ ↦ False⟩ : Base (V hs i))) ex
  exact ⟨b, UA.of_rate_le lim (hb.mono fun _ v ↦ v.2.1), UA.of_rate_le lim' (hb.mono fun _ v ↦ v.2.2)⟩

private def swapLast (X : Type) : Triple X ≃ Triple X where
  toFun | ((x,y),z) => ((x,z),y)
  invFun | ((x,y),z) => ((x,z),y)
  left_inv _ := rfl
  right_inv _ := rfl

/-- All four entries of the associativity test are defined and the two
associations agree. -/
private structure Assoc (t : Table X) (b : Base X) (p : Triple X) : Prop where
  xy : Dom t b p.1.1 p.1.2
  yz : Dom t b p.1.2 p.2
  lhs : Dom t b p.1.1 (perm t b p.1.2 p.2)
  rhs : Dom t b (perm t b p.1.1 p.1.2) p.2
  eqn : perm t b p.1.1 (perm t b p.1.2 p.2) = perm t b (perm t b p.1.1 p.1.2) p.2

private lemma assoc_full {hs : Hosts} (h : Covered hs) (b : ∀ i, Base (V hs i))
    (hd : UA (fun i (p : V hs i × V hs i) ↦ Dom (h.t i) (b i) p.1 p.2))
    (hr : UA (fun i ↦ Rev (h.t i) (b i))) : UA (fun i ↦ Assoc (h.t i) (b i)) := by
  let P i := perm (h.t i) (b i)
  have xy := hd.prod_fst (Y := V hs)
  have yz := (hd.prod_snd (Y := V hs)).comp_equiv fun i ↦ Equiv.prodAssoc (V hs i) _ _
  have xz := xy.comp_equiv fun i ↦ swapLast (V hs i)
  have lhs := xz.comp_rows fun i q ↦ P i q.2
  have rhs := yz.comp_equiv fun i ↦ Equiv.prodCongr (Equiv.prodCongrRight (P i)) (Equiv.refl _)
  apply ((((xy.and yz).and lhs).and rhs).and hr).mono
  rintro i ⟨⟨x,y⟩,z⟩ ⟨⟨⟨⟨a,b'⟩,c⟩,d⟩,rev⟩
  refine ⟨a,b',c,d,?_⟩
  change (b i).twist ((h.t i).tr x ((b i).twist ((h.t i).tr y z))) =
    (b i).twist ((h.t i).tr (P i x y) z)
  apply congrArg
  change Dom (h.t i) (b i) y z at b'
  change Dom (h.t i) (b i) (P i x y) z at d
  rw [(h.t i).comm b'.1, (h.t i).comm d.1]
  exact rev

/-- Generic pairs are defined and pass both orders of the close-product
test with the same vanishing Hamming tolerance. -/
theorem isotope_hits {hs : Hosts} (h : Covered hs) (hr : Reverses h) :
    ∃ (b : ∀ i, Base (V hs i)) (ε : ℕ → ℝ), (∀ i, 0 ≤ ε i) ∧ Tendsto ε atTop (𝓝 0) ∧
      UA (fun i (p : V hs i × V hs i) ↦ Hit (h.t i) (b i) (ε i) p.1 p.2) := by
  obtain ⟨b,ha,rev⟩ := typical_base h hr
  have hd : UA (fun i (p : V hs i × V hs i) ↦ Dom (h.t i) (b i) p.1 p.2) :=
    h.cover.and ((ha.prod_snd (Y := V hs)).comp_rows fun i x ↦ (h.t i).tr x)
  have law := (assoc_full h b hd rev).mono fun _ _ v ↦ v.eqn
  obtain ⟨ε, h₀, hlim, close⟩ := law.fubini
  have hc : UA (fun i (p : V hs i × V hs i) ↦ Close (h.t i) (b i) (ε i) p.1 p.2) := close
  exact ⟨b, ε, h₀, hlim, ((hd.and hc).and hc.prod_swap).mono fun _ _ ⟨⟨d,c⟩,c'⟩ ↦ ⟨d,c,c'⟩⟩

end Erdos713Partial.Prism.PLB
