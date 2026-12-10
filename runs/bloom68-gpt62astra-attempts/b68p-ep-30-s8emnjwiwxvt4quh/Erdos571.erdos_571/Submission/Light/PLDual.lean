import Submission.Light.PLBranch

/-! # Using the two good ports at a prepared dense relation -/
namespace PP.PL
open Finset
noncomputable section
open Classical

/-- Pure relation-selection API: a left list large enough to apply goodness;
*after* seeing s distinct actual choices from it, find t of those choices and
a right list witnessing all t rows simultaneously. No embedding data occurs in
this predicate. -/
def Prepared {V : Type} [Fintype V] (G : SimpleGraph V) (z w : V) (E : Finset (V×V))
    (s t H₁ H₂ d : ℕ) : Prop := ∃ L ⊆ G.neighborFinset z, d≤H₁*L.card ∧
    ∀ l : Fin s ↪ V, (∀ i, l i∈L) → ∃ u : Fin t ↪ Fin s, ∃ R ⊆ G.neighborFinset w,
      d≤H₂*R.card ∧ ∀ i, ∀ v∈R, (l (u i),v)∈E

lemma Fits.select {V : Type} {G : SimpleGraph V} {U : Page} {t s : ℕ} {f : Fin s→Pos→V}
    (h : Fits U s G f) (e : Fin t ↪ Fin s) : Fits U t G (fun i => f (e i)) := by
  refine ⟨fun i => h.1 _,fun i j x hx y hy => ?_⟩
  rw [h.2 _ _ _ hx _ hy,e.injective.eq_iff]

/-- Application of the good-port property, including the avoidance order and
restriction to the selected lanes (not merely selection of arbitrary neighbours). -/
theorem use_two {V : Type} [Fintype V] {U W : Page} {u v s t H₁ H₂ d : ℕ} {G : SimpleGraph V}
    {z w : V} {E : Finset (V×V)} (F : Finset V) (hz : z∉F) (hw : w∉F) (ne : z≠w) (hu : u∈U.hubs)
    (hE : Prepared G z w E s t H₁ H₂ d) {J : ℕ} (hJ : F.card≤J)
    (gl : GoodPort U u s H₁ (J+1) d G z) (gr : GoodPort W v t H₂ (J+s*U.vertices.card) d G w) :
    ∃ f g : Fin t→Pos→V, Fits U t G f ∧ Fits W t G g ∧
      (∀ i x, x∈U.vertices → f i x∉F) ∧ (∀ i x, x∈W.vertices → g i x∉F) ∧
      (∀ i j, ∀ x∈U.vertices, ∀ y∈W.vertices, f i x≠g j y) ∧ ∀ i, (f i (.hub u),g i (.hub v))∈E := by
  obtain ⟨L,hL,hl,prep⟩ := hE
  obtain ⟨f,hf,hcut,hav⟩ := gl L hL hl (insert w F) (by simpa [ne] using hz) ((card_insert_le ..).trans (Nat.add_le_add_right hJ 1))
  let l : Fin s ↪ V := ⟨fun i => f i (.hub u),fun i j h => by
    have hh := ((hf.2 i j _ ((has_hub ..).mpr hu) _ ((has_hub ..).mpr hu)).mp h).2
    simpa using hh⟩
  obtain ⟨u',R,hR,hr,hpair⟩ := prep l (fun i => (hcut i).2)
  let used := univ.biUnion fun i => U.vertices.image (f i)
  have hm i x (hx : x∈U.vertices) : f i x∈used := mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩
  have hnu : w∉used := by
    intro h; obtain ⟨i,_,he⟩ := mem_biUnion.mp h; obtain ⟨x,hx,ex⟩ := mem_image.mp he
    exact hav i x hx (mem_insert.mpr (Or.inl ex))
  have hsz : used.card ≤ s*U.vertices.card := card_biUnion_le.trans (by
    simpa using sum_le_sum (s := (univ:Finset (Fin s))) (fun i _ => (card_image_le : (U.vertices.image (f i)).card ≤ _)))
  obtain ⟨g,hg,hgcut,hgav⟩ := gr R hR hr (F∪used) (by simp [hw,hnu]) ((card_union_le ..).trans (Nat.add_le_add hJ hsz))
  refine ⟨fun i => f (u' i),g,Fits.select hf u',hg,?_,?_,?_,?_⟩
  · intro i x hx h; exact hav _ x hx (mem_insert_of_mem h)
  · intro i x hx h; exact hgav i x hx (mem_union_left _ h)
  · intro i j x hx y hy eq; exact hgav j y hy (mem_union_right _ (eq ▸ hm _ x hx))
  · exact fun i => hpair i _ (hgcut i).2

variable {T : Page} (D : Middle T) {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ} {col : V→Bool} {b : Bool}

local instance dualProdDecEq : DecidableEq (V×V) := fun _ _ => propDecidable _

/-- Both shifted and unshifted cuts: the exponent identity f=a+r+2 includes
one additional projected-away position per shifted cut. The private port
itself is not prescribed as an interior of the restored branch. -/
theorem Middle.force_two_core (hk : 0<T.k) (hc : Proper G col) {U W : Page} {u v : ℕ}
    (layout : D.Pair U W u v) {Ref Q : Type} (S : Finset Ref) (π : Ref→Q) (key : Ref→V×V)
    (z w : Q→V) (xs : Q→Pos→V) (badL badR : Finset V) {n d K q a r s H₁ H₂ : ℕ}
    (hn : 0<n) (hd : 0<d) (mass : n*d^(a+r+2) ≤ q*S.card) (hQ : (S.image π).card ≤ n*(K*d)^a)
    (mult : ∀ j∈S.image π, ∀ v∈(slice S π j).image key, (slice (slice S π j) key v).card ≤ (K*d)^r)
    (hatL : ∀ y∈badL, (slice S (z ∘ π) y).card ≤ (K*d)^(a+r+2))
    (hatR : ∀ y∈badR, (slice S (w ∘ π) y).card ≤ (K*d)^(a+r+2))
    (hL : (2*q*2*K^(a+r+2))*badL.card ≤ n) (hR : (2*q*2*K^(a+r+2))*badR.card ≤ n)
    (adj : ∀ x∈S, G.Adj (z (π x)) (key x).1 ∧ G.Adj (w (π x)) (key x).2)
    (geom : ∀ j∈S.image π, Set.InjOn (xs j) D.X ∧ col (xs j D.pin)=flipN (depth T D.pin) b ∧
      z j∉D.X.image (xs j) ∧ w j∉D.X.image (xs j) ∧ z j≠w j)
    (left : ∀ j∈S.image π, z j∉badL → GoodPort U u s H₁ (D.X.card+1) d G (z j))
    (right : ∀ j∈S.image π, w j∉badR → GoodPort W v t H₂ (D.X.card+s*U.vertices.card) d G (w j))
    (prepare : ∀ j (E : Finset (V×V)), E⊆(G.neighborFinset (z j))×ˢ(G.neighborFinset (w j)) →
      d^2 ≤ (2*q*K^(a+r))*E.card → Prepared G (z j) (w j) E s t H₁ H₂ d)
    (restore : ∀ x∈S, D.Restores G t (fun p => if p=.hub u then (key x).1 else (key x).2) (xs (π x))) :
    Oriented T t G col b := by
  let ports (i : Bool) := if i then w else z
  let bad (i : Bool) := if i then badR else badL
  obtain ⟨j,hj,hgood,hden⟩ := project_ports S π key ports bad hn hd mass hQ mult
    (by intro i; cases i <;> first | exact hatL | exact hatR)
    (by intro i; cases i <;> first | simpa [bad] using hL | simpa [bad] using hR)
  obtain ⟨hs,hpin,hz,hw,hzw⟩ := geom j hj
  have hp := prepare j ((slice S π j).image key) (by
    intro e he; obtain ⟨x,hx,rfl⟩ := mem_image.mp he; obtain ⟨hx',rfl⟩ := mem_slice.mp hx
    exact mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr (adj x hx').1,(G.mem_neighborFinset ..).mpr (adj x hx').2⟩) hden
  obtain ⟨f,g,hf,hg,ha,hb,hsep,matchE⟩ := use_two (D.X.image (xs j)) hz hw hzw layout.2.2.2.2.1 hp card_image_le
    (left j hj (hgood false)) (right j hj (hgood true))
  apply D.two_cut hk hc layout _ hs hpin f g hf hg ha hb hsep
  intro i
  obtain ⟨x,hx,hkey⟩ := mem_image.mp (matchE i); obtain ⟨hx',hπ⟩ := mem_slice.mp hx
  have h := restore x hx'; rw [hπ,hkey] at h; exact h

end
end PP.PL
